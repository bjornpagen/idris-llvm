;; SPDX-License-Identifier: 0BSD
;; Copyright (c) 2026 Bjorn Pagen
;; Trusted Chez host adapter for explicit shard domains; binds no reactor symbols.

(define shard:abi (foreign-procedure "idris_rt_shard_host_abi" () unsigned-64))
(define shard:open (foreign-procedure __collect_safe "idris_rt_shard_host_open" (unsigned-32) void*))
(define shard:width (foreign-procedure "idris_rt_shard_width" (void*) unsigned-32))
(define shard:primary (foreign-procedure "idris_rt_shard_primary" (void*) void*))
(define shard:attach (foreign-procedure __collect_safe "idris_rt_shard_host_attach" (void* unsigned-32) void*))
(define shard:detach (foreign-procedure "idris_rt_shard_detach" () void))
(define shard:commit (foreign-procedure __collect_safe "idris_rt_shard_host_commit" (void*) unsigned-8))
(define shard:stop (foreign-procedure __collect_safe "idris_rt_shard_host_stop" (void*) unsigned-8))
(define shard:shutdown (foreign-procedure __collect_safe "idris_rt_shard_shutdown" (void* void* void*) void))
(define shard:submit-all (foreign-procedure "idris_rt_shard_submit_all" (void* unsigned-64 unsigned-32 unsigned-64 unsigned-64) unsigned-64))
(define shard:pull (foreign-procedure __collect_safe "idris_rt_shard_pull" (void* void* unsigned-8) unsigned-8))
(define shard:publish (foreign-procedure "idris_rt_shard_publish" (void* unsigned-64 unsigned-32 unsigned-64) unsigned-8))
(define shard:release (foreign-procedure "idris_rt_shard_release" (void* unsigned-64) unsigned-8))
(define shard:reserve (foreign-procedure "idris_rt_shard_reserve" (void* unsigned-32 unsigned-32 unsigned-64) unsigned-64))
(define shard:submit (foreign-procedure "idris_rt_shard_submit" (void* unsigned-64 void*) unsigned-64))

(define-record-type shard:domain
  (fields runtime width primary scratch owner lock done (mutable state) (mutable live) (mutable roots)))
(define-record-type shard:roots
  (fields transform input answers length extra))
(define shard:current (make-thread-parameter #f))
(define shard:worker (make-thread-parameter #f))

(define (shard:check result op)
  (when (zero? result) (error op "shard runtime refused the transition")))

(define (shard:require-owner who domain)
  (unless (shard:domain? domain) (error who "missing explicit physical domain grant" domain))
  (when (shard:worker) (error who "worker cannot control physical domain"))
  (unless (= (shard:domain-owner domain) (get-thread-id))
    (error who "physical domain belongs to another thread")))

(define (shard:execute domain self descriptor)
  (let* ([ticket (foreign-ref 'unsigned-64 descriptor 0)]
         [index (foreign-ref 'unsigned-64 descriptor 24)]
         [lock (shard:domain-lock domain)]
         [roots (with-mutex lock (shard:domain-roots domain))]
         [len (shard:roots-length roots)]
         [extra (shard:roots-extra roots)]
         [first (+ (* index len) (min index extra))]
         [end (+ first len (if (< index extra) 1 0))]
         [input (shard:roots-input roots)]
         [transform (shard:roots-transform roots)]
         [answer (guard (failure [else (cons #f failure)])
                   (let ([out (make-vector (- end first))])
                     (do ([i first (+ 1 i)]) ((= i end) (cons #t out))
                       (vector-set! out (- i first) (transform (vector-ref input i))))))])
    (with-mutex lock (vector-set! (shard:roots-answers roots) index answer))
    (shard:check (shard:publish self ticket 0 0) 'shard:publish)))

(define (shard:drive domain self descriptor)
  (parameterize ([shard:worker #t])
    (let loop ()
      (unless (zero? (shard:pull self descriptor 1))
        (shard:execute domain self descriptor)
        (loop)))))

;; Detach heap/TLS synchronously before decrementing live so close never
;; returns while a worker thread still holds a runtime attachment.
(define (shard:thread domain id descriptor)
  (dynamic-wind void
    (lambda ()
      (let ([self (shard:attach (shard:domain-runtime domain) id)])
        (unless (zero? self) (shard:drive domain self descriptor))))
    (lambda ()
      (shard:detach)
      (foreign-free descriptor)
      (with-mutex (shard:domain-lock domain)
        (shard:domain-live-set! domain (- (shard:domain-live domain) 1))
        (condition-broadcast (shard:domain-done domain))))))

(define (idris-shard-close! domain)
  (shard:require-owner 'idris-shard-close! domain)
  (let ([rt (shard:domain-runtime domain)]
        [lock (shard:domain-lock domain)])
    (with-mutex lock
      (case (shard:domain-state domain)
        [(open) (shard:domain-state-set! domain 'closed)]
        [(busy) (error 'idris-shard-close! "ordered domain is busy")]
        [else (error 'idris-shard-close! "ordered domain is not open")]))
    (shard:check (shard:stop rt) 'shard:stop)
    (with-mutex lock
      (let wait ()
        (unless (zero? (shard:domain-live domain))
          (condition-wait (shard:domain-done domain) lock)
          (wait))))
    (shard:shutdown rt 0 0)
    (foreign-free (shard:domain-scratch domain))))

(define (idris-shard-open n)
  (when (or (shard:worker) (shard:current))
    (error 'idris-shard-open "ordered domain already open"))
  (unless (and (integer? n) (exact? n) (< 0 n (expt 2 32)))
    (error 'idris-shard-open "explicit positive worker width required" n))
  (unless (and (threaded?) (= (shard:abi) (+ (expt 2 32) 48)))
    (error 'idris-shard-open "incompatible scheduler or unthreaded Chez"))
  (let* ([descriptor (foreign-alloc 48)]
         [rt (shard:open n)])
    (when (zero? rt)
      (foreign-free descriptor)
      (error 'idris-shard-open "worker grant unavailable" n))
    (let* ([width (shard:width rt)]
           [domain (make-shard:domain rt width (shard:primary rt) descriptor (get-thread-id)
                                     (make-mutex) (make-condition) 'open 0 #f)])
      (unless (= width n)
        (idris-shard-close! domain)
        (error 'idris-shard-open "admitted width differs from request" n width))
      (guard (failure [else (idris-shard-close! domain) (raise failure)])
        (do ([id 1 (+ 1 id)]) ((= id width))
          (let ([scratch (foreign-alloc 48)])
            (guard (failure [else (foreign-free scratch) (raise failure)])
              (with-mutex (shard:domain-lock domain)
                (fork-thread (lambda () (shard:thread domain id scratch)))
                (shard:domain-live-set! domain (+ (shard:domain-live domain) 1))))))
        (shard:check (shard:commit rt) 'shard:commit)
        domain))))

;; Owner-only, non-busy, open dispatch with guaranteed epoch release and root cleanup.
(define (shard:run-locked who domain roots submit)
  (let ([primary (shard:domain-primary domain)]
        [lock (shard:domain-lock domain)]
        [descriptor (shard:domain-scratch domain)]
        [epoch 0])
    (with-mutex lock
      (case (shard:domain-state domain)
        [(open) (shard:domain-state-set! domain 'busy)
                (shard:domain-roots-set! domain roots)]
        [(busy) (error who "ordered domain is busy")]
        [else (error who "ordered domain is not open")]))
    (dynamic-wind void
      (lambda ()
        (let ([e (submit primary descriptor)])
          (unless (zero? e) (set! epoch e) (shard:drive domain primary descriptor))))
      (lambda ()
        (unless (zero? epoch)
          (let ([e epoch]) (set! epoch 0) (shard:check (shard:release primary e) 'shard:release)))
        (with-mutex lock
          (shard:domain-roots-set! domain #f)
          (when (eq? (shard:domain-state domain) 'busy) (shard:domain-state-set! domain 'open)))))))

;; Lawful O(width) partition: at most one contiguous slice per participant.
(define (idris-shard-map domain transform input)
  (shard:require-owner 'idris-shard-map domain)
  (let* ([n (vector-length input)]
         [pieces (min n (shard:domain-width domain))]
         [answers (make-vector pieces)]
         [roots (and (> n 0) (make-shard:roots transform input answers (quotient n pieces) (remainder n pieces)))])
    (shard:run-locked 'idris-shard-map domain roots
      (lambda (primary _desc)
        (if (zero? n) 0
            (let ([epoch (shard:submit-all primary pieces 0 0 0)])
              (shard:check epoch 'shard:submit-all) epoch))))
    (let ([output (make-vector n)])
      (let loop ([i 0] [start 0])
        (if (= i pieces) output
            (let ([answer (vector-ref answers i)])
              (unless (car answer) (raise (cdr answer)))
              (let* ([part (cdr answer)] [size (vector-length part)])
                (vector-copy! part 0 output start size)
                (loop (+ i 1) (+ start size)))))))))

(define (call-with-idris-shards n thunk)
  (let ([domain (idris-shard-open n)])
    (dynamic-wind void
      (lambda () (parameterize ([shard:current domain]) (thunk)))
      (lambda () (idris-shard-close! domain)))))

(define (shard:submit-at domain home transform value)
  (shard:require-owner 'shard:submit-at domain)
  (unless (and (integer? home) (exact? home) (< -1 home (shard:domain-width domain)))
    (error 'shard:submit-at "no physical grant for this home" home))
  (let ([answer (make-vector 1)])
    (shard:run-locked 'shard:submit-at domain
      (make-shard:roots transform (vector value) answer 1 0)
      (lambda (primary desc)
        (let ([epoch (shard:reserve primary 1 0 0)])
          (shard:check epoch 'shard:reserve)
          (do ([i 0 (+ i 8)]) ((= i 48)) (foreign-set! 'unsigned-64 desc i 0))
          (foreign-set! 'unsigned-32 desc 36 home)
          (foreign-set! 'unsigned-32 desc 40 1)
          (guard (err [else (shard:release primary epoch) (raise err)])
            (shard:check (shard:submit primary epoch desc) 'shard:submit))
          epoch)))
    (let ([result (vector-ref answer 0)])
      (if (car result) (vector-ref (cdr result) 0) (raise (cdr result))))))
