;; SPDX-License-Identifier: 0BSD
;; Copyright (c) 2026 Bjorn Pagen
;; Loaded inside the trusted program after the combined support image.
;; Scheme owns every VM thread and all live Scheme roots. Only numbers
;; and nonmoving foreign storage cross a collection-safe wait.

(define shard:abi (foreign-procedure "idris_rt_shard_host_abi" () unsigned-64))
(define shard:open (foreign-procedure __collect_safe "idris_rt_shard_host_open" (unsigned-32) void*))
(define shard:width (foreign-procedure "idris_rt_shard_width" (void*) unsigned-32))
(define shard:primary (foreign-procedure "idris_rt_shard_primary" (void*) void*))
(define shard:attach (foreign-procedure __collect_safe "idris_rt_shard_host_attach" (void* unsigned-32) void*))
(define shard:commit (foreign-procedure __collect_safe "idris_rt_shard_host_commit" (void*) unsigned-8))
(define shard:stop (foreign-procedure __collect_safe "idris_rt_shard_host_stop" (void*) unsigned-8))
(define shard:shutdown (foreign-procedure __collect_safe "idris_rt_shard_shutdown" (void* void* void*) void))
(define shard:submit-all (foreign-procedure "idris_rt_shard_submit_all" (void* unsigned-64 unsigned-32 unsigned-64 unsigned-64) unsigned-64))
(define shard:pull (foreign-procedure __collect_safe "idris_rt_shard_pull" (void* void* unsigned-8) unsigned-8))
(define shard:await (foreign-procedure "idris_rt_shard_await" (void* unsigned-64 unsigned-64) unsigned-8))
(define shard:discard (foreign-procedure "idris_rt_reactor_discard" (unsigned-64) unsigned-8))
(define shard:publish (foreign-procedure "idris_rt_shard_publish" (void* unsigned-64 unsigned-32 unsigned-64) unsigned-8))
(define shard:release (foreign-procedure "idris_rt_shard_release" (void* unsigned-64) unsigned-8))

(define-record-type shard:domain
  (fields runtime width primary scratch lock done (mutable live) (mutable roots)))
(define-record-type shard:roots
  (fields transform input answers length extra))
;; A closed provider call keeps its typed collection leaf and numeric key
;; in the Scheme root. Only its pinned worker can enter or resume it.
(define-record-type shard:operation
  (fields start collect (mutable key)))
(define shard:current (make-thread-parameter #f))
(define shard:worker (make-thread-parameter #f))
(define shard:program (make-thread-parameter #f))

(define (shard:check result operation)
  (when (zero? result)
    (error operation "shard runtime refused the transition")))

;; The generated cancel-and-join leaf preserves a committed result. After
;; RESUME the winner is already fixed, including cancellation or driver
;; failure. Refused registration still leaves the caller a live ticket.
(define (shard:invoke self descriptor ticket operation value)
  (define (answer x) (cons #t (vector x)))
  (let ([flags (foreign-ref 'unsigned-32 descriptor 40)]
        [collect (shard:operation-collect operation)])
    (cond
      [(logtest 4 flags) (answer (collect (shard:operation-key operation)))]
      [(logtest 2 flags) (answer 'withdrawn)]
      [else
        (let ([key ((shard:operation-start operation) value)])
          (cond
            [(zero? key) (answer 'not-admitted)]
            [else
              (shard:operation-key-set! operation key)
              (when (zero? (shard:await self ticket key))
                (collect key)
                (error 'shard:invoke "foreign operation or stale generation"))
              #f]))])))

;; A range has one claimant. It builds a private vector and inserts exactly
;; one answer in the registry. Failures are re-raised in input order.
(define (shard:execute domain self descriptor)
  (let* ([ticket (foreign-ref 'unsigned-64 descriptor 0)]
         [index (foreign-ref 'unsigned-64 descriptor 24)]
         [lock (shard:domain-lock domain)]
         [roots (with-mutex lock (shard:domain-roots domain))]
         [length (shard:roots-length roots)]
         [extra (shard:roots-extra roots)]
         [first (+ (* index length) (min index extra))]
         [end (+ first length (if (< index extra) 1 0))]
         [input (shard:roots-input roots)]
         [transform (shard:roots-transform roots)]
         [answer
          (guard (failure [else
                  (when (shard:operation? transform)
                    (shard:check (shard:discard ticket) 'shard:discard))
                  (cons #f failure)])
            (if (shard:operation? transform)
                (shard:invoke self descriptor ticket transform (vector-ref input first))
                (let ([output (make-vector (- end first))])
                  (do ([i first (+ 1 i)]) ((= i end) (cons #t output))
                    (vector-set! output (- i first) (transform (vector-ref input i)))))))])
    (when answer
      (with-mutex lock
        (vector-set! (shard:roots-answers roots) index answer))
      (shard:check (shard:publish self ticket 0 0) 'shard:publish))))

(define (shard:drive domain self descriptor)
  (parameterize ([shard:worker #t])
    (let loop ()
      (unless (zero? (shard:pull self descriptor 1))
        (shard:execute domain self descriptor)
        (loop)))))

(define (shard:thread domain id descriptor)
  (dynamic-wind
    void
    (lambda ()
      (let ([self (shard:attach (shard:domain-runtime domain) id)])
        (unless (zero? self)
          (shard:drive domain self descriptor))))
    (lambda ()
      (foreign-free descriptor)
      (with-mutex (shard:domain-lock domain)
        (shard:domain-live-set! domain (- (shard:domain-live domain) 1))
        (condition-broadcast (shard:domain-done domain))))))

(define (idris-shard-close! domain)
  (let ([rt (shard:domain-runtime domain)]
        [lock (shard:domain-lock domain)])
    (shard:check (shard:stop rt) 'shard:stop)
    (with-mutex lock
      (let wait ()
        (unless (zero? (shard:domain-live domain))
          (condition-wait (shard:domain-done domain) lock)
          (wait))))
    (shard:shutdown rt 0 0)
    (foreign-free (shard:domain-scratch domain))))

(define (idris-shard-open n)
  (unless (and (threaded?) (= (shard:abi) (+ (expt 2 32) 48)))
    (error 'idris-shard-open "incompatible scheduler or unthreaded Chez"))
  (let* ([descriptor (foreign-alloc 48)]
         [rt (shard:open n)])
    (when (zero? rt)
      (foreign-free descriptor)
      (error 'idris-shard-open "worker grant unavailable" n))
    (let* ([width (shard:width rt)]
           [domain (make-shard:domain rt width (shard:primary rt) descriptor
                                     (make-mutex) (make-condition) 0 #f)])
      (guard (failure [else (idris-shard-close! domain) (raise failure)])
        (do ([id 1 (+ 1 id)]) ((= id width))
          (let ([scratch (foreign-alloc 48)])
            (guard (failure [else (foreign-free scratch) (raise failure)])
              (with-mutex (shard:domain-lock domain)
                (fork-thread (lambda () (shard:thread domain id scratch)))
                (shard:domain-live-set! domain (+ (shard:domain-live domain) 1))))))
        (shard:check (shard:commit rt) 'shard:commit)
        domain))))

(define (idris-shard-map domain transform input)
  (let* ([n (vector-length input)]
         [width (shard:domain-width domain)]
         [pieces (min n (* 8 width))]
         [answers (make-vector pieces)]
         [primary (shard:domain-primary domain)]
         [descriptor (shard:domain-scratch domain)]
         [lock (shard:domain-lock domain)])
    (unless (zero? n)
      (with-mutex lock
        (shard:domain-roots-set! domain
          (make-shard:roots transform input answers (quotient n pieces) (remainder n pieces))))
      (let ([epoch (shard:submit-all primary pieces 0 0 0)])
        (shard:check epoch 'shard:submit-all)
        (shard:drive domain primary descriptor)
        (shard:check (shard:release primary epoch) 'shard:release)
        (with-mutex lock (shard:domain-roots-set! domain #f))))
    (let ([output (make-vector n)])
      (let loop ([i 0] [start 0])
        (if (= i pieces)
            output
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

;; The program owns a single lazy grant. Entering a definition that might
;; dispatch does not open a pool until the first reachable nonempty map.
(define (call-with-idris-program thunk)
  (let ([domain #f] [owner (get-thread-id)])
    (define (acquire)
      (and (= owner (get-thread-id))
           (begin
             (unless domain (set! domain (idris-shard-open 0)))
             domain)))
    (dynamic-wind void
      (lambda () (parameterize ([shard:program acquire]) (thunk)))
      (lambda ()
        (when domain
          (idris-shard-close! domain)
          (set! domain #f))))))

;; Reachable only for compiler-approved pure workers. A nested map without
;; suspension can run on the current worker, retaining its outer claim.
(define (idris-shard-map-ordered transform xs)
  (cond
    [(null? xs) '()]
    [(shard:worker) (map transform xs)]
    [(or (shard:current) (and (shard:program) ((shard:program))))
     => (lambda (domain)
          (vector->list (idris-shard-map domain transform (list->vector xs))))]
    [else (call-with-idris-shards 0 (lambda () (idris-shard-map-ordered transform xs)))]))

(define (idris-shard-fold-ordered transform step seed xs)
  (fold-left (lambda (acc x) ((step acc) x)) seed (idris-shard-map-ordered transform xs)))

;; A submitted invocation is non-transferable. It runs at the exact home.
(define shard:reserve (foreign-procedure "idris_rt_shard_reserve" (void* unsigned-32 unsigned-32 unsigned-64) unsigned-64))
(define shard:submit (foreign-procedure "idris_rt_shard_submit" (void* unsigned-64 void*) unsigned-64))
(define (shard:submit-at domain home transform value)
  (unless (< -1 home (shard:domain-width domain))
    (error 'shard:submit-at "no physical grant for this home" home))
  (let* ([primary (shard:domain-primary domain)]
         [lock (shard:domain-lock domain)]
         [descriptor (shard:domain-scratch domain)]
         [answer (make-vector 1)])
    (let ([epoch (shard:reserve primary 1 0 0)])
      (shard:check epoch 'shard:reserve)
      (with-mutex lock
        (shard:domain-roots-set! domain
          (make-shard:roots transform (vector value) answer 1 0)))
      (do ([i 0 (+ i 8)]) ((= i 48))
        (foreign-set! 'unsigned-64 descriptor i 0))
      (foreign-set! 'unsigned-32 descriptor 36 home)
      (foreign-set! 'unsigned-32 descriptor 40 1)
      (shard:check (shard:submit primary epoch descriptor) 'shard:submit)
      (shard:drive domain primary descriptor)
      (shard:check (shard:release primary epoch) 'shard:release)
      (with-mutex lock (shard:domain-roots-set! domain #f)))
    (let ([result (vector-ref answer 0)])
      (if (car result) (vector-ref (cdr result) 0) (raise (cdr result))))))

(define (shard:await-at domain home start collect value)
  (shard:submit-at domain home (make-shard:operation start collect 0) value))

;; The compiler has proved a pure register operation. Idris already selected
;; the service slot and writes this result back to that same logical home.
(define (idris-shard-apply-at home transform value)
  (let ([domain (or (shard:current) (and (shard:program) ((shard:program))))])
    (if (< home (shard:domain-width domain))
        (shard:submit-at domain home transform value)
        (transform value))))
