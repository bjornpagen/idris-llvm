;; SPDX-License-Identifier: 0BSD
;; Copyright (c) 2026 Bjorn Pagen
;; Observe completed batches and their runtime lifetime. A small grant
;; can legitimately complete every block on just its primary thread.
(define observed-domain #f)
(define observed-execute shard:execute)
(define observe-batches
  (set! shard:execute
    (lambda (domain self descriptor)
      (observed-execute domain self descriptor)
      (when (zero? (foreign-ref 'unsigned-64 descriptor 24))
        (display (cond [(not observed-domain) "first"]
                       [(eq? observed-domain domain) "same"]
                       [else "reopened"]))
        (newline)
        (set! observed-domain domain)))))
