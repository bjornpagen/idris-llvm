;; SPDX-License-Identifier: 0BSD
;; Copyright (c) 2026 Bjorn Pagen
;; Run with the hosted compiler's normal environment:
;; scheme --script tools/chez-profile.ss OUT.folded path/to/idris-llvm.so ARGS ...
;; Weight is the number of sampled continuations. Tail calls replace their caller.
(import (chezscheme))

(define args (cdr (command-line)))
(unless (>= (length args) 2)
  (error 'chez-profile "expected a new folded file, compiler .so and compiler arguments"))
(define image (cadr args))
(define source (string-append (path-root image) ".ss"))
(define basename (path-last source))
(define checksum
  (call-with-port (open-file-input-port source)
    (lambda (port) (source-file-descriptor-checksum (make-source-file-descriptor source port)))))

;; The generator puts each named definition at the start of a line.
;; Index the source once. Anonymous closures inherit their enclosing definition.
(define definitions
  (call-with-input-file source
    (lambda (port)
      (let scan ([pos 0] [acc '()])
        (let ([line (get-line port)])
          (if (eof-object? line)
              (list->vector (reverse acc))
              (let ([len (string-length line)])
                (scan (+ pos len 1)
                      (if (and (> len 9) (string=? (substring line 0 8) "(define "))
                          (let* ([start (if (char=? (string-ref line 8) #\() 9 8)]
                                 [end (let loop ([i start])
                                        (if (or (= i len) (char-whitespace? (string-ref line i))
                                                (memv (string-ref line i) '(#\( #\))))
                                            i (loop (+ i 1))))])
                            (cons (vector pos (+ pos len) (substring line start end)) acc))
                          acc)))))))))

(define (enclosing pos)
  (let bisect ([lo 0] [hi (vector-length definitions)])
    (if (= lo hi)
        (and (> hi 0)
             (let ([d (vector-ref definitions (- hi 1))])
               (and (< pos (vector-ref d 1)) (vector-ref d 2))))
        (let ([i (ash (+ lo hi) -1)])
          (if (<= (vector-ref (vector-ref definitions i) 0) pos)
              (bisect (+ i 1) hi) (bisect lo i))))))

(define (frame k)
  (let ([s (k 'source-object)])
    (and s
         (let ([desc (source-object-sfd s)])
           (and (string? (source-file-descriptor-path desc))
                (equal? basename (path-last (source-file-descriptor-path desc)))
                (begin
                  (unless (= checksum (source-file-descriptor-checksum desc))
                    (error 'chez-profile "generated source does not match compiled image" source))
                  (enclosing (source-object-bfp s))))))))

;; Write counts incrementally. Never retain the captured continuation or its
;; live heap. Sample at jittered call intervals without changing user RNG state.
(define output (open-output-file (car args) 'error))
(define (write-stack stack)
  (display (car stack) output)
  (for-each (lambda (part) (display ";" output) (display part output)) (cdr stack))
  (display " 1\n" output))
(define seed 1)
(define (arm)
  (set! seed (modulo (* 48271 seed) 2147483647))
  (set-timer (+ 25000 (modulo seed 50001))))
(define (tick)
  (call/1cc
    (lambda (k)
      (let* ([top (inspect/object k)] [depth (top 'depth)])
        (let loop ([i depth] [link top] [stack '()])
          (let* ([name (frame link)] [next (if name (cons name stack) stack)])
            (if (> i 1)
                (loop (- i 1) (link 'link) next)
                (write-stack (if (null? next) '("[host]") next))))))))
  (arm))

(command-line (cdr args))
(parameterize ([timer-interrupt-handler tick])
  (arm)
  (load-program image)
  (set-timer 0))
(close-output-port output)
