module Prog

import Prelude

-- 1 shifted left by 2^64 places needs 2^61 bytes: memory is exhausted at
-- run time, after the output before it, which a shift by 2^6 places, past
-- a word, gives. The amounts are literals: checking the program computes
-- no primitive of a term it runs, since the termination check reads a
-- definition's calls without computing one, so only the run computes the
-- shift.

export
small : Integer
small = prim__shl_Integer 1 64

export
result : Integer
result = prim__shl_Integer 1 18446744073709551616
