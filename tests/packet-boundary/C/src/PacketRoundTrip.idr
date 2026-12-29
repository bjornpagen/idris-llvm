-- SPDX-License-Identifier: 0BSD
module PacketRoundTrip

import Sequence

%default total

main : IO ()
main = printLn (forget (remember [True, False, True]))
