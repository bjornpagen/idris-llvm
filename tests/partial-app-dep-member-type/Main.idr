-- stdin:
-- expect-stdout: 12\n14\n
module Main

-- Partial application of a helper parameterized by a static dependent tag
-- (`AuthMember` -> `AuthMemberTarget`) must preserve the static tag in
-- `lowerPartialApp`, and a runtime-refined tag passed to a `SlotDependent`
-- callee must preserve its constructor shell when it reduces the codomain.

import Prelude

%default total

data AuthMember = AuthRenames | AuthDrops | AuthFills

data Target = T1 Int | T2 String

AuthMemberTarget : AuthMember -> Type
AuthMemberTarget AuthRenames = Target
AuthMemberTarget AuthDrops = Target
AuthMemberTarget AuthFills = Int

memberKey : (m : AuthMember) -> AuthMemberTarget m -> Int
memberKey AuthRenames (T1 n) = n
memberKey AuthRenames (T2 s) = cast (length s)
memberKey AuthDrops (T1 n) = n
memberKey AuthDrops (T2 s) = cast (length s)
memberKey AuthFills n = n

twice : (m : AuthMember) -> List (String, AuthMemberTarget m) -> Int
twice member = go 0
  where
    go : Int -> List (String, AuthMemberTarget member) -> Int
    go acc [] = acc
    go acc ((_, n) :: rest) = go (acc + memberKey member n) rest

dispatchRuntime : (m : AuthMember) -> AuthMemberTarget m -> Int
dispatchRuntime m x = case m of
  AuthRenames => twice m [("r", x)]
  AuthDrops   => twice m [("d", x)]
  AuthFills   => twice m [("f", x)]

main : IO ()
main = do
  let r1 = twice AuthRenames [("a", T1 3), ("b", T2 "hi")]
  let r2 = twice AuthFills [("c", 7)]
  printLn (r1 + r2)
  let r3 = dispatchRuntime AuthDrops (T1 10)
  let r4 = dispatchRuntime AuthFills 4
  printLn (r3 + r4)
