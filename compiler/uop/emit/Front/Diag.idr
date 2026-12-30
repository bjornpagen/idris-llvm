-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The front end's failures and where in the source they happened.
module Front.Diag

import Core.FC
import Core.Name.Namespace
import UOp.Arena
import public UOp.Literal
import public UOp.Refusal

%default total

||| `Misfit` parts were made for each other and do not match in number or order.
public export
data Fault = Misbuilt String | Unadmitted AdmitError | Misfit | NoSpace Int

Show Fault where
  show (Misbuilt why) = why
  show (Unadmitted err) = show err
  show Misfit = "generated parts do not fit together"
  show (NoSpace size) = "cannot allocate " ++ show size ++ " bytes"

||| A refusal is about the program. A fault is the compiler's own, in the function it was building.
public export
data FrontErr = ErrDiag UnsupportedDiag | ErrInternal String Fault

originFileName : OriginDesc -> String
originFileName (PhysicalIdrSrc mi) = ModuleIdent.toPath mi ++ ".idr"
originFileName (PhysicalPkgSrc fn) = fn
originFileName (Virtual _)         = "<virtual>"

||| Convert checker `FC` (0-based line/col) into 1-based UOp `Loc`.
public export
fcToLoc : FC -> Loc
fcToLoc = maybe (MkLoc "<unknown>" 0 0)
  (\(orig, (l, c), _) => MkLoc (originFileName orig) (cast (l + 1)) (cast (c + 1))) . isNonEmptyFC

public export
formatFrontErr : FrontErr -> String
formatFrontErr (ErrDiag d) = formatDiag d
formatFrontErr (ErrInternal name fault) = "fatal: internal error in " ++ name ++ ": " ++ show fault

public export
refuseAt : RefusalKind -> Loc -> (what : String) -> (guidance : String) -> FrontErr
refuseAt k loc what guidance = ErrDiag (MkDiag (MkRefusal k what guidance) loc)

public export
refuse : RefusalKind -> FC -> (what : String) -> (guidance : String) -> FrontErr
refuse k = refuseAt k . fcToLoc
