-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| A file takes another's place in one step (POSIX `rename`): whoever opens
||| the name finds the old file or the new one, whole.
module System.File.Rename

import System.File.Error

%default total

%foreign "idris-llvm:idris_rt_io_file_rename"
         "C:rename,libc 6"
prim__rename : (from, to : String) -> PrimIO Int

export
renameFile : (from, to : String) -> IO (Either FileError ())
renameFile from to = do
  0 <- fromPrim (prim__rename from to) | _ => returnError
  pure (Right ())
