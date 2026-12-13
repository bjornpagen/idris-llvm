module Columns

import public Language.Reflection

%language ElabReflection
%default total

public export
%macro
qualify : {schema : String} -> String -> Elab (String -> String)
qualify {schema} table = pure (\field => schema ++ "." ++ table ++ "." ++ field)
