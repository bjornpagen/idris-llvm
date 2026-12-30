-- expect-stdout: /a:b/c\\d?/\nTrue\nTrue\n../c\n/c\nTrue\nTrue\nTrue\n
module Main

import System.Path

main : IO ()
main = do
  let name = "/a:b//c\\d?/"
  putStrLn (joinPath (splitPath name))
  printLn (dropBase "/a" "/a/" == Just "")
  printLn (dropBase "/a" "/ab" == Nothing)
  putStrLn (cleanPath "a/./../b/../../c")
  putStrLn (cleanPath "/a/../../c")
  printLn (lexicalPath "./a/../x" == lexicalPath "x")
  printLn (lexicalPath "/x" /= lexicalPath "x")
  printLn (lexicalPath (pack ['a','\0','b']) == Nothing)
