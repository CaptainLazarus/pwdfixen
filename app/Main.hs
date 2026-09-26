module Main where

import Pwd

main :: IO ()
main = do
    let solved_database = 
            solve
                [
                    Token 0 a,
                    End 1,
                    Ch (BaseNode "L") a,
                    Nullable (BaseNode "L") (EpsTree (BaseNode "L")),
                    ParserAt 0 (BaseNode "L") (EmptyTree)
                ]

    print (as solved_database)
