module Main where

import Pwd

main :: IO ()
main = do
    let solved_database = 
            solve
                [
                    Token 0 a,
                    Ch (BaseNode "L") a,
                    ParserAt 0 (BaseNode "L"),
                    End 1
                ]

    print (as solved_database)
