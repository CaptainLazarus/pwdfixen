module Main where

import Pwd

main :: IO ()
main = do
    let solved_database = 
            solve
                [ 
                    Alt (BaseNode "L") (BaseNode "LT") (BaseNode "E")
                    ,Cat (BaseNode "LT") (BaseNode "L") (BaseNode "T")
                    ,Alt (BaseNode "T") (BaseNode "A") (BaseNode "B")
                    ,Ch (BaseNode "A") a
                    ,Ch (BaseNode "B") b
                    ,Eps (BaseNode "E")
                ]

    print (ns (BaseNode "L") solved_database)
