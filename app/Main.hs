module Main where

import Pwd

main :: IO ()
main = do
    let s = Node "S"
        sa = Node "SA"
        a = Node "A"
        empty = Node "Empty"

        solvedDatabase =
            solve
                [ Alt s sa EpsNode
                , Cat sa s a
                , Ch a 'a'
                , Eps EpsNode
                , Empty empty
                , ParserAt 0 s
                , Token 0 'a'
                , Token 1 'a'
                , Token 2 'a'
                , End 3
                ]

    print (accepted solvedDatabase)
