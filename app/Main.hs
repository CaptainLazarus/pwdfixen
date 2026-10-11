module Main where

import Pwd

main :: IO ()
main = do
    let s = Node "S"
        ss = Node "SS"
        atom = Node "Atom"

        input = "aaa"

        grammar =
            [ Alt s ss atom
            , Cat ss s s
            , Ch atom 'a'
            , Eps EpsNode
            ]

        solvedDatabase =
            solve
                ( grammar
                    ++ [ParserAt 0 s]
                    ++ [Token i c | (i, c) <- zip [0 ..] input]
                    ++ [End (length input)]
                )

    print (accepted solvedDatabase)
    print (parsed solvedDatabase)
