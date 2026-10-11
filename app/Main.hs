module Main where

import Pwd

main :: IO ()
main = do
    let expr = Node "Expr"
        exprAdd = Node "ExprAdd"
        plusTerm = Node "PlusTerm"
        term = Node "Term"
        termMul = Node "TermMul"
        starFactor = Node "StarFactor"
        factor = Node "Factor"
        parenExpr = Node "ParenExpr"
        exprClose = Node "ExprClose"
        plus = Node "Plus"
        star = Node "Star"
        open = Node "Open"
        close = Node "Close"
        atom = Node "Atom"

        input = "n+n*n"

        grammar =
            [ Alt expr exprAdd term
            , Cat exprAdd expr plusTerm
            , Cat plusTerm plus term
            , Alt term termMul factor
            , Cat termMul term starFactor
            , Cat starFactor star factor
            , Alt factor parenExpr atom
            , Cat parenExpr open exprClose
            , Cat exprClose expr close
            , Ch plus '+'
            , Ch star '*'
            , Ch open '('
            , Ch close ')'
            , Ch atom 'n'
            , Eps EpsNode
            ]

        solvedDatabase =
            solve
                ( grammar
                    ++ [ParserAt 0 expr]
                    ++ [Token i c | (i, c) <- zip [0 ..] input]
                    ++ [End (length input)]
                )

    print (accepted solvedDatabase)
