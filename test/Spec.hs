module Main where

import Control.Monad (forM_)
import Pwd
import System.Exit (exitFailure)

data TestResult = Pass | Fail String

data Test = Test String TestResult

main :: IO ()
main = do
    forM_ tests report
    let failures = [name | Test name (Fail _) <- tests]
    if null failures
        then putStrLn ("\nAll " ++ show (length tests) ++ " tests passed.")
        else do
            putStrLn ("\n" ++ show (length failures) ++ " test(s) failed.")
            exitFailure

report :: Test -> IO ()
report (Test name Pass) = putStrLn ("PASS  " ++ name)
report (Test name (Fail message)) = do
    putStrLn ("FAIL  " ++ name)
    putStrLn ("      " ++ message)

tests :: [Test]
tests =
    [ Test "terminal accepts its character and returns a leaf" testTerminalAccepts
    , Test "terminal rejects a different character" testTerminalRejects
    , Test "concatenation accepts both characters and returns a pair" testConcatenation
    , Test "concatenation rejects empty input" testConcatenationRejectsEmpty
    , Test "concatenation rejects an incomplete prefix" testConcatenationRejectsPrefix
    , Test "alternation accepts its left branch" testAlternationLeft
    , Test "alternation accepts its right branch" testAlternationRight
    , Test "alternation rejects a missing branch" testAlternationRejects
    , Test "epsilon accepts empty input and returns an epsilon tree" testEpsilonAccepts
    , Test "epsilon rejects non-empty input" testEpsilonRejectsNonEmpty
    , Test "optional sign can be absent" testOptionalSignAbsent
    , Test "optional sign can be present" testOptionalSignPresent
    , Test "recursive grammar parses one token" testRecursiveOne
    , Test "recursive grammar parses two tokens" testRecursiveTwo
    , Test "recursive grammar preserves both parses of three tokens" testRecursiveThree
    , Test "recursive grammar produces five parses of four tokens" testRecursiveFour
    , Test "incremental reSolve agrees with batch solve" testIncrementalSolve
    ]

solveInput :: [Fact] -> Node -> String -> Database
solveInput grammar start input =
    solve
        ( grammar
            ++ [ParserAt 0 start]
            ++ [Token i c | (i, c) <- zip [0 ..] input]
            ++ [End (length input)]
        )

treesAt :: Int -> Database -> [Tree]
treesAt position db = [tree | Parsed i tree <- parsed db, i == position]

expect :: (Eq a, Show a) => a -> a -> TestResult
expect expected actual
    | expected == actual = Pass
    | otherwise = Fail ("expected " ++ show expected ++ ", got " ++ show actual)

expectSet :: (Eq a, Show a) => [a] -> [a] -> TestResult
expectSet expected actual
    | sameSet expected actual = Pass
    | otherwise = Fail ("expected set " ++ show expected ++ ", got " ++ show actual)

expectAll :: [TestResult] -> TestResult
expectAll [] = Pass
expectAll (Pass : rest) = expectAll rest
expectAll (failure@(Fail _) : _) = failure

sameSet :: Eq a => [a] -> [a] -> Bool
sameSet left right =
    length left == length right
        && all (`elem` right) left

acceptedAt :: Int -> Database -> Bool
acceptedAt position db = Accepted position `elem` accepted db

terminalGrammar :: ([Fact], Node)
terminalGrammar = ([Ch atom 'a'], atom)
  where
    atom = Node "Atom"

concatenationGrammar :: ([Fact], Node)
concatenationGrammar = ([Cat pair a b, Ch a 'a', Ch b 'b'], pair)
  where
    pair = Node "Pair"
    a = Node "A"
    b = Node "B"

alternationGrammar :: ([Fact], Node)
alternationGrammar = ([Alt choice a b, Ch a 'a', Ch b 'b'], choice)
  where
    choice = Node "Choice"
    a = Node "A"
    b = Node "B"

epsilonGrammar :: ([Fact], Node)
epsilonGrammar = ([Eps EpsNode], EpsNode)

optionalSignGrammar :: ([Fact], Node)
optionalSignGrammar =
    ( [ Cat number sign digit
      , Alt sign plus EpsNode
      , Ch plus '+'
      , Eps EpsNode
      , Ch digit '7'
      ]
    , number
    )
  where
    number = Node "Number"
    sign = Node "Sign"
    plus = Node "Plus"
    digit = Node "Digit"

recursiveGrammar :: ([Fact], Node)
recursiveGrammar = ([Alt s ss atom, Cat ss s s, Ch atom 'a'], s)
  where
    s = Node "S"
    ss = Node "SS"
    atom = Node "Atom"

testTerminalAccepts :: TestResult
testTerminalAccepts =
    let (grammar, start) = terminalGrammar
        db = solveInput grammar start "a"
     in expectAll
            [ expect True (acceptedAt 1 db)
            , expectSet [Leaf 'a'] (treesAt 1 db)
            ]

testTerminalRejects :: TestResult
testTerminalRejects =
    let (grammar, start) = terminalGrammar
        db = solveInput grammar start "b"
     in expectAll
            [ expect False (acceptedAt 1 db)
            , expectSet [] (treesAt 1 db)
            ]

testConcatenation :: TestResult
testConcatenation =
    let (grammar, start) = concatenationGrammar
        db = solveInput grammar start "ab"
     in expectAll
            [ expect True (acceptedAt 2 db)
            , expectSet [Pair (Leaf 'a') (Leaf 'b')] (treesAt 2 db)
            ]

testConcatenationRejectsEmpty :: TestResult
testConcatenationRejectsEmpty =
    let (grammar, start) = concatenationGrammar
        db = solveInput grammar start ""
     in expectAll
            [ expect False (acceptedAt 0 db)
            , expectSet [] (treesAt 0 db)
            ]

testConcatenationRejectsPrefix :: TestResult
testConcatenationRejectsPrefix =
    let (grammar, start) = concatenationGrammar
        db = solveInput grammar start "a"
     in expectAll
            [ expect False (acceptedAt 1 db)
            , expectSet [] (treesAt 1 db)
            ]

testAlternationLeft :: TestResult
testAlternationLeft =
    let (grammar, start) = alternationGrammar
        db = solveInput grammar start "a"
     in expectAll
            [ expect True (acceptedAt 1 db)
            , expectSet [Leaf 'a'] (treesAt 1 db)
            ]

testAlternationRight :: TestResult
testAlternationRight =
    let (grammar, start) = alternationGrammar
        db = solveInput grammar start "b"
     in expectAll
            [ expect True (acceptedAt 1 db)
            , expectSet [Leaf 'b'] (treesAt 1 db)
            ]

testAlternationRejects :: TestResult
testAlternationRejects =
    let (grammar, start) = alternationGrammar
        db = solveInput grammar start "c"
     in expectAll
            [ expect False (acceptedAt 1 db)
            , expectSet [] (treesAt 1 db)
            ]

testEpsilonAccepts :: TestResult
testEpsilonAccepts =
    let (grammar, start) = epsilonGrammar
        db = solveInput grammar start ""
     in expectAll
            [ expect True (acceptedAt 0 db)
            , expectSet [Epsilon] (treesAt 0 db)
            ]

testEpsilonRejectsNonEmpty :: TestResult
testEpsilonRejectsNonEmpty =
    let (grammar, start) = epsilonGrammar
        db = solveInput grammar start "a"
     in expectAll
            [ expect False (acceptedAt 1 db)
            , expectSet [] (treesAt 1 db)
            ]

testOptionalSignAbsent :: TestResult
testOptionalSignAbsent =
    let (grammar, start) = optionalSignGrammar
        db = solveInput grammar start "7"
     in expectAll
            [ expect True (acceptedAt 1 db)
            , expectSet [Pair Epsilon (Leaf '7')] (treesAt 1 db)
            ]

testOptionalSignPresent :: TestResult
testOptionalSignPresent =
    let (grammar, start) = optionalSignGrammar
        db = solveInput grammar start "+7"
     in expectAll
            [ expect True (acceptedAt 2 db)
            , expectSet [Pair (Leaf '+') (Leaf '7')] (treesAt 2 db)
            ]

testRecursiveOne :: TestResult
testRecursiveOne =
    let (grammar, start) = recursiveGrammar
        db = solveInput grammar start "a"
     in expectAll
            [ expect True (acceptedAt 1 db)
            , expectSet [Leaf 'a'] (treesAt 1 db)
            ]

testRecursiveTwo :: TestResult
testRecursiveTwo =
    let (grammar, start) = recursiveGrammar
        db = solveInput grammar start "aa"
     in expectAll
            [ expect True (acceptedAt 2 db)
            , expectSet [Pair (Leaf 'a') (Leaf 'a')] (treesAt 2 db)
            ]

testRecursiveThree :: TestResult
testRecursiveThree =
    let (grammar, start) = recursiveGrammar
        db = solveInput grammar start "aaa"
        leaf = Leaf 'a'
     in expectAll
            [ expect True (acceptedAt 3 db)
            , expectSet
                [ Pair leaf (Pair leaf leaf)
                , Pair (Pair leaf leaf) leaf
                ]
                (treesAt 3 db)
            ]

testRecursiveFour :: TestResult
testRecursiveFour =
    let (grammar, start) = recursiveGrammar
        db = solveInput grammar start "aaaa"
        leaf = Leaf 'a'
     in expectAll
            [ expect True (acceptedAt 4 db)
            , expectSet
                [ Pair leaf (Pair leaf (Pair leaf leaf))
                , Pair leaf (Pair (Pair leaf leaf) leaf)
                , Pair (Pair leaf leaf) (Pair leaf leaf)
                , Pair (Pair leaf (Pair leaf leaf)) leaf
                , Pair (Pair (Pair leaf leaf) leaf) leaf
                ]
                (treesAt 4 db)
            ]

testIncrementalSolve :: TestResult
testIncrementalSolve =
    let (grammar, start) = recursiveGrammar
        batch = solveInput grammar start "aaa"
        initial = solve (grammar ++ [ParserAt 0 start])
        afterA = reSolve initial [Token 0 'a']
        afterAA = reSolve afterA [Token 1 'a']
        incremental = reSolve afterAA [Token 2 'a', End 3]
     in expectAll
            [ expectSet (accepted batch) (accepted incremental)
            , expectSet (parsed batch) (parsed incremental)
            ]
