module Pwd where

----- FIXEN IMPORTS -----
import Data.HashMap.Strict (HashMap)
import qualified Data.HashMap.Strict as HashMap
import Data.HashSet (HashSet)
import qualified Data.HashSet as HashSet
import Data.Maybe
import Control.Monad
import qualified Data.PQueue.Max as Q

----- USER IMPORTS -----
import GHC.Generics
import Data.Hashable


----- USER CODE START -----
data Node = Node String
    | EpsNode
    | Derived Node Char
    | NullOf Node
    deriving (Show, Eq, Generic)
instance Hashable Node

data SppfNode = Symbol Node Int Int
    | Intermediate Node Int Int
    | Terminal Char Int Int
    | Epsilon Int
    deriving (Show, Eq, Generic)
instance Hashable SppfNode

data Packed = PackedUnary SppfNode
    | PackedBinary Int SppfNode SppfNode
    deriving (Show, Eq, Generic)
instance Hashable Packed
----- USER CODE END -----

----- FACTS -----
data Fact = Accepted Int
            | Alt Node Node Node
            | Cat Node Node Node
            | Ch Node Char
            | Derivative Char Node Node
            | DeriveAt Int Char Node
            | Empty Node
            | End Int
            | Eps Node
            | Family SppfNode Packed
            | NullParse Node Int Int
            | Nullable Node
            | Parsed Int SppfNode
            | ParserAt Int Node
            | Position Int
            | Start Node
            | Token Int Char deriving (Show, Eq)

factLeq :: Fact -> Fact -> Bool
factLeq (Accepted v0) (Accepted v'0) = (==) v0 v'0
factLeq (Alt v0 v1 v2) (Alt v'0 v'1 v'2) = ((==) v0 v'0 && ((==) v1 v'1 && (==) v2 v'2))
factLeq (Cat v0 v1 v2) (Cat v'0 v'1 v'2) = ((==) v0 v'0 && ((==) v1 v'1 && (==) v2 v'2))
factLeq (Ch v0 v1) (Ch v'0 v'1) = ((==) v0 v'0 && (==) v1 v'1)
factLeq (Derivative v0 v1 v2) (Derivative v'0 v'1 v'2) =
    ((==) v0 v'0 && ((==) v1 v'1 && (==) v2 v'2))
factLeq (DeriveAt v0 v1 v2) (DeriveAt v'0 v'1 v'2) = ((==) v0 v'0 && ((==) v1 v'1 && (==) v2 v'2))
factLeq (Empty v0) (Empty v'0) = (==) v0 v'0
factLeq (End v0) (End v'0) = (==) v0 v'0
factLeq (Eps v0) (Eps v'0) = (==) v0 v'0
factLeq (Family v0 v1) (Family v'0 v'1) = ((==) v0 v'0 && (==) v1 v'1)
factLeq (NullParse v0 v1 v2) (NullParse v'0 v'1 v'2) = ((==) v0 v'0 && ((==) v1 v'1 && (==) v2 v'2))
factLeq (Nullable v0) (Nullable v'0) = (==) v0 v'0
factLeq (Parsed v0 v1) (Parsed v'0 v'1) = ((==) v0 v'0 && (==) v1 v'1)
factLeq (ParserAt v0 v1) (ParserAt v'0 v'1) = ((==) v0 v'0 && (==) v1 v'1)
factLeq (Position v0) (Position v'0) = (==) v0 v'0
factLeq (Start v0) (Start v'0) = (==) v0 v'0
factLeq (Token v0 v1) (Token v'0 v'1) = ((==) v0 v'0 && (==) v1 v'1)
factLeq _ _ = False

maximalContour :: [Fact] -> [Fact]
maximalContour [] = []
maximalContour [x] = [x]
maximalContour (x : xs) =
  if any (factLeq x) xs
  then maximalContour xs
  else x : maximalContour (filter (\x' -> not (factLeq x' x)) xs)

data Database = Database {_factsAccepted :: HashSet Int
                , _factsAlt :: HashMap Node (HashMap Node (HashSet Node))
                , _factsCat :: HashMap Node (HashMap Node (HashSet Node))
                , _factsCh :: HashMap Node (HashSet Char)
                , _factsDerivative :: HashMap Char (HashMap Node (HashSet Node))
                , _factsDeriveAt :: HashMap Int (HashMap Char (HashSet Node))
                , _factsEmpty :: HashSet Node
                , _factsEnd :: HashSet Int
                , _factsEps :: HashSet Node
                , _factsFamily :: HashMap SppfNode (HashSet Packed)
                , _factsNullParse :: HashMap Node (HashMap Int (HashSet Int))
                , _factsNullable :: HashSet Node
                , _factsParsed :: HashMap Int (HashSet SppfNode)
                , _factsParserAt :: HashMap Int (HashSet Node)
                , _factsPosition :: HashSet Int
                , _factsStart :: HashSet Node
                , _factsToken :: HashMap Int (HashSet Char)} deriving (Eq)

emptyDb :: Database
emptyDb =
    Database {_factsAccepted = HashSet.empty
    , _factsAlt = HashMap.empty
    , _factsCat = HashMap.empty
    , _factsCh = HashMap.empty
    , _factsDerivative = HashMap.empty
    , _factsDeriveAt = HashMap.empty
    , _factsEmpty = HashSet.empty
    , _factsEnd = HashSet.empty
    , _factsEps = HashSet.empty
    , _factsFamily = HashMap.empty
    , _factsNullParse = HashMap.empty
    , _factsNullable = HashSet.empty
    , _factsParsed = HashMap.empty
    , _factsParserAt = HashMap.empty
    , _factsPosition = HashSet.empty
    , _factsStart = HashSet.empty
    , _factsToken = HashMap.empty}

infix 0 |=
(|=) :: Database -> Fact -> Bool
(|=) db (Accepted _v0) = HashSet.member _v0 (_factsAccepted db)
(|=) db (Alt _v0 _v1 _v2) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsAlt db);
      return (fromMaybe False (do {
        step1 <- HashMap.lookup _v1 step0;
        return (HashSet.member _v2 step1)
      }))
    })
(|=) db (Cat _v0 _v1 _v2) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsCat db);
      return (fromMaybe False (do {
        step1 <- HashMap.lookup _v1 step0;
        return (HashSet.member _v2 step1)
      }))
    })
(|=) db (Ch _v0 _v1) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsCh db);
      return (HashSet.member _v1 step0)
    })
(|=) db (Derivative _v0 _v1 _v2) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsDerivative db);
      return (fromMaybe False (do {
        step1 <- HashMap.lookup _v1 step0;
        return (HashSet.member _v2 step1)
      }))
    })
(|=) db (DeriveAt _v0 _v1 _v2) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsDeriveAt db);
      return (fromMaybe False (do {
        step1 <- HashMap.lookup _v1 step0;
        return (HashSet.member _v2 step1)
      }))
    })
(|=) db (Empty _v0) = HashSet.member _v0 (_factsEmpty db)
(|=) db (End _v0) = HashSet.member _v0 (_factsEnd db)
(|=) db (Eps _v0) = HashSet.member _v0 (_factsEps db)
(|=) db (Family _v0 _v1) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsFamily db);
      return (HashSet.member _v1 step0)
    })
(|=) db (NullParse _v0 _v1 _v2) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsNullParse db);
      return (fromMaybe False (do {
        step1 <- HashMap.lookup _v1 step0;
        return (HashSet.member _v2 step1)
      }))
    })
(|=) db (Nullable _v0) = HashSet.member _v0 (_factsNullable db)
(|=) db (Parsed _v0 _v1) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsParsed db);
      return (HashSet.member _v1 step0)
    })
(|=) db (ParserAt _v0 _v1) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsParserAt db);
      return (HashSet.member _v1 step0)
    })
(|=) db (Position _v0) = HashSet.member _v0 (_factsPosition db)
(|=) db (Start _v0) = HashSet.member _v0 (_factsStart db)
(|=) db (Token _v0 _v1) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsToken db);
      return (HashSet.member _v1 step0)
    })

insertToDb :: Database -> Fact -> Database
insertToDb db (Accepted _v0) =
    db {_factsAccepted = let {
      new_fact = HashSet.singleton _v0
    } in HashSet.union new_fact (_factsAccepted db)}
insertToDb db (Alt _v0 _v1 _v2) =
    db {_factsAlt = let {
      new_fact = HashMap.singleton _v0 (HashMap.singleton _v1 (HashSet.singleton _v2))
    } in HashMap.unionWith (HashMap.unionWith HashSet.union) new_fact (_factsAlt db)}
insertToDb db (Cat _v0 _v1 _v2) =
    db {_factsCat = let {
      new_fact = HashMap.singleton _v0 (HashMap.singleton _v1 (HashSet.singleton _v2))
    } in HashMap.unionWith (HashMap.unionWith HashSet.union) new_fact (_factsCat db)}
insertToDb db (Ch _v0 _v1) =
    db {_factsCh = let {
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
    } in HashMap.unionWith HashSet.union new_fact (_factsCh db)}
insertToDb db (Derivative _v0 _v1 _v2) =
    db {_factsDerivative = let {
      new_fact = HashMap.singleton _v0 (HashMap.singleton _v1 (HashSet.singleton _v2))
    } in HashMap.unionWith (HashMap.unionWith HashSet.union) new_fact (_factsDerivative db)}
insertToDb db (DeriveAt _v0 _v1 _v2) =
    db {_factsDeriveAt = let {
      new_fact = HashMap.singleton _v0 (HashMap.singleton _v1 (HashSet.singleton _v2))
    } in HashMap.unionWith (HashMap.unionWith HashSet.union) new_fact (_factsDeriveAt db)}
insertToDb db (Empty _v0) =
    db {_factsEmpty = let {
      new_fact = HashSet.singleton _v0
    } in HashSet.union new_fact (_factsEmpty db)}
insertToDb db (End _v0) =
    db {_factsEnd = let {
      new_fact = HashSet.singleton _v0
    } in HashSet.union new_fact (_factsEnd db)}
insertToDb db (Eps _v0) =
    db {_factsEps = let {
      new_fact = HashSet.singleton _v0
    } in HashSet.union new_fact (_factsEps db)}
insertToDb db (Family _v0 _v1) =
    db {_factsFamily = let {
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
    } in HashMap.unionWith HashSet.union new_fact (_factsFamily db)}
insertToDb db (NullParse _v0 _v1 _v2) =
    db {_factsNullParse = let {
      new_fact = HashMap.singleton _v0 (HashMap.singleton _v1 (HashSet.singleton _v2))
    } in HashMap.unionWith (HashMap.unionWith HashSet.union) new_fact (_factsNullParse db)}
insertToDb db (Nullable _v0) =
    db {_factsNullable = let {
      new_fact = HashSet.singleton _v0
    } in HashSet.union new_fact (_factsNullable db)}
insertToDb db (Parsed _v0 _v1) =
    db {_factsParsed = let {
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
    } in HashMap.unionWith HashSet.union new_fact (_factsParsed db)}
insertToDb db (ParserAt _v0 _v1) =
    db {_factsParserAt = let {
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
    } in HashMap.unionWith HashSet.union new_fact (_factsParserAt db)}
insertToDb db (Position _v0) =
    db {_factsPosition = let {
      new_fact = HashSet.singleton _v0
    } in HashSet.union new_fact (_factsPosition db)}
insertToDb db (Start _v0) =
    db {_factsStart = let {
      new_fact = HashSet.singleton _v0
    } in HashSet.union new_fact (_factsStart db)}
insertToDb db (Token _v0 _v1) =
    db {_factsToken = let {
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
    } in HashMap.unionWith HashSet.union new_fact (_factsToken db)}

mergeContour :: Fact -> Database -> [Fact]
mergeContour f@(Accepted _) _ = [f]
mergeContour f@(Alt _ _ _) _ = [f]
mergeContour f@(Cat _ _ _) _ = [f]
mergeContour f@(Ch _ _) _ = [f]
mergeContour f@(Derivative _ _ _) _ = [f]
mergeContour f@(DeriveAt _ _ _) _ = [f]
mergeContour f@(Empty _) _ = [f]
mergeContour f@(End _) _ = [f]
mergeContour f@(Eps _) _ = [f]
mergeContour f@(Family _ _) _ = [f]
mergeContour f@(NullParse _ _ _) _ = [f]
mergeContour f@(Nullable _) _ = [f]
mergeContour f@(Parsed _ _) _ = [f]
mergeContour f@(ParserAt _ _) _ = [f]
mergeContour f@(Position _) _ = [f]
mergeContour f@(Start _) _ = [f]
mergeContour f@(Token _ _) _ = [f]

data RuleInstance = Init Fact
                    | RuleAccept Int Node
                    | UnnamedRule136 Node
                    | UnnamedRule149 Node Node Node
                    | UnnamedRule162 Node Node Node
                    | UnnamedRule178 Node Node Node
                    | UnnamedRule227 Char Int Node
                    | UnnamedRule246 Char Int Node Node
                    | UnnamedRule270 Char Int Node Node Node
                    | UnnamedRule289 Char Int Node Node
                    | UnnamedRule313 Char Int Node Node Node
                    | UnnamedRule332 Char Int Node Node Node
                    | UnnamedRule370 Char Int Node Node Node Node
                    | UnnamedRule408 Char Int Node Node Node Node
                    | UnnamedRule430 Char Int Node Node Node
                    | UnnamedRule455 Char Int Node Node
                    | UnnamedRule514 Int
                    | UnnamedRule528 Int
                    | UnnamedRule536 Int
                    | UnnamedRule545 Int Node
                    | UnnamedRule560 Int Node
                    | UnnamedRule612 Int Node
                    | UnnamedRule644 Char Int Node
                    | UnnamedRule681 Char Int Node
                    | UnnamedRule766 Char Int Node
                    | UnnamedRule776 Node
                    | UnnamedRule795 Int Int Node Node
                    | UnnamedRule857 Int Int Node Node
                    | UnnamedRule876 Int Int Node Node
                    | UnnamedRule938 Int Int Node Node
                    | UnnamedRule962 Int Int Int Node Node Node
                    | UnnamedRule1052 Int Int Int Node Node Node
                    | UnnamedRule1087 Char Int Int Node Node
                    | UnnamedRule1165 Char Int Int Node Node
                    | UnnamedRule1206 Char Int Node Node Node Node
                    | UnnamedRule1258 Char Int Node Node Node Node
                    | UnnamedRule1296 Int Int Node Node
                    | UnnamedRule1361 Int Int Node Node deriving (Show)

evaluate :: RuleInstance -> [Fact]
evaluate (Init f) = [f]
evaluate (RuleAccept i p) = [Accepted i]
evaluate (UnnamedRule136 n) = [Nullable n]
evaluate (UnnamedRule149 l p r) = [Nullable p]
evaluate (UnnamedRule162 l p r) = [Nullable p]
evaluate (UnnamedRule178 l p r) = [Nullable p]
evaluate (UnnamedRule227 c i p) = [DeriveAt i c p]
evaluate (UnnamedRule246 c i l p) = [DeriveAt i c l]
evaluate (UnnamedRule270 c i l l' p) = [Derivative c p l']
evaluate (UnnamedRule289 c i p r) = [DeriveAt i c r]
evaluate (UnnamedRule313 c i p r r') = [Derivative c p r']
evaluate (UnnamedRule332 c i l p r) = [DeriveAt i c l]
evaluate (UnnamedRule370 c i l l' p r) = [Derivative c p (Derived p c)]
evaluate (UnnamedRule408 c i l l' p r) = [Cat (Derived p c) l' r]
evaluate (UnnamedRule430 c i l p r) = [DeriveAt i c r]
evaluate (UnnamedRule455 c i p p') = [ParserAt ((+) i 1) p']
evaluate (UnnamedRule514 i) = [Position i]
evaluate (UnnamedRule528 i) = [Position ((+) i 1)]
evaluate (UnnamedRule536 i) = [Position i]
evaluate (UnnamedRule545 _ p) = [Start p]
evaluate (UnnamedRule560 i p) = [NullParse p i i]
evaluate (UnnamedRule612 i p) = [Family (Intermediate p i i) (PackedUnary (Epsilon i))]
evaluate (UnnamedRule644 c i p) = [Derivative c p (Derived p c)]
evaluate (UnnamedRule681 c i p) = [NullParse (Derived p c) i ((+) i 1)]
evaluate (UnnamedRule766 c i p) =
    [Family (Intermediate (Derived p c) i ((+) i 1)) (PackedUnary (Terminal c i ((+) i 1)))]
evaluate (UnnamedRule776 p) = [Nullable p]
evaluate (UnnamedRule795 i j l p) = [NullParse p i j]
evaluate (UnnamedRule857 i j l p) = [Family (Intermediate p i j) (PackedUnary (Intermediate l i j))]
evaluate (UnnamedRule876 i j p r) = [NullParse p i j]
evaluate (UnnamedRule938 i j p r) = [Family (Intermediate p i j) (PackedUnary (Intermediate r i j))]
evaluate (UnnamedRule962 i j k l p r) = [NullParse p i j]
evaluate (UnnamedRule1052 i j k l p r) =
    [Family (Intermediate p i j) (PackedBinary k (Intermediate l i k) (Intermediate r k j))]
evaluate (UnnamedRule1087 c i k l p) = [NullParse (NullOf l) i k]
evaluate (UnnamedRule1165 c i k l p) =
    [Family (Intermediate (NullOf l) i k) (PackedUnary (Intermediate l i k))]
evaluate (UnnamedRule1206 c i l p r r') = [Derivative c p (Derived p c)]
evaluate (UnnamedRule1258 c i l p r r') = [Cat (Derived p c) (NullOf l) r']
evaluate (UnnamedRule1296 _ j p s) = [Parsed j (Symbol s 0 j)]
evaluate (UnnamedRule1361 _ j p s) = [Family (Symbol s 0 j) (PackedUnary (Intermediate p 0 j))]

instance Eq RuleInstance where
  f == f' = not (f < f' || f' < f)

instance Ord RuleInstance where { (<=) _ (Init _) = True; (<=) _ _ = False }

type Queue = Q.MaxQueue RuleInstance



----- STEP FUNCTION -----

step :: Database -> Fact -> Queue -> Queue
step db fact q =
    case fact of {
      Alt _t0 _t1 _t2 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        let { _v2_0 = _t2 };
        concat [ do {
          (_v3_0, step0) <- HashMap.toList (_factsDeriveAt db);
          (_v4_0, step1) <- HashMap.toList step0;
          guard (HashSet.member _v0_0 step1);
          concat [ do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsDerivative db));
            step3 <- maybeToList (HashMap.lookup _v2_0 step2);
            _v5_0 <- HashSet.toList step3;
            let { rule_instance = UnnamedRule313 _v4_0 _v3_0 _v0_0 _v2_0 _v5_0 };
            return rule_instance
          }
          , do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsDerivative db));
            step3 <- maybeToList (HashMap.lookup _v1_0 step2);
            _v5_0 <- HashSet.toList step3;
            let { rule_instance = UnnamedRule270 _v4_0 _v3_0 _v1_0 _v5_0 _v0_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = UnnamedRule246 _v4_0 _v3_0 _v1_0 _v0_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = UnnamedRule289 _v4_0 _v3_0 _v0_0 _v2_0 };
            return rule_instance
          } ]
        }
        , do {
          step0 <- maybeToList (HashMap.lookup _v2_0 (_factsNullParse db));
          (_v3_0, step1) <- HashMap.toList step0;
          _v4_0 <- HashSet.toList step1;
          concat [ do {
            let { rule_instance = UnnamedRule876 _v3_0 _v4_0 _v0_0 _v2_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = UnnamedRule938 _v3_0 _v4_0 _v0_0 _v2_0 };
            return rule_instance
          } ]
        }
        , do {
          step0 <- maybeToList (HashMap.lookup _v1_0 (_factsNullParse db));
          (_v3_0, step1) <- HashMap.toList step0;
          _v4_0 <- HashSet.toList step1;
          concat [ do {
            let { rule_instance = UnnamedRule795 _v3_0 _v4_0 _v1_0 _v0_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = UnnamedRule857 _v3_0 _v4_0 _v1_0 _v0_0 };
            return rule_instance
          } ]
        }
        , do {
          guard (HashSet.member _v2_0 (_factsNullable db));
          let { rule_instance = UnnamedRule162 _v1_0 _v0_0 _v2_0 };
          return rule_instance
        }
        , do {
          guard (HashSet.member _v1_0 (_factsNullable db));
          let { rule_instance = UnnamedRule149 _v1_0 _v0_0 _v2_0 };
          return rule_instance
        } ]
      }));
      Cat _t0 _t1 _t2 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        let { _v2_0 = _t2 };
        concat [ do {
          (_v3_0, step0) <- HashMap.toList (_factsDeriveAt db);
          (_v4_0, step1) <- HashMap.toList step0;
          guard (HashSet.member _v0_0 step1);
          concat [ do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsDerivative db));
            step3 <- maybeToList (HashMap.lookup _v2_0 step2);
            _v5_0 <- HashSet.toList step3;
            guard (HashSet.member _v1_0 (_factsNullable db));
            concat [ do {
              let { rule_instance = UnnamedRule1206 _v4_0 _v3_0 _v1_0 _v0_0 _v2_0 _v5_0 };
              return rule_instance
            }
            , do {
              let { rule_instance = UnnamedRule1258 _v4_0 _v3_0 _v1_0 _v0_0 _v2_0 _v5_0 };
              return rule_instance
            } ]
          }
          , do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsDerivative db));
            step3 <- maybeToList (HashMap.lookup _v1_0 step2);
            _v5_0 <- HashSet.toList step3;
            concat [ do {
              let { rule_instance = UnnamedRule370 _v4_0 _v3_0 _v1_0 _v5_0 _v0_0 _v2_0 };
              return rule_instance
            }
            , do {
              let { rule_instance = UnnamedRule408 _v4_0 _v3_0 _v1_0 _v5_0 _v0_0 _v2_0 };
              return rule_instance
            } ]
          }
          , do {
            step2 <- maybeToList (HashMap.lookup _v1_0 (_factsNullParse db));
            (_v5_0, step3) <- HashMap.toList step2;
            guard (HashSet.member _v3_0 step3);
            concat [ do {
              let { rule_instance = UnnamedRule1087 _v4_0 _v5_0 _v3_0 _v1_0 _v0_0 };
              return rule_instance
            }
            , do {
              let { rule_instance = UnnamedRule1165 _v4_0 _v5_0 _v3_0 _v1_0 _v0_0 };
              return rule_instance
            } ]
          }
          , do {
            guard (HashSet.member _v1_0 (_factsNullable db));
            let { rule_instance = UnnamedRule430 _v4_0 _v3_0 _v1_0 _v0_0 _v2_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = UnnamedRule332 _v4_0 _v3_0 _v1_0 _v0_0 _v2_0 };
            return rule_instance
          } ]
        }
        , do {
          step0 <- maybeToList (HashMap.lookup _v1_0 (_factsNullParse db));
          (_v3_0, step1) <- HashMap.toList step0;
          _v4_0 <- HashSet.toList step1;
          step2 <- maybeToList (HashMap.lookup _v2_0 (_factsNullParse db));
          step3 <- maybeToList (HashMap.lookup _v4_0 step2);
          _v5_0 <- HashSet.toList step3;
          concat [ do {
            let { rule_instance = UnnamedRule962 _v3_0 _v5_0 _v4_0 _v1_0 _v0_0 _v2_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = UnnamedRule1052 _v3_0 _v5_0 _v4_0 _v1_0 _v0_0 _v2_0 };
            return rule_instance
          } ]
        }
        , do {
          guard (HashSet.member _v1_0 (_factsNullable db));
          guard (HashSet.member _v2_0 (_factsNullable db));
          let { rule_instance = UnnamedRule178 _v1_0 _v0_0 _v2_0 };
          return rule_instance
        } ]
      }));
      Ch _t0 _t1 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        (_v2_0, step0) <- HashMap.toList (_factsDeriveAt db);
        step1 <- maybeToList (HashMap.lookup _v1_0 step0);
        guard (HashSet.member _v0_0 step1);
        concat [ do {
          let { rule_instance = UnnamedRule644 _v1_0 _v2_0 _v0_0 };
          return rule_instance
        }
        , do { let { rule_instance = UnnamedRule681 _v1_0 _v2_0 _v0_0 }; return rule_instance }
        , do { let { rule_instance = UnnamedRule766 _v1_0 _v2_0 _v0_0 }; return rule_instance } ]
      }));
      Derivative _t0 _t1 _t2 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        let { _v2_0 = _t2 };
        concat [ do {
          (_v3_0, step0) <- HashMap.toList (_factsDeriveAt db);
          step1 <- maybeToList (HashMap.lookup _v0_0 step0);
          _v4_0 <- HashSet.toList step1;
          concat [ do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsAlt db));
            (_v5_0, step3) <- HashMap.toList step2;
            guard (HashSet.member _v1_0 step3);
            let { rule_instance = UnnamedRule313 _v0_0 _v3_0 _v4_0 _v1_0 _v2_0 };
            return rule_instance
          }
          , do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsAlt db));
            step3 <- maybeToList (HashMap.lookup _v1_0 step2);
            _v5_0 <- HashSet.toList step3;
            let { rule_instance = UnnamedRule270 _v0_0 _v3_0 _v1_0 _v2_0 _v4_0 };
            return rule_instance
          }
          , do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsCat db));
            (_v5_0, step3) <- HashMap.toList step2;
            guard (HashSet.member _v1_0 step3);
            guard (HashSet.member _v5_0 (_factsNullable db));
            concat [ do {
              let { rule_instance = UnnamedRule1206 _v0_0 _v3_0 _v5_0 _v4_0 _v1_0 _v2_0 };
              return rule_instance
            }
            , do {
              let { rule_instance = UnnamedRule1258 _v0_0 _v3_0 _v5_0 _v4_0 _v1_0 _v2_0 };
              return rule_instance
            } ]
          }
          , do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsCat db));
            step3 <- maybeToList (HashMap.lookup _v1_0 step2);
            _v5_0 <- HashSet.toList step3;
            concat [ do {
              let { rule_instance = UnnamedRule370 _v0_0 _v3_0 _v1_0 _v2_0 _v4_0 _v5_0 };
              return rule_instance
            }
            , do {
              let { rule_instance = UnnamedRule408 _v0_0 _v3_0 _v1_0 _v2_0 _v4_0 _v5_0 };
              return rule_instance
            } ]
          } ]
        }
        , do {
          (_v3_0, step0) <- HashMap.toList (_factsParserAt db);
          guard (HashSet.member _v1_0 step0);
          step1 <- maybeToList (HashMap.lookup _v3_0 (_factsToken db));
          guard (HashSet.member _v0_0 step1);
          let { rule_instance = UnnamedRule455 _v0_0 _v3_0 _v1_0 _v2_0 };
          return rule_instance
        } ]
      }));
      DeriveAt _t0 _t1 _t2 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        let { _v2_0 = _t2 };
        concat [ do {
          step0 <- maybeToList (HashMap.lookup _v2_0 (_factsAlt db));
          (_v3_0, step1) <- HashMap.toList step0;
          _v4_0 <- HashSet.toList step1;
          concat [ do {
            step2 <- maybeToList (HashMap.lookup _v1_0 (_factsDerivative db));
            step3 <- maybeToList (HashMap.lookup _v4_0 step2);
            _v5_0 <- HashSet.toList step3;
            let { rule_instance = UnnamedRule313 _v1_0 _v0_0 _v2_0 _v4_0 _v5_0 };
            return rule_instance
          }
          , do {
            step2 <- maybeToList (HashMap.lookup _v1_0 (_factsDerivative db));
            step3 <- maybeToList (HashMap.lookup _v3_0 step2);
            _v5_0 <- HashSet.toList step3;
            let { rule_instance = UnnamedRule270 _v1_0 _v0_0 _v3_0 _v5_0 _v2_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = UnnamedRule246 _v1_0 _v0_0 _v3_0 _v2_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = UnnamedRule289 _v1_0 _v0_0 _v2_0 _v4_0 };
            return rule_instance
          } ]
        }
        , do {
          step0 <- maybeToList (HashMap.lookup _v2_0 (_factsCat db));
          (_v3_0, step1) <- HashMap.toList step0;
          _v4_0 <- HashSet.toList step1;
          concat [ do {
            step2 <- maybeToList (HashMap.lookup _v1_0 (_factsDerivative db));
            step3 <- maybeToList (HashMap.lookup _v4_0 step2);
            _v5_0 <- HashSet.toList step3;
            guard (HashSet.member _v3_0 (_factsNullable db));
            concat [ do {
              let { rule_instance = UnnamedRule1206 _v1_0 _v0_0 _v3_0 _v2_0 _v4_0 _v5_0 };
              return rule_instance
            }
            , do {
              let { rule_instance = UnnamedRule1258 _v1_0 _v0_0 _v3_0 _v2_0 _v4_0 _v5_0 };
              return rule_instance
            } ]
          }
          , do {
            step2 <- maybeToList (HashMap.lookup _v1_0 (_factsDerivative db));
            step3 <- maybeToList (HashMap.lookup _v3_0 step2);
            _v5_0 <- HashSet.toList step3;
            concat [ do {
              let { rule_instance = UnnamedRule370 _v1_0 _v0_0 _v3_0 _v5_0 _v2_0 _v4_0 };
              return rule_instance
            }
            , do {
              let { rule_instance = UnnamedRule408 _v1_0 _v0_0 _v3_0 _v5_0 _v2_0 _v4_0 };
              return rule_instance
            } ]
          }
          , do {
            step2 <- maybeToList (HashMap.lookup _v3_0 (_factsNullParse db));
            (_v5_0, step3) <- HashMap.toList step2;
            guard (HashSet.member _v0_0 step3);
            concat [ do {
              let { rule_instance = UnnamedRule1087 _v1_0 _v5_0 _v0_0 _v3_0 _v2_0 };
              return rule_instance
            }
            , do {
              let { rule_instance = UnnamedRule1165 _v1_0 _v5_0 _v0_0 _v3_0 _v2_0 };
              return rule_instance
            } ]
          }
          , do {
            guard (HashSet.member _v3_0 (_factsNullable db));
            let { rule_instance = UnnamedRule430 _v1_0 _v0_0 _v3_0 _v2_0 _v4_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = UnnamedRule332 _v1_0 _v0_0 _v3_0 _v2_0 _v4_0 };
            return rule_instance
          } ]
        }
        , do {
          step0 <- maybeToList (HashMap.lookup _v2_0 (_factsCh db));
          guard (HashSet.member _v1_0 step0);
          concat [ do {
            let { rule_instance = UnnamedRule644 _v1_0 _v0_0 _v2_0 };
            return rule_instance
          }
          , do { let { rule_instance = UnnamedRule681 _v1_0 _v0_0 _v2_0 }; return rule_instance }
          , do { let { rule_instance = UnnamedRule766 _v1_0 _v0_0 _v2_0 }; return rule_instance } ]
        } ]
      }));
      End _t0 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        concat [ do {
          step0 <- maybeToList (HashMap.lookup _v0_0 (_factsParserAt db));
          _v1_0 <- HashSet.toList step0;
          guard (HashSet.member _v1_0 (_factsNullable db));
          let { rule_instance = RuleAccept _v0_0 _v1_0 };
          return rule_instance
        }
        , do {
          _v1_0 <- HashSet.toList (_factsStart db);
          step0 <- maybeToList (HashMap.lookup _v0_0 (_factsParserAt db));
          _v2_0 <- HashSet.toList step0;
          step1 <- maybeToList (HashMap.lookup _v2_0 (_factsNullParse db));
          (_v3_0, step2) <- HashMap.toList step1;
          guard (HashSet.member _v0_0 step2);
          concat [ do {
            0 <- [_v3_0];
            let { rule_instance = UnnamedRule1296 _v3_0 _v0_0 _v2_0 _v1_0 };
            return rule_instance
          }
          , do {
            0 <- [_v3_0];
            let { rule_instance = UnnamedRule1361 _v3_0 _v0_0 _v2_0 _v1_0 };
            return rule_instance
          } ]
        }
        , do { let { rule_instance = UnnamedRule536 _v0_0 }; return rule_instance } ]
      }));
      Eps _t0 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        concat [ do {
          _v1_0 <- HashSet.toList (_factsPosition db);
          concat [ do { let { rule_instance = UnnamedRule560 _v1_0 _v0_0 }; return rule_instance }
          , do { let { rule_instance = UnnamedRule612 _v1_0 _v0_0 }; return rule_instance } ]
        }
        , do { let { rule_instance = UnnamedRule136 _v0_0 }; return rule_instance } ]
      }));
      NullParse _t0 _t1 _t2 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        let { _v2_0 = _t2 };
        concat [ do {
          (_v3_0, step0) <- HashMap.toList (_factsAlt db);
          (_v4_0, step1) <- HashMap.toList step0;
          guard (HashSet.member _v0_0 step1);
          concat [ do {
            let { rule_instance = UnnamedRule876 _v1_0 _v2_0 _v3_0 _v0_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = UnnamedRule938 _v1_0 _v2_0 _v3_0 _v0_0 };
            return rule_instance
          } ]
        }
        , do {
          (_v3_0, step0) <- HashMap.toList (_factsAlt db);
          step1 <- maybeToList (HashMap.lookup _v0_0 step0);
          _v4_0 <- HashSet.toList step1;
          concat [ do {
            let { rule_instance = UnnamedRule795 _v1_0 _v2_0 _v0_0 _v3_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = UnnamedRule857 _v1_0 _v2_0 _v0_0 _v3_0 };
            return rule_instance
          } ]
        }
        , do {
          (_v3_0, step0) <- HashMap.toList (_factsCat db);
          (_v4_0, step1) <- HashMap.toList step0;
          guard (HashSet.member _v0_0 step1);
          step2 <- maybeToList (HashMap.lookup _v4_0 (_factsNullParse db));
          (_v5_0, step3) <- HashMap.toList step2;
          guard (HashSet.member _v1_0 step3);
          concat [ do {
            let { rule_instance = UnnamedRule962 _v5_0 _v2_0 _v1_0 _v4_0 _v3_0 _v0_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = UnnamedRule1052 _v5_0 _v2_0 _v1_0 _v4_0 _v3_0 _v0_0 };
            return rule_instance
          } ]
        }
        , do {
          (_v3_0, step0) <- HashMap.toList (_factsCat db);
          step1 <- maybeToList (HashMap.lookup _v0_0 step0);
          _v4_0 <- HashSet.toList step1;
          step2 <- maybeToList (HashMap.lookup _v4_0 (_factsNullParse db));
          step3 <- maybeToList (HashMap.lookup _v2_0 step2);
          _v5_0 <- HashSet.toList step3;
          concat [ do {
            let { rule_instance = UnnamedRule962 _v1_0 _v5_0 _v2_0 _v0_0 _v3_0 _v4_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = UnnamedRule1052 _v1_0 _v5_0 _v2_0 _v0_0 _v3_0 _v4_0 };
            return rule_instance
          } ]
        }
        , do {
          step0 <- maybeToList (HashMap.lookup _v2_0 (_factsDeriveAt db));
          (_v3_0, step1) <- HashMap.toList step0;
          _v4_0 <- HashSet.toList step1;
          step2 <- maybeToList (HashMap.lookup _v4_0 (_factsCat db));
          step3 <- maybeToList (HashMap.lookup _v0_0 step2);
          _v5_0 <- HashSet.toList step3;
          concat [ do {
            let { rule_instance = UnnamedRule1087 _v3_0 _v1_0 _v2_0 _v0_0 _v4_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = UnnamedRule1165 _v3_0 _v1_0 _v2_0 _v0_0 _v4_0 };
            return rule_instance
          } ]
        }
        , do {
          guard (HashSet.member _v2_0 (_factsEnd db));
          _v3_0 <- HashSet.toList (_factsStart db);
          step0 <- maybeToList (HashMap.lookup _v2_0 (_factsParserAt db));
          guard (HashSet.member _v0_0 step0);
          concat [ do {
            0 <- [_v1_0];
            let { rule_instance = UnnamedRule1296 _v1_0 _v2_0 _v0_0 _v3_0 };
            return rule_instance
          }
          , do {
            0 <- [_v1_0];
            let { rule_instance = UnnamedRule1361 _v1_0 _v2_0 _v0_0 _v3_0 };
            return rule_instance
          } ]
        }
        , do { let { rule_instance = UnnamedRule776 _v0_0 }; return rule_instance } ]
      }));
      Nullable _t0 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        concat [ do {
          (_v1_0, step0) <- HashMap.toList (_factsAlt db);
          (_v2_0, step1) <- HashMap.toList step0;
          guard (HashSet.member _v0_0 step1);
          let { rule_instance = UnnamedRule162 _v2_0 _v1_0 _v0_0 };
          return rule_instance
        }
        , do {
          (_v1_0, step0) <- HashMap.toList (_factsAlt db);
          step1 <- maybeToList (HashMap.lookup _v0_0 step0);
          _v2_0 <- HashSet.toList step1;
          let { rule_instance = UnnamedRule149 _v0_0 _v1_0 _v2_0 };
          return rule_instance
        }
        , do {
          (_v1_0, step0) <- HashMap.toList (_factsCat db);
          (_v2_0, step1) <- HashMap.toList step0;
          guard (HashSet.member _v0_0 step1);
          guard (HashSet.member _v2_0 (_factsNullable db));
          let { rule_instance = UnnamedRule178 _v2_0 _v1_0 _v0_0 };
          return rule_instance
        }
        , do {
          (_v1_0, step0) <- HashMap.toList (_factsCat db);
          step1 <- maybeToList (HashMap.lookup _v0_0 step0);
          _v2_0 <- HashSet.toList step1;
          guard (HashSet.member _v2_0 (_factsNullable db));
          let { rule_instance = UnnamedRule178 _v0_0 _v1_0 _v2_0 };
          return rule_instance
        }
        , do {
          (_v1_0, step0) <- HashMap.toList (_factsDeriveAt db);
          (_v2_0, step1) <- HashMap.toList step0;
          _v3_0 <- HashSet.toList step1;
          step2 <- maybeToList (HashMap.lookup _v3_0 (_factsCat db));
          step3 <- maybeToList (HashMap.lookup _v0_0 step2);
          _v4_0 <- HashSet.toList step3;
          concat [ do {
            step4 <- maybeToList (HashMap.lookup _v2_0 (_factsDerivative db));
            step5 <- maybeToList (HashMap.lookup _v4_0 step4);
            _v5_0 <- HashSet.toList step5;
            concat [ do {
              let { rule_instance = UnnamedRule1206 _v2_0 _v1_0 _v0_0 _v3_0 _v4_0 _v5_0 };
              return rule_instance
            }
            , do {
              let { rule_instance = UnnamedRule1258 _v2_0 _v1_0 _v0_0 _v3_0 _v4_0 _v5_0 };
              return rule_instance
            } ]
          }
          , do {
            let { rule_instance = UnnamedRule430 _v2_0 _v1_0 _v0_0 _v3_0 _v4_0 };
            return rule_instance
          } ]
        }
        , do {
          _v1_0 <- HashSet.toList (_factsEnd db);
          step0 <- maybeToList (HashMap.lookup _v1_0 (_factsParserAt db));
          guard (HashSet.member _v0_0 step0);
          let { rule_instance = RuleAccept _v1_0 _v0_0 };
          return rule_instance
        } ]
      }));
      ParserAt _t0 _t1 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        concat [ do {
          guard (HashSet.member _v0_0 (_factsEnd db));
          concat [ do {
            guard (HashSet.member _v1_0 (_factsNullable db));
            let { rule_instance = RuleAccept _v0_0 _v1_0 };
            return rule_instance
          }
          , do {
            _v2_0 <- HashSet.toList (_factsStart db);
            step0 <- maybeToList (HashMap.lookup _v1_0 (_factsNullParse db));
            (_v3_0, step1) <- HashMap.toList step0;
            guard (HashSet.member _v0_0 step1);
            concat [ do {
              0 <- [_v3_0];
              let { rule_instance = UnnamedRule1296 _v3_0 _v0_0 _v1_0 _v2_0 };
              return rule_instance
            }
            , do {
              0 <- [_v3_0];
              let { rule_instance = UnnamedRule1361 _v3_0 _v0_0 _v1_0 _v2_0 };
              return rule_instance
            } ]
          } ]
        }
        , do {
          step0 <- maybeToList (HashMap.lookup _v0_0 (_factsToken db));
          _v2_0 <- HashSet.toList step0;
          concat [ do {
            step1 <- maybeToList (HashMap.lookup _v2_0 (_factsDerivative db));
            step2 <- maybeToList (HashMap.lookup _v1_0 step1);
            _v3_0 <- HashSet.toList step2;
            let { rule_instance = UnnamedRule455 _v2_0 _v0_0 _v1_0 _v3_0 };
            return rule_instance
          }
          , do { let { rule_instance = UnnamedRule227 _v2_0 _v0_0 _v1_0 }; return rule_instance } ]
        }
        , do {
          0 <- [_v0_0];
          let { rule_instance = UnnamedRule545 _v0_0 _v1_0 };
          return rule_instance
        } ]
      }));
      Position _t0 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        _v1_0 <- HashSet.toList (_factsEps db);
        concat [ do { let { rule_instance = UnnamedRule560 _v0_0 _v1_0 }; return rule_instance }
        , do { let { rule_instance = UnnamedRule612 _v0_0 _v1_0 }; return rule_instance } ]
      }));
      Start _t0 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        _v1_0 <- HashSet.toList (_factsEnd db);
        step0 <- maybeToList (HashMap.lookup _v1_0 (_factsParserAt db));
        _v2_0 <- HashSet.toList step0;
        step1 <- maybeToList (HashMap.lookup _v2_0 (_factsNullParse db));
        (_v3_0, step2) <- HashMap.toList step1;
        guard (HashSet.member _v1_0 step2);
        concat [ do {
          0 <- [_v3_0];
          let { rule_instance = UnnamedRule1296 _v3_0 _v1_0 _v2_0 _v0_0 };
          return rule_instance
        }
        , do {
          0 <- [_v3_0];
          let { rule_instance = UnnamedRule1361 _v3_0 _v1_0 _v2_0 _v0_0 };
          return rule_instance
        } ]
      }));
      Token _t0 _t1 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        concat [ do {
          step0 <- maybeToList (HashMap.lookup _v0_0 (_factsParserAt db));
          _v2_0 <- HashSet.toList step0;
          concat [ do {
            step1 <- maybeToList (HashMap.lookup _v1_0 (_factsDerivative db));
            step2 <- maybeToList (HashMap.lookup _v2_0 step1);
            _v3_0 <- HashSet.toList step2;
            let { rule_instance = UnnamedRule455 _v1_0 _v0_0 _v2_0 _v3_0 };
            return rule_instance
          }
          , do { let { rule_instance = UnnamedRule227 _v1_0 _v0_0 _v2_0 }; return rule_instance } ]
        }
        , do { let { rule_instance = UnnamedRule514 _v0_0 }; return rule_instance }
        , do { let { rule_instance = UnnamedRule528 _v0_0 }; return rule_instance } ]
      }));
      _ -> q
    }

stepAll :: Database -> [Fact] -> Queue -> Queue
stepAll db xs q = foldl' (\q' f -> step db f q') q xs

----- SOLVER -----

loop :: Queue -> Database -> Database
loop q db =
    case Q.maxView q of {
      Just (p, q') -> let { fs = evaluate p } in case foldl' _fixenProcessConclusion ( q'
      , db ) fs of { (next_q, next_state) -> loop next_q next_state };
      Nothing -> db
    }
_fixenProcessConclusion :: (Queue, Database) -> Fact -> (Queue, Database)
_fixenProcessConclusion (q', db) f =
    if (|=) db f then (q', db) else let {
      c = mergeContour f db;
      new_facts = filter (\candidate -> not ((|=) db candidate)) (maximalContour c);
      new_db = foldl' insertToDb db new_facts
    } in let { next_q = stepAll new_db new_facts q' } in seq next_q (next_q, new_db)
solve :: [Fact] -> Database
solve = reSolve emptyDb

reSolve :: Database -> [Fact] -> Database
reSolve db f = let { q = Q.fromList (concat [map (\fact -> Init fact) f]) } in loop q db

----- QUERIES -----

parsed :: Database -> [Fact]
parsed db =
    do {
      (_v0_0, step0) <- HashMap.toList (_factsParsed db);
      _v1_0 <- HashSet.toList step0;
      return (Parsed _v0_0 _v1_0)
    }

families :: Database -> [Fact]
families db =
    do {
      (_v0_0, step0) <- HashMap.toList (_factsFamily db);
      _v1_0 <- HashSet.toList step0;
      return (Family _v0_0 _v1_0)
    }

accepted :: Database -> [Fact]
accepted db = do { _v0_0 <- HashSet.toList (_factsAccepted db); return (Accepted _v0_0) }

