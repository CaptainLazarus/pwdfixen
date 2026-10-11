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
    | Derived Node Char
    | LeftBranch Node
    | EpsNode
    deriving (Show, Eq, Generic)
instance Hashable Node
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
            | Nullable Node
            | ParserAt Int Node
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
factLeq (Nullable v0) (Nullable v'0) = (==) v0 v'0
factLeq (ParserAt v0 v1) (ParserAt v'0 v'1) = ((==) v0 v'0 && (==) v1 v'1)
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
                , _factsDeriveAt :: HashMap Char (HashMap Node (HashSet Int))
                , _factsEmpty :: HashSet Node
                , _factsEnd :: HashSet Int
                , _factsEps :: HashSet Node
                , _factsNullable :: HashSet Node
                , _factsParserAt :: HashMap Int (HashSet Node)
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
    , _factsNullable = HashSet.empty
    , _factsParserAt = HashMap.empty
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
      step0 <- HashMap.lookup _v1 (_factsDeriveAt db);
      return (fromMaybe False (do {
        step1 <- HashMap.lookup _v2 step0;
        return (HashSet.member _v0 step1)
      }))
    })
(|=) db (Empty _v0) = HashSet.member _v0 (_factsEmpty db)
(|=) db (End _v0) = HashSet.member _v0 (_factsEnd db)
(|=) db (Eps _v0) = HashSet.member _v0 (_factsEps db)
(|=) db (Nullable _v0) = HashSet.member _v0 (_factsNullable db)
(|=) db (ParserAt _v0 _v1) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsParserAt db);
      return (HashSet.member _v1 step0)
    })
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
      new_fact = HashMap.singleton _v1 (HashMap.singleton _v2 (HashSet.singleton _v0))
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
insertToDb db (Nullable _v0) =
    db {_factsNullable = let {
      new_fact = HashSet.singleton _v0
    } in HashSet.union new_fact (_factsNullable db)}
insertToDb db (ParserAt _v0 _v1) =
    db {_factsParserAt = let {
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
    } in HashMap.unionWith HashSet.union new_fact (_factsParserAt db)}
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
mergeContour f@(Nullable _) _ = [f]
mergeContour f@(ParserAt _ _) _ = [f]
mergeContour f@(Token _ _) _ = [f]

data RuleInstance = Init Fact
                    | RuleAccept Int Node
                    | UnnamedRule163 Node
                    | UnnamedRule176 Node Node Node
                    | UnnamedRule189 Node Node Node
                    | UnnamedRule205 Node Node Node
                    | RuleRequestParserDerivative Char Int Node
                    | RuleParserStepChar Char Int Node Node
                    | RuleDeriveCharMatch Char Int Node Node
                    | RuleRequestAltLeft Char Int Node Node
                    | RuleRequestAltRight Char Int Node Node
                    | RuleDeriveAltLeft Char Int Node Node Node
                    | RuleDeriveAltRight Char Int Node Node Node
                    | RuleRequestCatLeft Char Int Node Node Node
                    | RuleRequestCatNullableRight Char Int Node Node Node
                    | RuleDeriveCatLeftResult Char Int Node Node Node Node
                    | RuleDeriveCatLeftShape Char Int Node Node Node Node
                    | RuleDeriveCatNullableRight Char Int Node Node Node Node deriving (Show)

evaluate :: RuleInstance -> [Fact]
evaluate (Init f) = [f]
evaluate (RuleAccept i p) = [Accepted i]
evaluate (UnnamedRule163 n) = [Nullable n]
evaluate (UnnamedRule176 l p r) = [Nullable p]
evaluate (UnnamedRule189 l p r) = [Nullable p]
evaluate (UnnamedRule205 l p r) = [Nullable p]
evaluate (RuleRequestParserDerivative c i p) = [DeriveAt i c p]
evaluate (RuleParserStepChar c i p p') = [ParserAt ((+) i 1) p']
evaluate (RuleDeriveCharMatch c i p p') = [Derivative c p p']
evaluate (RuleRequestAltLeft c i l p) = [DeriveAt i c l]
evaluate (RuleRequestAltRight c i p r) = [DeriveAt i c r]
evaluate (RuleDeriveAltLeft c i l l' p) = [Derivative c p l']
evaluate (RuleDeriveAltRight c i p r r') = [Derivative c p r']
evaluate (RuleRequestCatLeft c i l p r) = [DeriveAt i c l]
evaluate (RuleRequestCatNullableRight c i l p r) = [DeriveAt i c r]
evaluate (RuleDeriveCatLeftResult c i l l' p r) = [Derivative c p (LeftBranch (Derived p c))]
evaluate (RuleDeriveCatLeftShape c i l l' p r) = [Cat (LeftBranch (Derived p c)) l' r]
evaluate (RuleDeriveCatNullableRight c i l p r r') = [Derivative c p r']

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
          (_v4_0, step0) <- HashMap.toList (_factsDeriveAt db);
          step1 <- maybeToList (HashMap.lookup _v0_0 step0);
          _v3_0 <- HashSet.toList step1;
          concat [ do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsDerivative db));
            step3 <- maybeToList (HashMap.lookup _v2_0 step2);
            _v5_0 <- HashSet.toList step3;
            let { rule_instance = RuleDeriveAltRight _v4_0 _v3_0 _v0_0 _v2_0 _v5_0 };
            return rule_instance
          }
          , do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsDerivative db));
            step3 <- maybeToList (HashMap.lookup _v1_0 step2);
            _v5_0 <- HashSet.toList step3;
            let { rule_instance = RuleDeriveAltLeft _v4_0 _v3_0 _v1_0 _v5_0 _v0_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = RuleRequestAltLeft _v4_0 _v3_0 _v1_0 _v0_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = RuleRequestAltRight _v4_0 _v3_0 _v0_0 _v2_0 };
            return rule_instance
          } ]
        }
        , do {
          guard (HashSet.member _v2_0 (_factsNullable db));
          let { rule_instance = UnnamedRule189 _v1_0 _v0_0 _v2_0 };
          return rule_instance
        }
        , do {
          guard (HashSet.member _v1_0 (_factsNullable db));
          let { rule_instance = UnnamedRule176 _v1_0 _v0_0 _v2_0 };
          return rule_instance
        } ]
      }));
      Cat _t0 _t1 _t2 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        let { _v2_0 = _t2 };
        concat [ do {
          (_v4_0, step0) <- HashMap.toList (_factsDeriveAt db);
          step1 <- maybeToList (HashMap.lookup _v0_0 step0);
          _v3_0 <- HashSet.toList step1;
          concat [ do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsDerivative db));
            step3 <- maybeToList (HashMap.lookup _v1_0 step2);
            _v5_0 <- HashSet.toList step3;
            concat [ do {
              let { rule_instance = RuleDeriveCatLeftResult _v4_0 _v3_0 _v1_0 _v5_0 _v0_0 _v2_0 };
              return rule_instance
            }
            , do {
              let { rule_instance = RuleDeriveCatLeftShape _v4_0 _v3_0 _v1_0 _v5_0 _v0_0 _v2_0 };
              return rule_instance
            } ]
          }
          , do {
            guard (HashSet.member _v1_0 (_factsNullable db));
            concat [ do {
              step2 <- maybeToList (HashMap.lookup _v4_0 (_factsDerivative db));
              step3 <- maybeToList (HashMap.lookup _v2_0 step2);
              _v5_0 <- HashSet.toList step3;
              let {
                rule_instance = RuleDeriveCatNullableRight _v4_0 _v3_0 _v1_0 _v0_0 _v2_0 _v5_0
              };
              return rule_instance
            }
            , do {
              let { rule_instance = RuleRequestCatNullableRight _v4_0 _v3_0 _v1_0 _v0_0 _v2_0 };
              return rule_instance
            } ]
          }
          , do {
            let { rule_instance = RuleRequestCatLeft _v4_0 _v3_0 _v1_0 _v0_0 _v2_0 };
            return rule_instance
          } ]
        }
        , do {
          guard (HashSet.member _v1_0 (_factsNullable db));
          guard (HashSet.member _v2_0 (_factsNullable db));
          let { rule_instance = UnnamedRule205 _v1_0 _v0_0 _v2_0 };
          return rule_instance
        } ]
      }));
      Ch _t0 _t1 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        step0 <- maybeToList (HashMap.lookup _v1_0 (_factsDeriveAt db));
        step1 <- maybeToList (HashMap.lookup _v0_0 step0);
        _v2_0 <- HashSet.toList step1;
        _v3_0 <- HashSet.toList (_factsEps db);
        let { rule_instance = RuleDeriveCharMatch _v1_0 _v2_0 _v0_0 _v3_0 };
        return rule_instance
      }));
      Derivative _t0 _t1 _t2 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        let { _v2_0 = _t2 };
        concat [ do {
          step0 <- maybeToList (HashMap.lookup _v0_0 (_factsDeriveAt db));
          (_v4_0, step1) <- HashMap.toList step0;
          _v3_0 <- HashSet.toList step1;
          concat [ do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsAlt db));
            (_v5_0, step3) <- HashMap.toList step2;
            guard (HashSet.member _v1_0 step3);
            let { rule_instance = RuleDeriveAltRight _v0_0 _v3_0 _v4_0 _v1_0 _v2_0 };
            return rule_instance
          }
          , do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsAlt db));
            step3 <- maybeToList (HashMap.lookup _v1_0 step2);
            _v5_0 <- HashSet.toList step3;
            let { rule_instance = RuleDeriveAltLeft _v0_0 _v3_0 _v1_0 _v2_0 _v4_0 };
            return rule_instance
          }
          , do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsCat db));
            (_v5_0, step3) <- HashMap.toList step2;
            guard (HashSet.member _v1_0 step3);
            guard (HashSet.member _v5_0 (_factsNullable db));
            let { rule_instance = RuleDeriveCatNullableRight _v0_0 _v3_0 _v5_0 _v4_0 _v1_0 _v2_0 };
            return rule_instance
          }
          , do {
            step2 <- maybeToList (HashMap.lookup _v4_0 (_factsCat db));
            step3 <- maybeToList (HashMap.lookup _v1_0 step2);
            _v5_0 <- HashSet.toList step3;
            concat [ do {
              let { rule_instance = RuleDeriveCatLeftResult _v0_0 _v3_0 _v1_0 _v2_0 _v4_0 _v5_0 };
              return rule_instance
            }
            , do {
              let { rule_instance = RuleDeriveCatLeftShape _v0_0 _v3_0 _v1_0 _v2_0 _v4_0 _v5_0 };
              return rule_instance
            } ]
          } ]
        }
        , do {
          (_v3_0, step0) <- HashMap.toList (_factsParserAt db);
          guard (HashSet.member _v1_0 step0);
          step1 <- maybeToList (HashMap.lookup _v3_0 (_factsToken db));
          guard (HashSet.member _v0_0 step1);
          let { rule_instance = RuleParserStepChar _v0_0 _v3_0 _v1_0 _v2_0 };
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
            let { rule_instance = RuleDeriveAltRight _v1_0 _v0_0 _v2_0 _v4_0 _v5_0 };
            return rule_instance
          }
          , do {
            step2 <- maybeToList (HashMap.lookup _v1_0 (_factsDerivative db));
            step3 <- maybeToList (HashMap.lookup _v3_0 step2);
            _v5_0 <- HashSet.toList step3;
            let { rule_instance = RuleDeriveAltLeft _v1_0 _v0_0 _v3_0 _v5_0 _v2_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = RuleRequestAltLeft _v1_0 _v0_0 _v3_0 _v2_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = RuleRequestAltRight _v1_0 _v0_0 _v2_0 _v4_0 };
            return rule_instance
          } ]
        }
        , do {
          step0 <- maybeToList (HashMap.lookup _v2_0 (_factsCat db));
          (_v3_0, step1) <- HashMap.toList step0;
          _v4_0 <- HashSet.toList step1;
          concat [ do {
            step2 <- maybeToList (HashMap.lookup _v1_0 (_factsDerivative db));
            step3 <- maybeToList (HashMap.lookup _v3_0 step2);
            _v5_0 <- HashSet.toList step3;
            concat [ do {
              let { rule_instance = RuleDeriveCatLeftResult _v1_0 _v0_0 _v3_0 _v5_0 _v2_0 _v4_0 };
              return rule_instance
            }
            , do {
              let { rule_instance = RuleDeriveCatLeftShape _v1_0 _v0_0 _v3_0 _v5_0 _v2_0 _v4_0 };
              return rule_instance
            } ]
          }
          , do {
            guard (HashSet.member _v3_0 (_factsNullable db));
            concat [ do {
              step2 <- maybeToList (HashMap.lookup _v1_0 (_factsDerivative db));
              step3 <- maybeToList (HashMap.lookup _v4_0 step2);
              _v5_0 <- HashSet.toList step3;
              let {
                rule_instance = RuleDeriveCatNullableRight _v1_0 _v0_0 _v3_0 _v2_0 _v4_0 _v5_0
              };
              return rule_instance
            }
            , do {
              let { rule_instance = RuleRequestCatNullableRight _v1_0 _v0_0 _v3_0 _v2_0 _v4_0 };
              return rule_instance
            } ]
          }
          , do {
            let { rule_instance = RuleRequestCatLeft _v1_0 _v0_0 _v3_0 _v2_0 _v4_0 };
            return rule_instance
          } ]
        }
        , do {
          step0 <- maybeToList (HashMap.lookup _v2_0 (_factsCh db));
          guard (HashSet.member _v1_0 step0);
          _v3_0 <- HashSet.toList (_factsEps db);
          let { rule_instance = RuleDeriveCharMatch _v1_0 _v0_0 _v2_0 _v3_0 };
          return rule_instance
        } ]
      }));
      End _t0 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        step0 <- maybeToList (HashMap.lookup _v0_0 (_factsParserAt db));
        _v1_0 <- HashSet.toList step0;
        guard (HashSet.member _v1_0 (_factsNullable db));
        let { rule_instance = RuleAccept _v0_0 _v1_0 };
        return rule_instance
      }));
      Eps _t0 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        concat [ do {
          (_v2_0, step0) <- HashMap.toList (_factsDeriveAt db);
          (_v3_0, step1) <- HashMap.toList step0;
          _v1_0 <- HashSet.toList step1;
          step2 <- maybeToList (HashMap.lookup _v3_0 (_factsCh db));
          guard (HashSet.member _v2_0 step2);
          let { rule_instance = RuleDeriveCharMatch _v2_0 _v1_0 _v3_0 _v0_0 };
          return rule_instance
        }
        , do { let { rule_instance = UnnamedRule163 _v0_0 }; return rule_instance } ]
      }));
      Nullable _t0 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        concat [ do {
          (_v1_0, step0) <- HashMap.toList (_factsAlt db);
          (_v2_0, step1) <- HashMap.toList step0;
          guard (HashSet.member _v0_0 step1);
          let { rule_instance = UnnamedRule189 _v2_0 _v1_0 _v0_0 };
          return rule_instance
        }
        , do {
          (_v1_0, step0) <- HashMap.toList (_factsAlt db);
          step1 <- maybeToList (HashMap.lookup _v0_0 step0);
          _v2_0 <- HashSet.toList step1;
          let { rule_instance = UnnamedRule176 _v0_0 _v1_0 _v2_0 };
          return rule_instance
        }
        , do {
          (_v1_0, step0) <- HashMap.toList (_factsCat db);
          (_v2_0, step1) <- HashMap.toList step0;
          guard (HashSet.member _v0_0 step1);
          guard (HashSet.member _v2_0 (_factsNullable db));
          let { rule_instance = UnnamedRule205 _v2_0 _v1_0 _v0_0 };
          return rule_instance
        }
        , do {
          (_v1_0, step0) <- HashMap.toList (_factsCat db);
          step1 <- maybeToList (HashMap.lookup _v0_0 step0);
          _v2_0 <- HashSet.toList step1;
          guard (HashSet.member _v2_0 (_factsNullable db));
          let { rule_instance = UnnamedRule205 _v0_0 _v1_0 _v2_0 };
          return rule_instance
        }
        , do {
          (_v2_0, step0) <- HashMap.toList (_factsDeriveAt db);
          (_v3_0, step1) <- HashMap.toList step0;
          _v1_0 <- HashSet.toList step1;
          step2 <- maybeToList (HashMap.lookup _v3_0 (_factsCat db));
          step3 <- maybeToList (HashMap.lookup _v0_0 step2);
          _v4_0 <- HashSet.toList step3;
          concat [ do {
            step4 <- maybeToList (HashMap.lookup _v2_0 (_factsDerivative db));
            step5 <- maybeToList (HashMap.lookup _v4_0 step4);
            _v5_0 <- HashSet.toList step5;
            let { rule_instance = RuleDeriveCatNullableRight _v2_0 _v1_0 _v0_0 _v3_0 _v4_0 _v5_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = RuleRequestCatNullableRight _v2_0 _v1_0 _v0_0 _v3_0 _v4_0 };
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
          guard (HashSet.member _v1_0 (_factsNullable db));
          let { rule_instance = RuleAccept _v0_0 _v1_0 };
          return rule_instance
        }
        , do {
          step0 <- maybeToList (HashMap.lookup _v0_0 (_factsToken db));
          _v2_0 <- HashSet.toList step0;
          concat [ do {
            step1 <- maybeToList (HashMap.lookup _v2_0 (_factsDerivative db));
            step2 <- maybeToList (HashMap.lookup _v1_0 step1);
            _v3_0 <- HashSet.toList step2;
            let { rule_instance = RuleParserStepChar _v2_0 _v0_0 _v1_0 _v3_0 };
            return rule_instance
          }
          , do {
            let { rule_instance = RuleRequestParserDerivative _v2_0 _v0_0 _v1_0 };
            return rule_instance
          } ]
        } ]
      }));
      Token _t0 _t1 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        step0 <- maybeToList (HashMap.lookup _v0_0 (_factsParserAt db));
        _v2_0 <- HashSet.toList step0;
        concat [ do {
          step1 <- maybeToList (HashMap.lookup _v1_0 (_factsDerivative db));
          step2 <- maybeToList (HashMap.lookup _v2_0 step1);
          _v3_0 <- HashSet.toList step2;
          let { rule_instance = RuleParserStepChar _v1_0 _v0_0 _v2_0 _v3_0 };
          return rule_instance
        }
        , do {
          let { rule_instance = RuleRequestParserDerivative _v1_0 _v0_0 _v2_0 };
          return rule_instance
        } ]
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

accepted :: Database -> [Fact]
accepted db = do { _v0_0 <- HashSet.toList (_factsAccepted db); return (Accepted _v0_0) }

