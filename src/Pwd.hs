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
a = 'a'

data Node = BaseNode String
    | EpsNode
    | CharNode Char
    deriving (Eq, Show, Generic)
instance Hashable Node

data Tree = TokenTree Node Node
    | EpsTree Node
    | EmptyTree
    deriving (Eq, Show, Generic)
instance Hashable Tree
----- USER CODE END -----

----- FACTS -----
data Fact = Accepted Int Tree
            | Ch Node Char
            | Derivative Char Node Node
            | End Int
            | Nullable Node Tree
            | ParserAt Int Node Tree
            | Token Int Char deriving (Show, Eq)

factLeq :: Fact -> Fact -> Bool
factLeq (Accepted v0 v1) (Accepted v'0 v'1) = ((==) v0 v'0 && (==) v1 v'1)
factLeq (Ch v0 v1) (Ch v'0 v'1) = ((==) v0 v'0 && (==) v1 v'1)
factLeq (Derivative v0 v1 v2) (Derivative v'0 v'1 v'2) =
    ((==) v0 v'0 && ((==) v1 v'1 && (==) v2 v'2))
factLeq (End v0) (End v'0) = (==) v0 v'0
factLeq (Nullable v0 v1) (Nullable v'0 v'1) = ((==) v0 v'0 && (==) v1 v'1)
factLeq (ParserAt v0 v1 v2) (ParserAt v'0 v'1 v'2) = ((==) v0 v'0 && ((==) v1 v'1 && (==) v2 v'2))
factLeq (Token v0 v1) (Token v'0 v'1) = ((==) v0 v'0 && (==) v1 v'1)
factLeq _ _ = False

maximalContour :: [Fact] -> [Fact]
maximalContour [] = []
maximalContour [x] = [x]
maximalContour (x : xs) =
  if any (factLeq x) xs
  then maximalContour xs
  else x : maximalContour (filter (\x' -> not (factLeq x' x)) xs)

data Database = Database {_factsAccepted :: HashMap Int (HashSet Tree)
                , _factsCh :: HashMap Node (HashSet Char)
                , _factsDerivative :: HashMap Char (HashMap Node (HashSet Node))
                , _factsEnd :: HashSet Int
                , _factsNullable :: HashMap Node (HashSet Tree)
                , _factsParserAt :: HashMap Int (HashMap Node (HashSet Tree))
                , _factsToken :: HashMap Int (HashSet Char)} deriving (Eq)

emptyDb :: Database
emptyDb =
    Database {_factsAccepted = HashMap.empty
    , _factsCh = HashMap.empty
    , _factsDerivative = HashMap.empty
    , _factsEnd = HashSet.empty
    , _factsNullable = HashMap.empty
    , _factsParserAt = HashMap.empty
    , _factsToken = HashMap.empty}

infix 0 |=
(|=) :: Database -> Fact -> Bool
(|=) db (Accepted _v0 _v1) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsAccepted db);
      return (HashSet.member _v1 step0)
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
(|=) db (End _v0) = HashSet.member _v0 (_factsEnd db)
(|=) db (Nullable _v0 _v1) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsNullable db);
      return (HashSet.member _v1 step0)
    })
(|=) db (ParserAt _v0 _v1 _v2) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsParserAt db);
      return (fromMaybe False (do {
        step1 <- HashMap.lookup _v1 step0;
        return (HashSet.member _v2 step1)
      }))
    })
(|=) db (Token _v0 _v1) =
    fromMaybe False (do {
      step0 <- HashMap.lookup _v0 (_factsToken db);
      return (HashSet.member _v1 step0)
    })

insertToDb :: Database -> Fact -> Database
insertToDb db (Accepted _v0 _v1) =
    db {_factsAccepted = let {
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
    } in HashMap.unionWith HashSet.union new_fact (_factsAccepted db)}
insertToDb db (Ch _v0 _v1) =
    db {_factsCh = let {
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
    } in HashMap.unionWith HashSet.union new_fact (_factsCh db)}
insertToDb db (Derivative _v0 _v1 _v2) =
    db {_factsDerivative = let {
      new_fact = HashMap.singleton _v0 (HashMap.singleton _v1 (HashSet.singleton _v2))
    } in HashMap.unionWith (HashMap.unionWith HashSet.union) new_fact (_factsDerivative db)}
insertToDb db (End _v0) =
    db {_factsEnd = let {
      new_fact = HashSet.singleton _v0
    } in HashSet.union new_fact (_factsEnd db)}
insertToDb db (Nullable _v0 _v1) =
    db {_factsNullable = let {
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
    } in HashMap.unionWith HashSet.union new_fact (_factsNullable db)}
insertToDb db (ParserAt _v0 _v1 _v2) =
    db {_factsParserAt = let {
      new_fact = HashMap.singleton _v0 (HashMap.singleton _v1 (HashSet.singleton _v2))
    } in HashMap.unionWith (HashMap.unionWith HashSet.union) new_fact (_factsParserAt db)}
insertToDb db (Token _v0 _v1) =
    db {_factsToken = let {
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
    } in HashMap.unionWith HashSet.union new_fact (_factsToken db)}

mergeContour :: Fact -> Database -> [Fact]
mergeContour f@(Accepted _ _) _ = [f]
mergeContour f@(Ch _ _) _ = [f]
mergeContour f@(Derivative _ _ _) _ = [f]
mergeContour f@(End _) _ = [f]
mergeContour f@(Nullable _ _) _ = [f]
mergeContour f@(ParserAt _ _ _) _ = [f]
mergeContour f@(Token _ _) _ = [f]

data RuleInstance = Init Fact
                    | RuleCharDerivative Char Node
                    | RuleParserStepChar Tree Char Int Node Node
                    | RuleAccept Node Int Tree
                    | RuleAcceptEmpty Tree Int Node Tree deriving (Show)

evaluate :: RuleInstance -> [Fact]
evaluate (Init f) = [f]
evaluate (RuleCharDerivative c n) = [Derivative c n EpsNode]
evaluate (RuleParserStepChar _ c i n n') = [ParserAt ((+) i 1) n' (TokenTree n (CharNode c))]
evaluate (RuleAccept _ i t) = [Accepted i t]
evaluate (RuleAcceptEmpty _ i n t) = [Accepted i t]

instance Eq RuleInstance where
  f == f' = not (f < f' || f' < f)

instance Ord RuleInstance where { (<=) _ (Init _) = True; (<=) _ _ = False }

type Queue = Q.MaxQueue RuleInstance



----- STEP FUNCTION -----

step :: Database -> Fact -> Queue -> Queue
step db fact q =
    case fact of {
      Ch _t0 _t1 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        let { rule_instance = RuleCharDerivative _v1_0 _v0_0 };
        return rule_instance
      }));
      Derivative _t0 _t1 _t2 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        let { _v2_0 = _t2 };
        (_v3_0, step0) <- HashMap.toList (_factsToken db);
        guard (HashSet.member _v0_0 step0);
        step1 <- maybeToList (HashMap.lookup _v3_0 (_factsParserAt db));
        step2 <- maybeToList (HashMap.lookup _v1_0 step1);
        _v4_0 <- HashSet.toList step2;
        EmptyTree <- [_v4_0];
        let { rule_instance = RuleParserStepChar _v4_0 _v0_0 _v3_0 _v1_0 _v2_0 };
        return rule_instance
      }));
      End _t0 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        step0 <- maybeToList (HashMap.lookup _v0_0 (_factsParserAt db));
        (_v1_0, step1) <- HashMap.toList step0;
        _v2_0 <- HashSet.toList step1;
        concat [ do {
          step2 <- maybeToList (HashMap.lookup _v1_0 (_factsNullable db));
          _v3_0 <- HashSet.toList step2;
          EmptyTree <- [_v2_0];
          let { rule_instance = RuleAcceptEmpty _v2_0 _v0_0 _v1_0 _v3_0 };
          return rule_instance
        }
        , do {
          EpsNode <- [_v1_0];
          let { rule_instance = RuleAccept _v1_0 _v0_0 _v2_0 };
          return rule_instance
        } ]
      }));
      Nullable _t0 _t1 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        _v2_0 <- HashSet.toList (_factsEnd db);
        step0 <- maybeToList (HashMap.lookup _v2_0 (_factsParserAt db));
        step1 <- maybeToList (HashMap.lookup _v0_0 step0);
        _v3_0 <- HashSet.toList step1;
        EmptyTree <- [_v3_0];
        let { rule_instance = RuleAcceptEmpty _v3_0 _v2_0 _v0_0 _v1_0 };
        return rule_instance
      }));
      ParserAt _t0 _t1 _t2 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        let { _v2_0 = _t2 };
        concat [ do {
          guard (HashSet.member _v0_0 (_factsEnd db));
          concat [ do {
            step0 <- maybeToList (HashMap.lookup _v1_0 (_factsNullable db));
            _v3_0 <- HashSet.toList step0;
            EmptyTree <- [_v2_0];
            let { rule_instance = RuleAcceptEmpty _v2_0 _v0_0 _v1_0 _v3_0 };
            return rule_instance
          }
          , do {
            EpsNode <- [_v1_0];
            let { rule_instance = RuleAccept _v1_0 _v0_0 _v2_0 };
            return rule_instance
          } ]
        }
        , do {
          step0 <- maybeToList (HashMap.lookup _v0_0 (_factsToken db));
          _v3_0 <- HashSet.toList step0;
          step1 <- maybeToList (HashMap.lookup _v3_0 (_factsDerivative db));
          step2 <- maybeToList (HashMap.lookup _v1_0 step1);
          _v4_0 <- HashSet.toList step2;
          EmptyTree <- [_v2_0];
          let { rule_instance = RuleParserStepChar _v2_0 _v3_0 _v0_0 _v1_0 _v4_0 };
          return rule_instance
        } ]
      }));
      Token _t0 _t1 -> Q.union q (Q.fromList (do {
        let { _v0_0 = _t0 };
        let { _v1_0 = _t1 };
        step0 <- maybeToList (HashMap.lookup _v0_0 (_factsParserAt db));
        (_v2_0, step1) <- HashMap.toList step0;
        _v3_0 <- HashSet.toList step1;
        step2 <- maybeToList (HashMap.lookup _v1_0 (_factsDerivative db));
        step3 <- maybeToList (HashMap.lookup _v2_0 step2);
        _v4_0 <- HashSet.toList step3;
        EmptyTree <- [_v3_0];
        let { rule_instance = RuleParserStepChar _v3_0 _v1_0 _v0_0 _v2_0 _v4_0 };
        return rule_instance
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

as :: Database -> [Fact]
as db =
    do {
      (_v0_0, step0) <- HashMap.toList (_factsAccepted db);
      _v1_0 <- HashSet.toList step0;
      return (Accepted _v0_0 _v1_0)
    }

