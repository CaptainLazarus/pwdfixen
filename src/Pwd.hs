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
b = 'b'

data Node = BaseNode String
    | DerivativeNode Char Node
    | AltNode Node Node
    | CatNode Node Node
    | EmptyNode
    deriving (Eq, Show, Generic)
instance Hashable Node

data Tree = EpsTree Node
    | TokenTree Node Char
    | AltTreeL Node Tree
    | AltTreeR Node Tree
    | CatTree Node Tree Tree
    deriving (Eq, Show, Generic)
instance Hashable Tree
----- USER CODE END -----

----- FACTS -----
data Fact = Alt Node Node Node
          | Cat Node Node Node
          | Ch Node Char
          | Eps Node
          | NullParse Node Tree
          | Nullable Node
          | ParserAt Int Node
          | Token Int Char
  deriving (Show, Eq)

factLeq :: Fact -> Fact -> Bool
factLeq (Alt v0 v1 v2) (Alt v'0 v'1 v'2) = (v0 == v'0) && (v1 == v'1) && (v2 == v'2)
factLeq (Cat v0 v1 v2) (Cat v'0 v'1 v'2) = (v0 == v'0) && (v1 == v'1) && (v2 == v'2)
factLeq (Ch v0 v1) (Ch v'0 v'1) = (v0 == v'0) && (v1 == v'1)
factLeq (Eps v0) (Eps v'0) = (v0 == v'0)
factLeq (NullParse v0 v1) (NullParse v'0 v'1) = (v0 == v'0) && (v1 == v'1)
factLeq (Nullable v0) (Nullable v'0) = (v0 == v'0)
factLeq (ParserAt v0 v1) (ParserAt v'0 v'1) = (v0 == v'0) && (v1 == v'1)
factLeq (Token v0 v1) (Token v'0 v'1) = (v0 == v'0) && (v1 == v'1)
factLeq _ _ = False

maximalContour :: [Fact] -> [Fact]
maximalContour [] = []
maximalContour [x] = [x]
maximalContour (x : xs) =
  if any (factLeq x) xs 
  then maximalContour xs
  else x : maximalContour (filter (\x' -> not (factLeq x' x)) xs)

----- FACT DATABASE -----
data Database = Database
  { _factsAlt :: HashMap Node (HashMap Node (HashSet Node))
  , _factsCat :: HashMap Node (HashMap Node (HashSet Node))
  , _factsCh :: HashMap Node (HashSet Char)
  , _factsEps :: HashSet Node
  , _factsNullParse :: HashMap Node (HashSet Tree)
  , _factsNullable :: HashSet Node
  , _factsParserAt :: HashMap Int (HashSet Node)
  , _factsToken :: HashMap Int (HashSet Char)
  } deriving Eq

emptyDb :: Database
emptyDb = Database
  { _factsAlt = HashMap.empty
  , _factsCat = HashMap.empty
  , _factsCh = HashMap.empty
  , _factsEps = HashSet.empty
  , _factsNullParse = HashMap.empty
  , _factsNullable = HashSet.empty
  , _factsParserAt = HashMap.empty
  , _factsToken = HashMap.empty
  }

infix 0 |=

(|=) :: Database -> Fact -> Bool
db |= (Alt _v0 _v1 _v2) =
  let db' = _factsAlt db
   in fromMaybe False $ do
        step1 <- db' HashMap.!? _v1
        step2 <- step1 HashMap.!? _v2
        return $ _v0 `HashSet.member` step2
db |= (Cat _v0 _v1 _v2) =
  let db' = _factsCat db
   in fromMaybe False $ do
        step1 <- db' HashMap.!? _v1
        step2 <- step1 HashMap.!? _v2
        return $ _v0 `HashSet.member` step2
db |= (Ch _v0 _v1) =
  let db' = _factsCh db
   in fromMaybe False $ do
        step1 <- db' HashMap.!? _v0
        return $ _v1 `HashSet.member` step1
db |= (Eps _v0) =
  let db' = _factsEps db
   in _v0 `HashSet.member` db'
db |= (NullParse _v0 _v1) =
  let db' = _factsNullParse db
   in fromMaybe False $ do
        step1 <- db' HashMap.!? _v0
        return $ _v1 `HashSet.member` step1
db |= (Nullable _v0) =
  let db' = _factsNullable db
   in _v0 `HashSet.member` db'
db |= (ParserAt _v0 _v1) =
  let db' = _factsParserAt db
   in fromMaybe False $ do
        step1 <- db' HashMap.!? _v0
        return $ _v1 `HashSet.member` step1
db |= (Token _v0 _v1) =
  let db' = _factsToken db
   in fromMaybe False $ do
        step1 <- db' HashMap.!? _v0
        return $ _v1 `HashSet.member` step1

insertToDb :: Database -> Fact -> Database
insertToDb db (Alt _v0 _v1 _v2) =
  let mp = _factsAlt db
      new_fact = HashMap.singleton _v1 (HashMap.singleton _v2 (HashSet.singleton _v0))
      mp' = HashMap.unionWith
              (HashMap.unionWith
                (HashSet.union))
              new_fact
              mp
   in db { _factsAlt = mp' }
insertToDb db (Cat _v0 _v1 _v2) =
  let mp = _factsCat db
      new_fact = HashMap.singleton _v1 (HashMap.singleton _v2 (HashSet.singleton _v0))
      mp' = HashMap.unionWith
              (HashMap.unionWith
                (HashSet.union))
              new_fact
              mp
   in db { _factsCat = mp' }
insertToDb db (Ch _v0 _v1) =
  let mp = _factsCh db
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
      mp' = HashMap.unionWith
              (HashSet.union)
              new_fact
              mp
   in db { _factsCh = mp' }
insertToDb db (Eps _v0) =
  let mp = _factsEps db
      new_fact = HashSet.singleton _v0
      mp' = HashSet.union
              new_fact
              mp
   in db { _factsEps = mp' }
insertToDb db (NullParse _v0 _v1) =
  let mp = _factsNullParse db
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
      mp' = HashMap.unionWith
              (HashSet.union)
              new_fact
              mp
   in db { _factsNullParse = mp' }
insertToDb db (Nullable _v0) =
  let mp = _factsNullable db
      new_fact = HashSet.singleton _v0
      mp' = HashSet.union
              new_fact
              mp
   in db { _factsNullable = mp' }
insertToDb db (ParserAt _v0 _v1) =
  let mp = _factsParserAt db
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
      mp' = HashMap.unionWith
              (HashSet.union)
              new_fact
              mp
   in db { _factsParserAt = mp' }
insertToDb db (Token _v0 _v1) =
  let mp = _factsToken db
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
      mp' = HashMap.unionWith
              (HashSet.union)
              new_fact
              mp
   in db { _factsToken = mp' }

mergeContour :: Fact -> Database -> [Fact]
mergeContour f@(Alt _ _ _) _ = [f]
mergeContour f@(Cat _ _ _) _ = [f]
mergeContour f@(Ch _ _) _ = [f]
mergeContour f@(Eps _) _ = [f]
mergeContour f@(NullParse _ _) _ = [f]
mergeContour f@(Nullable _) _ = [f]
mergeContour f@(ParserAt _ _) _ = [f]
mergeContour f@(Token _ _) _ = [f]

----- RULE INSTANCES -----
data RuleInstance
       = Init Fact
       | RuleNEps Node
       | RuleNAltL Node Node
       | RuleNAltR Node Node
       | RuleNCat Node Node Node
       | RuleNullTree Node
       | RuleNullAltParseL Node Node Tree
       | RuleNullAltParseR Node Node Tree
       | RuleNullCatParser Node Tree Node Node Tree
  deriving Show

evaluate :: RuleInstance -> Fact
evaluate (Init f) = f
evaluate (RuleNEps n) = Nullable n
evaluate (RuleNAltL left n) = Nullable n
evaluate (RuleNAltR n right) = Nullable n
evaluate (RuleNCat left n right) = Nullable n
evaluate (RuleNullTree e) = NullParse e (EpsTree e)
evaluate (RuleNullAltParseL l n tree) = NullParse n (AltTreeL n tree)
evaluate (RuleNullAltParseR n r tree) = NullParse n (AltTreeR n tree)
evaluate (RuleNullCatParser l ltree n r rtree) = NullParse n (CatTree n ltree rtree)

instance Eq RuleInstance where
  f == f' = not (f < f' || f' < f)

instance Ord RuleInstance where
  _ <= Init _ = True
  _ <= _ = False

type Queue = Q.MaxQueue RuleInstance


----- STEP FUNCTION -----

step :: Database -> Fact -> Queue -> Queue 
step db fact q = case fact of
    Alt _t0 _t1 _t2 -> Q.union q $ Q.fromList $ 
      do
        let _v0_0 = _t0
        let _v1_0 = _t1
        let _v2_0 = _t2
        concat [
          do
            step0 <- maybeToList (_factsNullParse db HashMap.!? _v2_0)
            _v3_0 <- HashSet.toList step0
            return $ RuleNullAltParseR _v0_0 _v2_0 _v3_0,
          do
            step0 <- maybeToList (_factsNullParse db HashMap.!? _v1_0)
            _v3_0 <- HashSet.toList step0
            return $ RuleNullAltParseL _v1_0 _v0_0 _v3_0,
          do
            guard (_v2_0 `HashSet.member` (_factsNullable db))
            return $ RuleNAltR _v0_0 _v2_0,
          do
            guard (_v1_0 `HashSet.member` (_factsNullable db))
            return $ RuleNAltL _v1_0 _v0_0
          ]
    Cat _t0 _t1 _t2 -> Q.union q $ Q.fromList $ 
      do
        let _v0_0 = _t0
        let _v1_0 = _t1
        let _v2_0 = _t2
        concat [
          do
            step0 <- maybeToList (_factsNullParse db HashMap.!? _v1_0)
            _v3_0 <- HashSet.toList step0
            step1 <- maybeToList (_factsNullParse db HashMap.!? _v2_0)
            _v4_0 <- HashSet.toList step1
            return $ RuleNullCatParser _v1_0 _v3_0 _v0_0 _v2_0 _v4_0,
          do
            guard (_v1_0 `HashSet.member` (_factsNullable db))
            guard (_v2_0 `HashSet.member` (_factsNullable db))
            return $ RuleNCat _v1_0 _v0_0 _v2_0
          ]
    Eps _t0 -> Q.union q $ Q.fromList $ 
      do
        let _v0_0 = _t0
        concat [
          do
            return $ RuleNEps _v0_0,
          do
            return $ RuleNullTree _v0_0
          ]
    NullParse _t0 _t1 -> Q.union q $ Q.fromList $ 
      do
        let _v0_0 = _t0
        let _v1_0 = _t1
        concat [
          do
            (_v3_0, step0) <- HashMap.toList (_factsAlt db)
            step1 <- maybeToList (step0 HashMap.!? _v0_0)
            _v2_0 <- HashSet.toList step1
            return $ RuleNullAltParseR _v2_0 _v0_0 _v1_0,
          do
            step0 <- maybeToList (_factsAlt db HashMap.!? _v0_0)
            (_v3_0, step1) <- HashMap.toList step0
            _v2_0 <- HashSet.toList step1
            return $ RuleNullAltParseL _v0_0 _v2_0 _v1_0,
          do
            (_v3_0, step0) <- HashMap.toList (_factsCat db)
            step1 <- maybeToList (step0 HashMap.!? _v0_0)
            _v2_0 <- HashSet.toList step1
            step2 <- maybeToList (_factsNullParse db HashMap.!? _v3_0)
            _v4_0 <- HashSet.toList step2
            return $ RuleNullCatParser _v3_0 _v4_0 _v2_0 _v0_0 _v1_0,
          do
            step0 <- maybeToList (_factsCat db HashMap.!? _v0_0)
            (_v3_0, step1) <- HashMap.toList step0
            _v2_0 <- HashSet.toList step1
            step2 <- maybeToList (_factsNullParse db HashMap.!? _v3_0)
            _v4_0 <- HashSet.toList step2
            return $ RuleNullCatParser _v0_0 _v1_0 _v2_0 _v3_0 _v4_0
          ]
    Nullable _t0 -> Q.union q $ Q.fromList $ 
      do
        let _v0_0 = _t0
        concat [
          do
            (_v2_0, step0) <- HashMap.toList (_factsAlt db)
            step1 <- maybeToList (step0 HashMap.!? _v0_0)
            _v1_0 <- HashSet.toList step1
            return $ RuleNAltR _v1_0 _v0_0,
          do
            step0 <- maybeToList (_factsAlt db HashMap.!? _v0_0)
            (_v2_0, step1) <- HashMap.toList step0
            _v1_0 <- HashSet.toList step1
            return $ RuleNAltL _v0_0 _v1_0,
          do
            (_v2_0, step0) <- HashMap.toList (_factsCat db)
            step1 <- maybeToList (step0 HashMap.!? _v0_0)
            _v1_0 <- HashSet.toList step1
            guard (_v2_0 `HashSet.member` (_factsNullable db))
            return $ RuleNCat _v2_0 _v1_0 _v0_0,
          do
            step0 <- maybeToList (_factsCat db HashMap.!? _v0_0)
            (_v2_0, step1) <- HashMap.toList step0
            _v1_0 <- HashSet.toList step1
            guard (_v2_0 `HashSet.member` (_factsNullable db))
            return $ RuleNCat _v0_0 _v1_0 _v2_0
          ]
    _ -> q

stepAll :: Database -> [Fact] -> Queue -> Queue
stepAll db xs q = foldl' (\q' f -> step db f q') q xs


----- SOLVER -----

loop :: Queue -> Database -> Database
loop q db
  | Just (p, q') <- Q.maxView q =
    let f = evaluate p
     in if db |= f
        then loop q' db
        else let c = mergeContour f db
                 new_facts = filter (not . (db |=)) (maximalContour c)
                 new_db = foldl' insertToDb db new_facts
              in loop (stepAll new_db new_facts q') new_db
  | otherwise = db

solve :: [Fact] -> Database
solve = reSolve emptyDb


reSolve :: Database -> [Fact] -> Database
reSolve db f =
  let q = Q.fromList $ concat [
            Init <$> f,
            [Init (ParserAt 0 (BaseNode "L"))]
          ]
   in loop q db


----- QUERIES -----

tokens :: Database -> [Fact]
tokens db = do
  (_v0_0, step0) <- HashMap.toList (_factsToken db)
  _v1_0 <- HashSet.toList (step0)
  return $ Token _v0_0 _v1_0

ns :: Database -> [Fact]
ns db = do
  _v0_0 <- HashSet.toList (_factsNullable db)
  return $ Nullable _v0_0

nullParses :: Node -> Database -> [Fact]
nullParses _v0_0 db = do
  step0 <- maybeToList (_factsNullParse db HashMap.!? _v0_0)
  _v1_0 <- HashSet.toList (step0)
  return $ NullParse _v0_0 _v1_0

