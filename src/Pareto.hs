module Pareto where

----- FIXEN IMPORTS -----
import Data.HashMap.Strict (HashMap)
import qualified Data.HashMap.Strict as HashMap
import Data.HashSet (HashSet)
import qualified Data.HashSet as HashSet
import Data.Maybe
import Control.Monad
import qualified Data.PQueue.Max as Q


----- USER CODE START -----
costMlbs x y = [max x y]
----- USER CODE END -----

----- FACTS -----
data Fact = CostTo String Int Int
          | Edge String String Int Int
  deriving (Show, Eq)

factLeq :: Fact -> Fact -> Bool
factLeq (CostTo v0 v1 v2) (CostTo v'0 v'1 v'2) = (v0 == v'0) && (v1 >= v'1) && (v2 >= v'2)
factLeq (Edge v0 v1 v2 v3) (Edge v'0 v'1 v'2 v'3) = (v0 == v'0) && (v1 == v'1) && (v2 >= v'2) && (v3 >= v'3)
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
  { _factsCostTo :: HashMap String (HashSet (Int, Int))
  , _factsEdge :: HashMap String (HashMap String (HashSet (Int, Int)))
  } deriving Eq

emptyDb :: Database
emptyDb = Database
  { _factsCostTo = HashMap.empty
  , _factsEdge = HashMap.empty
  }

infix 0 |=

(|=) :: Database -> Fact -> Bool
db |= (CostTo _v0 _v1 _v2) =
  let db' = _factsCostTo db
   in fromMaybe False $ do
        step1 <- db' HashMap.!? _v0
        return $ any (\(_t0, _t1) -> ((>=) _v1 _t0) && ((>=) _v2 _t1)) step1
db |= (Edge _v0 _v1 _v2 _v3) =
  let db' = _factsEdge db
   in fromMaybe False $ do
        step1 <- db' HashMap.!? _v0
        step2 <- step1 HashMap.!? _v1
        return $ any (\(_t0, _t1) -> ((>=) _v2 _t0) && ((>=) _v3 _t1)) step2

insertToDb :: Database -> Fact -> Database
insertToDb db (CostTo _v0 _v1 _v2) =
  let mp = _factsCostTo db
      new_fact = HashMap.singleton _v0 (HashSet.singleton (_v1, _v2))
      mp' = HashMap.unionWith
              ((\s1 s2 ->
                  HashSet.union
                    s1
                    (HashSet.filter
                      (\(_t0, _t1) -> not (_t0 /= _v1 && (>=) _t0 _v1 && _t1 /= _v2 && (>=) _t1 _v2))
                      s2)))
              new_fact
              mp
   in db { _factsCostTo = mp' }
insertToDb db (Edge _v0 _v1 _v2 _v3) =
  let mp = _factsEdge db
      new_fact = HashMap.singleton _v0 (HashMap.singleton _v1 (HashSet.singleton (_v2, _v3)))
      mp' = HashMap.unionWith
              (HashMap.unionWith
                ((\s1 s2 ->
                    HashSet.union
                      s1
                      (HashSet.filter
                        (\(_t0, _t1) -> not (_t0 /= _v2 && (>=) _t0 _v2 && _t1 /= _v3 && (>=) _t1 _v3))
                        s2))))
              new_fact
              mp
   in db { _factsEdge = mp' }

mergeContour :: Fact -> Database -> [Fact]
mergeContour f@(CostTo _ _ _) _ = [f]
mergeContour f@(Edge _ _ _ _) _ = [f]

----- RULE INSTANCES -----
data RuleInstance
       = Init Fact
       | RuleAddCost String String Int Int Int Int
  deriving Show

evaluate :: RuleInstance -> Fact
evaluate (Init f) = f
evaluate (RuleAddCost a b price price' time time') = CostTo b (time + time') (price + price')

instance Eq RuleInstance where
  f == f' = not (f < f' || f' < f)

instance Ord RuleInstance where
  _ <= Init _ = True
  _ <= _ = False

type Queue = Q.MaxQueue RuleInstance


----- STEP FUNCTION -----

step :: Database -> Fact -> Queue -> Queue 
step db fact q = case fact of
    CostTo _t0 _t1 _t2 -> Q.union q $ Q.fromList $ 
      do
        let _v0_0 = _t0
        let _v1_0 = _t1
        let _v2_0 = _t2
        step0 <- maybeToList (_factsEdge db HashMap.!? _v0_0)
        (_v3_0, step1) <- HashMap.toList step0
        (_v4_0, _v5_0) <- HashSet.toList step1
        return $ RuleAddCost _v0_0 _v3_0 _v2_0 _v5_0 _v1_0 _v4_0
    Edge _t0 _t1 _t2 _t3 -> Q.union q $ Q.fromList $ 
      do
        let _v0_0 = _t0
        let _v1_0 = _t1
        let _v2_0 = _t2
        let _v3_0 = _t3
        step0 <- maybeToList (_factsCostTo db HashMap.!? _v0_0)
        (_v4_0, _v5_0) <- HashSet.toList step0
        return $ RuleAddCost _v0_0 _v1_0 _v5_0 _v3_0 _v4_0 _v2_0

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
            Init <$> f
          ]
   in loop q db


----- QUERIES -----

allCosts :: Database -> [Fact]
allCosts db = do
  (_v0_0, step0) <- HashMap.toList (_factsCostTo db)
  (_v1_0, _v2_0) <- HashSet.toList step0
  return $ CostTo _v0_0 _v1_0 _v2_0

