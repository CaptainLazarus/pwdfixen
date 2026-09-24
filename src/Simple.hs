module Simple where

----- FIXEN IMPORTS -----
import Data.HashMap.Strict (HashMap)
import qualified Data.HashMap.Strict as HashMap
import Data.HashSet (HashSet)
import qualified Data.HashSet as HashSet
import Data.Maybe
import Control.Monad
import qualified Data.PQueue.Max as Q



----- FACTS -----
data Fact = SimpleRel String Int
  deriving (Show, Eq)

factLeq :: Fact -> Fact -> Bool
factLeq (SimpleRel v0 v1) (SimpleRel v'0 v'1) = (v0 == v'0) && (v1 == v'1)

maximalContour :: [Fact] -> [Fact]
maximalContour [] = []
maximalContour [x] = [x]
maximalContour (x : xs) =
  if any (factLeq x) xs 
  then maximalContour xs
  else x : maximalContour (filter (\x' -> not (factLeq x' x)) xs)

----- FACT DATABASE -----
data Database = Database
  { _factsSimpleRel :: HashMap String (HashSet Int)
  } deriving Eq

emptyDb :: Database
emptyDb = Database
  { _factsSimpleRel = HashMap.empty
  }

infix 0 |=

(|=) :: Database -> Fact -> Bool
db |= (SimpleRel _v0 _v1) =
  let db' = _factsSimpleRel db
   in fromMaybe False $ do
        step1 <- db' HashMap.!? _v0
        return $ _v1 `HashSet.member` step1

insertToDb :: Database -> Fact -> Database
insertToDb db (SimpleRel _v0 _v1) =
  let mp = _factsSimpleRel db
      new_fact = HashMap.singleton _v0 (HashSet.singleton _v1)
      mp' = HashMap.unionWith
              (HashSet.union)
              new_fact
              mp
   in db { _factsSimpleRel = mp' }

mergeContour :: Fact -> Database -> [Fact]
mergeContour f@(SimpleRel _ _) _ = [f]

----- RULE INSTANCES -----
data RuleInstance
       = Init Fact
  deriving Show

evaluate :: RuleInstance -> Fact
evaluate (Init f) = f

instance Eq RuleInstance where
  f == f' = not (f < f' || f' < f)

instance Ord RuleInstance where
  _ <= Init _ = True
  _ <= _ = False

type Queue = Q.MaxQueue RuleInstance


----- STEP FUNCTION -----

step :: Database -> Fact -> Queue -> Queue 
step db fact q = case fact of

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
            [Init (SimpleRel "start" 0)]
          ]
   in loop q db


----- QUERIES -----

facts :: Database -> [Fact]
facts db = do
  (_v0_0, step0) <- HashMap.toList (_factsSimpleRel db)
  _v1_0 <- HashSet.toList (step0)
  return $ SimpleRel _v0_0 _v1_0

