{-
  Seven trees in one.

  A binary tree is empty or a root with two subtrees, T ≅ 1 + T². Read T
  as a number and it is a sixth root of 1, so T⁷ = T. There is indeed a
  bijection T⁷ ≅ T, and it only looks at the tops of the seven trees. Here
  it is a chain of twenty steps, each one T ≅ 1 + T² or its inverse, used
  at one place of a sum of powers of T.

  The steps are in seven_trees.md. Run with: runghc seven_trees.hs
-}
{-# LANGUAGE GHC2021 #-}

module Main (main) where

import Control.Monad (foldM, when)
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.List (delete, elemIndex, intercalate, sort)
import System.Exit (exitFailure)
import System.IO (hSetEncoding, stdout, utf8)

-- ── Trees ───────────────────────────────────────────────────────────

data Tree
  = -- 0
    Leaf
  | -- [a, b]
    Node Tree Tree
  | -- ?n, an unknown tree, to see how far down the bijection looks
    Hole Int
  deriving (Eq)

instance Show Tree where
  show Leaf = "0"
  show (Node a b) = "[" ++ show a ++ "," ++ show b ++ "]"
  show (Hole n) = "?" ++ show n

-- the trees with n roots
allTrees :: [[Tree]]
allTrees = map withRoots [0 ..]
  where
    withRoots :: Int -> [Tree]
    withRoots 0 = [Leaf]
    withRoots n = [Node a b | i <- [0 .. n - 1], a <- allTrees !! i, b <- allTrees !! (n - 1 - i)]

treesUpTo :: Int -> [Tree]
treesUpTo n = concat (take (n + 1) allTrees)

-- the k-tuples with at most n roots in total
tuplesUpTo :: Int -> Int -> [[Tree]]
tuplesUpTo 0 _ = [[]]
tuplesUpTo k n = [t : ts | i <- [0 .. n], t <- allTrees !! i, ts <- tuplesUpTo (k - 1) (n - i)]

-- ── Sums of powers ──────────────────────────────────────────────────

-- T^a + T^b + …  is  [a, b, …]
type Sum = [Int]

-- an element of it: which summand, and the trees in there
type Elt = (Int, [Tree])

data Move
  = -- summand i goes to the front
    Front Int
  | -- and back
    Back Int
  | -- T^k → T^(k-1) + T^(k+1), on the front summand
    Split
  | -- T^(k-1) + T^(k+1) → T^k, on the two front summands
    Join

inverse :: Move -> Move
inverse (Front i) = Back i
inverse (Back i) = Front i
inverse Split = Join
inverse Join = Split

reshape :: Sum -> Move -> Sum
reshape s (Front i) | (before, k : after) <- splitAt i s = k : before ++ after
reshape (k : s) (Back i) | (before, after) <- splitAt i s = before ++ k : after
reshape (k : s) Split = k - 1 : k + 1 : s
reshape (a : _ : s) Join = a + 1 : s
reshape s _ = s

-- Split is  T · T^(k-1) ≅ (1 + T²) · T^(k-1),  and Join is its inverse.
-- Left n: Split has to know whether the unknown tree n is empty.
apply :: Elt -> Move -> Either Int Elt
apply (t, xs) (Front i)
  | t == i = Right (0, xs)
  | t < i = Right (t + 1, xs)
  | otherwise = Right (t, xs)
apply (t, xs) (Back i)
  | t == 0 = Right (i, xs)
  | t <= i = Right (t - 1, xs)
  | otherwise = Right (t, xs)
apply (0, Leaf : xs) Split = Right (0, xs)
apply (0, Node a b : xs) Split = Right (1, a : b : xs)
apply (0, Hole n : _) Split = Left n
apply (t, xs) Split = Right (t + 1, xs)
apply (0, xs) Join = Right (0, Leaf : xs)
apply (1, a : b : xs) Join = Right (0, Node a b : xs)
apply (t, xs) Join = Right (t - 1, xs)

-- ── The chain ───────────────────────────────────────────────────────

data Step = Unfold Int | Fold Int

-- the moves of one step, if the sum has the powers it needs
movesFor :: Sum -> Step -> Maybe [Move]
movesFor s (Unfold k)
  | k > 0 = do
      i <- elemIndex k s
      Just [Front i, Split]
  | otherwise = Nothing -- T⁰ has no tree to split
movesFor s (Fold k) = do
  i <- elemIndex (k + 1) s
  j <- elemIndex (k - 1) (reshape s (Front i))
  Just [Front i, Front j, Join]

-- all the moves, and the sum after each step
run :: Sum -> [Step] -> Maybe ([Move], [Sum])
run s [] = Just ([], [s])
run s (step : rest) = do
  here <- movesFor s step
  (moves, after) <- run (foldl reshape s here) rest
  Just (here ++ moves, s : after)

steps :: [Step]
steps =
  -- T⁷ → T³ + T⁵ + T⁶ + T⁷ + T⁸
  [Unfold 7, Unfold 6, Unfold 5, Unfold 4]
    -- T³ → T + T³ + T⁴
    ++ [Unfold 3, Unfold 2]
    -- put the T⁷ together again, T + T⁴ are left over
    ++ [Fold 4, Fold 5, Fold 6, Fold 7]
    -- T → T⁰ + T + T² + T³ + T⁵
    ++ [Unfold 1, Unfold 2, Unfold 3, Unfold 4]
    -- T⁵ + T⁴ + T⁷ → T⁵
    ++ [Fold 6, Fold 5]
    -- put the T together again
    ++ [Fold 4, Fold 3, Fold 2, Fold 1]

chain :: [Move]
sums :: [Sum]
(chain, sums) = case run [7] steps of
  Just result -> result
  Nothing -> error "a step does not fit"

-- T⁷ → T and back
seven :: [Tree] -> Either Int Tree
seven ts = do
  (_, us) <- foldM apply (0, ts) chain
  case us of
    [u] -> Right u
    _ -> error "the chain does not end in T"

unseven :: Tree -> Either Int [Tree]
unseven u = snd <$> foldM apply (0, [u]) chainBack

chainBack :: [Move]
chainBack = map inverse (reverse chain)

-- ── The algebra ─────────────────────────────────────────────────────

-- T = 1 + T² is t² = t − 1, and a + b·t is (a, b)
power :: Int -> (Int, Int)
power k = iterate (\(a, b) -> (-b, a + b)) (1, 0) !! k

value :: Sum -> (Int, Int)
value s = (sum (map (fst . power) s), sum (map (snd . power) s))

-- s' is s with one T^k traded for T^(k-1) + T^(k+1)
trades :: Sum -> Sum -> Bool
trades s s' = or [sort s' == sort (k - 1 : k + 1 : delete k s) | k <- s, k > 0]

-- ── Cases ───────────────────────────────────────────────────────────

fill :: Int -> Tree -> Tree -> Tree
fill n r (Hole m) = if n == m then r else Hole m
fill n r (Node a b) = Node (fill n r a) (fill n r b)
fill _ _ Leaf = Leaf

-- Run on unknown trees. When the chain has to know whether one is empty,
-- do both cases. The result is a table of patterns p ↦ q.
cases :: Int -> [Tree] -> [([Tree], Tree)]
cases fresh ps = case seven ps of
  Right q -> [(ps, q)]
  Left n ->
    cases fresh (map (fill n Leaf) ps)
      ++ cases (fresh + 2) (map (fill n (Node (Hole fresh) (Hole (fresh + 1)))) ps)

table :: [([Tree], Tree)]
table = cases 7 (map Hole [0 .. 6])

holes :: Tree -> [Int]
holes (Hole n) = [n]
holes (Node a b) = holes a ++ holes b
holes Leaf = []

-- the number of levels that a pattern says something about
levels :: Tree -> Int
levels (Hole _) = 0
levels Leaf = 1
levels (Node a b) = 1 + max (levels a) (levels b)

-- what the holes of a pattern stand for in a tree
match :: Tree -> Tree -> Maybe [(Int, Tree)]
match (Hole n) t = Just [(n, t)]
match Leaf Leaf = Just []
match (Node a b) (Node c d) = (++) <$> match a c <*> match b d
match _ _ = Nothing

plug :: [(Int, Tree)] -> Tree -> Tree
plug env (Hole n) = maybe (Hole n) id (lookup n env)
plug env (Node a b) = Node (plug env a) (plug env b)
plug _ Leaf = Leaf

-- the same function, read off the table
byTable :: [Tree] -> [Tree]
byTable ts =
  [plug (concat envs) q | (ps, q) <- table, Just envs <- [sequence (zipWith match ps ts)]]

-- ── Checks ──────────────────────────────────────────────────────────

check :: (Eq a, Show a) => IORef Bool -> String -> a -> a -> IO ()
check failed name received expected
  | received == expected =
      putStrLn ("ok    " ++ name ++ "  =  " ++ show received)
  | otherwise = do
      writeIORef failed True
      putStrLn ("FAIL  " ++ name ++ "  =  " ++ show received ++ ", expected " ++ show expected)

holds :: IORef Bool -> String -> Bool -> IO ()
holds failed name ok
  | ok = putStrLn ("ok    " ++ name)
  | otherwise = do
      writeIORef failed True
      putStrLn ("FAIL  " ++ name)

main :: IO ()
main = do
  hSetEncoding stdout utf8
  failed <- newIORef False

  -- the chain
  check failed "steps" (length steps) 20
  check failed "from" (take 1 sums) [[7]]
  check failed "to" (last sums) [1]
  holds failed "every step is T ≅ 1 + T², one way or the other, at one summand" $
    and (zipWith (\s s' -> trades s s' || trades s' s) sums (drop 1 sums))
  holds failed "every sum on the way has the value of T, as a number" $
    all ((== value [1]) . value) sums
  holds failed "one power lower the chain gets stuck, it would have to split T⁰" $
    null (run [6] (map lower steps))

  -- the bijection
  let o = Leaf
      x = Node Leaf Leaf
      comb n = iterate (`Node` o) o !! n
      sends ts =
        check failed ("(" ++ intercalate ", " (map show ts) ++ ")  ↦") (seven ts) . Right
  sends [o, o, o, o, o, o, o] o
  sends [o, o, o, o, o, o, x] x
  sends [x, o, o, o, o, o, o] (comb 7)
  sends [o, o, o, o, o, x, o] (comb 6)

  let tuples = tuplesUpTo 7 5
      trees = treesUpTo 9
  holds failed ("unseven (seven ts) = ts on " ++ show (length tuples) ++ " tuples, total size ≤ 5") $
    all (\ts -> (seven ts >>= unseven) == Right ts) tuples
  holds failed ("seven (unseven t) = t on " ++ show (length trees) ++ " trees, size ≤ 9") $
    all (\t -> (unseven t >>= seven) == Right t) trees

  -- only the tops are looked at
  check failed "cases p ↦ q" (length table) 11
  check failed "levels looked at" (maximum (concatMap (map levels . fst) table)) 4
  holds failed "q has the unknown trees of p, each one once" $
    all (\(ps, q) -> sort (holes q) == sort (concatMap holes ps)) table
  holds failed "the table is the same function on those tuples" $
    all (\ts -> map Right (byTable ts) == [seven ts]) tuples

  isFailed <- readIORef failed
  when isFailed exitFailure
  where
    lower (Unfold k) = Unfold (k - 1)
    lower (Fold k) = Fold (k - 1)
