{-
  Intrinsically typed λ-calculus.

  Typing rules become constructors of a GADT indexed by context and type,
  and variables become typed pointers into that context:

    eval :: Env ctx -> Term ctx a -> a

  Evaluation needs no value tags, no Maybe, and no error case.
  An ill-typed term is not rejected by a checker; it cannot be written.
  The rules are in typed.md. Run with: runghc typed.hs
-}
{-# LANGUAGE GHC2021 #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}

module Main (main) where

import Control.Monad (when)
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.Kind (Type)
import System.Exit (exitFailure)
import System.IO (hSetEncoding, stdout, utf8)

-- Γ ∋ n : A
data Var (ctx :: [Type]) (a :: Type) where
  -- 0
  VHere :: Var (a ': ctx) a
  -- S n
  VThere :: Var ctx a -> Var (b ': ctx) a

-- ρ ∈ ⟦Γ⟧
data Env (ctx :: [Type]) where
  -- ∅
  EEmpty :: Env '[]
  -- ρ, v
  ECons :: a -> Env ctx -> Env (a ': ctx)

-- Γ ⊢ M : A
data Term (ctx :: [Type]) (a :: Type) where
  -- n
  TVar :: Var ctx a -> Term ctx a
  -- λ. M
  TLambda :: Term (a ': ctx) b -> Term ctx (a -> b)
  -- M N
  TApply :: Term ctx (a -> b) -> Term ctx a -> Term ctx b
  -- true
  TTrue :: Term ctx Bool
  -- false
  TFalse :: Term ctx Bool
  -- if M then N else L
  TIf :: Term ctx Bool -> Term ctx a -> Term ctx a -> Term ctx a

-- EEmpty is impossible because Var '[] a has no inhabitants
lookupEnv :: Var ctx a -> Env ctx -> a
lookupEnv VHere (ECons value _) = value
lookupEnv (VThere index) (ECons _ rest) = lookupEnv index rest

eval :: Env ctx -> Term ctx a -> a
eval env term = case term of
  TVar index -> lookupEnv index env
  TLambda body -> \arg -> eval (ECons arg env) body
  TApply funct arg -> (eval env funct) (eval env arg)
  TTrue -> True
  TFalse -> False
  TIf cond thenBranch elseBranch ->
    if eval env cond then eval env thenBranch else eval env elseBranch

-- examples

infixl 9 $$

($$) :: Term ctx (a -> b) -> Term ctx a -> Term ctx b
($$) = TApply

lam :: Term (a ': ctx) b -> Term ctx (a -> b)
lam = TLambda

v0 :: Term (a ': ctx) a
v0 = TVar VHere

v1 :: Term (b ': a ': ctx) a
v1 = TVar (VThere VHere)

v2 :: Term (c ': b ': a ': ctx) a
v2 = TVar (VThere (VThere VHere))

v3 :: Term (d ': c ': b ': a ': ctx) a
v3 = TVar (VThere (VThere (VThere VHere)))

run :: Term '[] a -> a
run = eval EEmpty

-- λx. x
termId :: Term ctx (a -> a)
termId = lam v0

-- λx. λy. x
combK :: Term ctx (a -> b -> a)
combK = lam (lam v1)

-- λf. λg. λx. f x (g x)
combS :: Term ctx ((a -> b -> c) -> (a -> b) -> a -> c)
combS = lam (lam (lam ((v2 $$ v0) $$ (v1 $$ v0))))

-- λx. if x then false else true
termNot :: Term ctx (Bool -> Bool)
termNot = lam (TIf v0 TFalse TTrue)

-- λx. λy. if x then y else false
termAnd :: Term ctx (Bool -> Bool -> Bool)
termAnd = lam (lam (TIf v1 v0 TFalse))

-- λf. λx. f (f x)
twice :: Term ctx ((a -> a) -> a -> a)
twice = lam (lam (v1 $$ (v1 $$ v0)))

-- λb. if b then (λx. x) else not
choose :: Term ctx (Bool -> Bool -> Bool)
choose = lam (TIf v0 termId termNot)

-- λx : 𝔹 → 𝔹. λx : 𝔹. x
shadow :: Term ctx ((Bool -> Bool) -> Bool -> Bool)
shadow = lam (lam v0)

-- λf. λx. f (f ... x)
church :: forall a ctx. Int -> Term ctx ((a -> a) -> a -> a)
church count = lam (lam (body count))
  where
    body :: Int -> Term (a ': (a -> a) ': ctx) a
    body 0 = v0
    body k = v1 $$ body (k - 1)

-- λm. λn. λf. λx. m f (n f x)
termAdd :: Term ctx (((a -> a) -> a -> a) -> ((a -> a) -> a -> a) -> (a -> a) -> a -> a)
termAdd = lam (lam (lam (lam ((v3 $$ v1) $$ ((v2 $$ v1) $$ v0)))))

-- λm. λn. λf. m (n f)
termMul :: Term ctx ((b -> c) -> (a -> b) -> a -> c)
termMul = lam (lam (lam (v2 $$ (v1 $$ v0))))

toInt :: ((Int -> Int) -> Int -> Int) -> Int
toInt numeral = numeral (+ 1) 0

checkEq :: (Eq a, Show a) => IORef Bool -> String -> a -> a -> IO ()
checkEq failed name received expected
  | received == expected =
      putStrLn ("ok    " ++ name ++ "  =  " ++ show received)
  | otherwise = do
      writeIORef failed True
      putStrLn
        ( "FAIL  "
            ++ name
            ++ "  =  "
            ++ show received
            ++ ", expected "
            ++ show expected
        )

main :: IO ()
main = do
  hSetEncoding stdout utf8
  failed <- newIORef False
  -- failed is in the context, so GHC does not generalize this one alone
  let check :: (Eq a, Show a) => String -> a -> a -> IO ()
      check = checkEq failed

  check "(λx. x : 𝔹 → 𝔹) true" (run (termId $$ TTrue)) True
  check "not true" (run (termNot $$ TTrue)) False
  check "and true false" (run (termAnd $$ TTrue $$ TFalse)) False
  check "and true true" (run (termAnd $$ TTrue $$ TTrue)) True
  check "twice not true" (run (twice $$ termNot $$ TTrue)) True
  -- branches of TIf can be functions, not only booleans
  check "choose false true" (run (choose $$ TFalse $$ TTrue)) False
  -- VHere picks the inner 𝔹, not the outer 𝔹 → 𝔹
  check "(λx : 𝔹 → 𝔹. λx : 𝔹. x) not true" (run (shadow $$ termNot $$ TTrue)) True
  check "(S K K : 𝔹 → 𝔹) true" (run (combS $$ combK $$ combK $$ TTrue)) True

  -- open term f x evaluated in ρ = (true, not)
  let openEnv :: Env '[Bool, Bool -> Bool]
      openEnv = ECons True (ECons (run termNot) EEmpty)
      openTerm :: Term '[Bool, Bool -> Bool] Bool
      openTerm = v1 $$ v0
  check "f x  in  [x ↦ true, f ↦ not]" (eval openEnv openTerm) False

  -- polymorphic STLC terms run directly on host Ints without adding Int to Term
  check "2 + 3" (toInt (run (termAdd $$ church 2 $$ church 3))) 5
  check "6 × 7" (toInt (run (termMul $$ church 6 $$ church 7))) 42

  -- terms rejected by stlc.ml cannot be constructed here at all:
  --   TApply TTrue TFalse          needs Bool ~ (Bool -> b)
  --   lam (v0 $$ v0)               needs a ~ (a -> b)
  --   run v0                       needs Var '[] a, which has no constructors

  isFailed <- readIORef failed
  when isFailed exitFailure
