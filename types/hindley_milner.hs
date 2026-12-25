{-
  Hindley–Milner type inference (Algorithm W).

  No annotations on λ. Fresh type variables stand for unknown types,
  application solves equations by unification with an occurs check,
  and let generalizes over variables not free in the context:

    gen(Γ, A)  =  ∀ᾱ. A     where ᾱ = ftv(A) \ ftv(Γ)

  The rules are in hindley_milner.md. Run with: runghc hindley_milner.hs
-}
{-# LANGUAGE GHC2021 #-}

module Main (main) where

import Control.Monad (when)
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.List (nub)
import System.Exit (exitFailure)
import System.IO (hSetEncoding, stdout, utf8)

type Var = String

type TVar = Int

data Ty
  = -- α
    TyVar TVar
  | -- 𝔹
    TyBool
  | -- A → B
    TyArrow Ty Ty
  deriving (Eq)

data Scheme
  = -- ∀α₁ … αₙ. A
    Forall [TVar] Ty

data Term
  = -- x
    TVar Var
  | -- λx. M
    TLambda Var Term
  | -- M N
    TApply Term Term
  | -- let x = M in N
    TLet Var Term Term
  | -- true
    TTrue
  | -- false
    TFalse
  | -- if M then N else L
    TIf Term Term Term

type Ctx = [(Var, Scheme)]

type Subst = [(TVar, Ty)]

ftvTy :: Ty -> [TVar]
ftvTy ty = case ty of
  TyVar var -> [var]
  TyBool -> []
  TyArrow param ret -> nub (ftvTy param ++ ftvTy ret)

ftvScheme :: Scheme -> [TVar]
ftvScheme (Forall vars body) = [var | var <- ftvTy body, var `notElem` vars]

ftvCtx :: Ctx -> [TVar]
ftvCtx ctx = nub (concatMap (ftvScheme . snd) ctx)

-- normalized printing: first variable seen becomes a, second b, and so on

varName :: Int -> String
varName index =
  let (quotient, remainder) = index `divMod` 26
      letter = toEnum (fromEnum 'a' + remainder) :: Char
   in if quotient == 0
        then [letter]
        else letter : show quotient

normalizeVars :: [TVar] -> [(TVar, String)]
normalizeVars vars = zip (nub vars) [varName i | i <- [0 :: Int ..]]

showTyWith :: [(TVar, String)] -> Ty -> String
showTyWith names ty = case ty of
  TyVar var -> case lookup var names of
    Just name -> name
    Nothing -> "?"
  TyBool -> "𝔹"
  TyArrow param ret ->
    let paramStr = case param of
          TyArrow _ _ -> "(" ++ showTyWith names param ++ ")"
          TyVar _ -> showTyWith names param
          TyBool -> showTyWith names param
     in paramStr ++ " → " ++ showTyWith names ret

showTy :: Ty -> String
showTy ty = showTyWith (normalizeVars (ftvTy ty)) ty

showNormalizedPair :: Ty -> Ty -> (String, String)
showNormalizedPair left right =
  let names = normalizeVars (ftvTy left ++ ftvTy right)
   in (showTyWith names left, showTyWith names right)

-- substitutions

applyTy :: Subst -> Ty -> Ty
applyTy subst ty = case ty of
  TyVar var -> case lookup var subst of
    Just replacement -> replacement
    Nothing -> TyVar var
  TyBool -> TyBool
  TyArrow param ret -> TyArrow (applyTy subst param) (applyTy subst ret)

applyScheme :: Subst -> Scheme -> Scheme
applyScheme subst (Forall vars body) =
  let filtered = [(var, ty) | (var, ty) <- subst, var `notElem` vars]
   in Forall vars (applyTy filtered body)

applyCtx :: Subst -> Ctx -> Ctx
applyCtx subst ctx = [(name, applyScheme subst scheme) | (name, scheme) <- ctx]

-- applyTy (composeSubst after before)  =  applyTy after . applyTy before
composeSubst :: Subst -> Subst -> Subst
composeSubst after before =
  [(var, applyTy after ty) | (var, ty) <- before]
    ++ [(var, ty) | (var, ty) <- after, all ((/= var) . fst) before]

-- unification with occurs check

bindVar :: TVar -> Ty -> Either String Subst
bindVar var ty
  | ty == TyVar var = Right []
  | var `elem` ftvTy ty =
      let (varStr, tyStr) = showNormalizedPair (TyVar var) ty
       in Left ("occurs check: " ++ varStr ++ " in " ++ tyStr)
  | otherwise = Right [(var, ty)]

unify :: Ty -> Ty -> Either String Subst
unify left right = case (left, right) of
  (TyVar var, ty) -> bindVar var ty
  (ty, TyVar var) -> bindVar var ty
  (TyBool, TyBool) -> Right []
  (TyArrow p1 r1, TyArrow p2 r2) -> do
    s1 <- unify p1 p2
    s2 <- unify (applyTy s1 r1) (applyTy s1 r2)
    pure (composeSubst s2 s1)
  _ ->
    let (leftStr, rightStr) = showNormalizedPair left right
     in Left ("cannot unify " ++ leftStr ++ " with " ++ rightStr)

-- fresh variable supply and failure

newtype Infer a = Infer (Int -> Either String (a, Int))

instance Functor Infer where
  fmap f (Infer step) =
    Infer
      ( \supply -> case step supply of
          Left err -> Left err
          Right (val, supply') -> Right (f val, supply')
      )

instance Applicative Infer where
  pure val = Infer (\supply -> Right (val, supply))
  Infer stepF <*> Infer stepX =
    Infer
      ( \supply -> case stepF supply of
          Left err -> Left err
          Right (f, supply') -> case stepX supply' of
            Left err -> Left err
            Right (x, supply'') -> Right (f x, supply'')
      )

instance Monad Infer where
  Infer step >>= k =
    Infer
      ( \supply -> case step supply of
          Left err -> Left err
          Right (val, supply') ->
            let Infer step' = k val
             in step' supply'
      )

typeError :: String -> Infer a
typeError message = Infer (\_ -> Left message)

liftEither :: Either String a -> Infer a
liftEither result =
  Infer
    ( \supply -> case result of
        Left err -> Left err
        Right val -> Right (val, supply)
    )

freshTVar :: Infer Ty
freshTVar = Infer (\supply -> Right (TyVar supply, supply + 1))

-- gen(Γ, A) = ∀ᾱ. A  where ᾱ = ftv(A) \ ftv(Γ)
generalize :: Ctx -> Ty -> Scheme
generalize ctx ty =
  let ctxVars = ftvCtx ctx
      bound = [var | var <- ftvTy ty, var `notElem` ctxVars]
   in Forall bound ty

instantiate :: Scheme -> Infer Ty
instantiate (Forall vars body) = do
  freshPairs <- mapM (\var -> do fresh <- freshTVar; pure (var, fresh)) vars
  pure (applyTy freshPairs body)

-- Algorithm W
infer :: Ctx -> Term -> Infer (Subst, Ty)
infer ctx term = case term of
  TVar name -> case lookup name ctx of
    Nothing -> typeError ("unbound variable " ++ name)
    Just scheme -> do
      ty <- instantiate scheme
      pure ([], ty)
  TLambda name body -> do
    param <- freshTVar
    (s1, ret) <- infer ((name, Forall [] param) : ctx) body
    pure (s1, TyArrow (applyTy s1 param) ret)
  TApply funct arg -> do
    (s1, functTy) <- infer ctx funct
    (s2, argTy) <- infer (applyCtx s1 ctx) arg
    retTy <- freshTVar
    s3 <- liftEither (unify (applyTy s2 functTy) (TyArrow argTy retTy))
    let s = composeSubst s3 (composeSubst s2 s1)
    pure (s, applyTy s3 retTy)
  TLet name rhs body -> do
    (s1, rhsTy) <- infer ctx rhs
    let ctx1 = applyCtx s1 ctx
        scheme = generalize ctx1 rhsTy
    (s2, bodyTy) <- infer ((name, scheme) : ctx1) body
    pure (composeSubst s2 s1, bodyTy)
  TTrue -> pure ([], TyBool)
  TFalse -> pure ([], TyBool)
  TIf cond thenBranch elseBranch -> do
    (s1, condTy) <- infer ctx cond
    s2 <- liftEither (unify condTy TyBool)
    let s12 = composeSubst s2 s1
    (s3, thenTy) <- infer (applyCtx s12 ctx) thenBranch
    let s123 = composeSubst s3 s12
    (s4, elseTy) <- infer (applyCtx s123 ctx) elseBranch
    let s1234 = composeSubst s4 s123
    s5 <- liftEither (unify (applyTy s4 thenTy) elseTy)
    pure (composeSubst s5 s1234, applyTy s5 elseTy)

inferTop :: Term -> Either String Ty
inferTop term =
  let Infer step = infer [] term
   in case step 0 of
        Left err -> Left err
        Right ((_, ty), _) -> Right ty

-- examples

infixl 9 $$

v :: Var -> Term
v = TVar

lam :: Var -> Term -> Term
lam = TLambda

($$) :: Term -> Term -> Term
($$) = TApply

letIn :: Var -> Term -> Term -> Term
letIn = TLet

accept :: IORef Bool -> String -> Term -> String -> IO ()
accept failed name term expected = case inferTop term of
  Right ty
    | received == expected ->
        putStrLn ("ok    " ++ name ++ "  :  " ++ received)
    | otherwise -> do
        writeIORef failed True
        putStrLn
          ( "FAIL  "
              ++ name
              ++ "  :  "
              ++ received
              ++ ", expected "
              ++ expected
          )
    where
      received = showTy ty
  Left message -> do
    writeIORef failed True
    putStrLn
      ( "FAIL  "
          ++ name
          ++ "  error: "
          ++ message
          ++ ", expected "
          ++ expected
      )

reject :: IORef Bool -> String -> Term -> String -> IO ()
reject failed name term expected = case inferTop term of
  Left message
    | message == expected ->
        putStrLn ("ok    " ++ name ++ "  ✗  " ++ message)
    | otherwise -> do
        writeIORef failed True
        putStrLn
          ( "FAIL  "
              ++ name
              ++ "  error: "
              ++ message
              ++ ", expected error: "
              ++ expected
          )
  Right ty -> do
    writeIORef failed True
    putStrLn
      ( "FAIL  "
          ++ name
          ++ "  :  "
          ++ showTy ty
          ++ ", expected error: "
          ++ expected
      )

main :: IO ()
main = do
  hSetEncoding stdout utf8
  failed <- newIORef False

  let combI = lam "x" (v "x")
      combK = lam "x" (lam "y" (v "x"))
      combS = lam "f" (lam "g" (lam "x" (v "f" $$ v "x" $$ (v "g" $$ v "x"))))
      compose = lam "f" (lam "g" (lam "x" (v "f" $$ (v "g" $$ v "x"))))

  -- principal types of combinators
  accept failed "I = λx. x" combI "a → a"
  accept failed "K = λx. λy. x" combK "a → b → a"
  accept failed "S = λf. λg. λx. f x (g x)" combS "(a → b → c) → (a → b) → a → c"
  accept failed "compose = λf. λg. λx. f (g x)" compose "(a → b) → (c → a) → c → b"

  -- let-polymorphism vs monomorphic λ-bound variables
  accept failed "let id = λx. x in id id" (letIn "id" combI (v "id" $$ v "id")) "a → a"
  accept
    failed
    "let id = λx. x in if id true then id (λy. y) false else false"
    (letIn "id" combI (TIf (v "id" $$ TTrue) (v "id" $$ lam "y" (v "y") $$ TFalse) TFalse))
    "𝔹"
  reject
    failed
    "(λid. id id) (λx. x)"
    (lam "id" (v "id" $$ v "id") $$ combI)
    "occurs check: a in a → b"

  -- self-application fails the occurs check
  reject failed "λx. x x" (lam "x" (v "x" $$ v "x")) "occurs check: a in a → b"

  -- generalization must subtract ftv(Γ), after applying S₁ to Γ:
  -- ignoring Γ gives y : ∀a. a and turns λx. let y = x in y into a → b
  accept
    failed
    "λx. let y = x in y"
    (lam "x" (letIn "y" (v "x") (v "y")))
    "a → a"
  -- generalizing against Γ instead of S₁Γ misses the new variable in f : 𝔹 → a
  accept
    failed
    "λf. let y = f true in y"
    (lam "f" (letIn "y" (v "f" $$ TTrue) (v "y")))
    "(𝔹 → a) → a"

  -- constructor clashes and scope errors
  reject failed "true false" (TTrue $$ TFalse) "cannot unify 𝔹 with 𝔹 → a"
  reject
    failed
    "if true then true else (λx. x)"
    (TIf TTrue TTrue combI)
    "cannot unify 𝔹 with a → a"
  reject failed "x" (v "x") "unbound variable x"

  isFailed <- readIORef failed
  when isFailed exitFailure
