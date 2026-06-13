-- | Bidirectional type checker — the kernel's public API.
module Core.Check
  ( TC
  , defaultFuel
  , runTC
  , runTCWithFuel
  , infer
  , check
  , inferTop
  , checkTop
  ) where

import Control.Monad (unless)
import Control.Monad.Reader (local)
import Control.Monad.Except (throwError)
import Core.Context
import Core.Conv (conv)
import Core.Error
import Core.Eval (eval, instCl, vApp)
import Core.Name (Ix (..), Lvl (..), Name (..), unIx)
import Core.Quote (quote)
import Core.Syntax
import Core.TC
import Core.Univ
import Core.Value
import Ext.Interface (checkExt, inferExt)
import Data.Text (pack)

infer :: Term -> TC (Term, Val)
infer = \case
  Ann t a -> do
    tickFuel
    (a', _) <- inferType a
    ty <- evalTerm a'
    t' <- check t ty
    pure (t', ty)
  t -> do
    tickFuel
    inferSynth t

inferSynth :: Term -> TC (Term, Val)
inferSynth = \case
  Var ix -> inferVar ix
  U l -> pure (U l, VU (succLevel l))
  Pi x a b -> inferPi x a b
  App f x -> inferApp f x
  Sigma x a b -> inferSigma x a b
  Pair a b -> inferPair a b
  Fst p -> inferFst p
  Snd p -> inferSnd p
  Id a u v -> inferId a u v
  Refl t -> inferRefl t
  J a u p r v w -> inferJ a u p r v w
  Nat -> pure (Nat, VU LZero)
  Zero -> pure (Zero, VNat)
  Succ n -> inferSucc n
  NatElim p z s n -> inferNatElim p z s n
  Empty -> pure (Empty, VU LZero)
  EmptyElim p t -> inferEmptyElim p t
  Unit -> pure (Unit, VU LZero)
  Star -> pure (Star, VUnit)
  Lam _ _ -> throwError (InternalError "cannot infer type of lambda; use an annotation")
  ExtTerm tag args -> inferExt tag args
  Ann _ _ -> throwError (InternalError "inferSynth reached Ann")

inferVar :: Ix -> TC (Term, Val)
inferVar ix = do
  ctx <- getCtx
  case lookupVar ctx ix of
    Nothing -> throwError (UnboundVariable (Name (pack ("?" <> show (unIx ix)))))
    Just entry -> pure (Var ix, entryType entry)

inferPi :: Name -> Term -> Term -> TC (Term, Val)
inferPi x a b = do
  (a', li) <- inferType a
  aVal <- evalTerm a'
  (b', lj) <- local (\c -> extendCtx c x aVal) (inferType b)
  pure (Pi x a' b', VU (maxLevel li lj))

inferApp :: Term -> Term -> TC (Term, Val)
inferApp f x = do
  ctx <- getCtx
  (f', ty) <- infer f
  (a, cl) <- expectPi ty
  x' <- check x a
  let xVal = eval (ctxEnv ctx) x'
  pure (App f' x', instCl cl xVal)

inferSigma :: Name -> Term -> Term -> TC (Term, Val)
inferSigma x a b = do
  (a', li) <- inferType a
  aVal <- evalTerm a'
  (b', lj) <- local (\c -> extendCtx c x aVal) (inferType b)
  pure (Sigma x a' b', VU (maxLevel li lj))

inferPair :: Term -> Term -> TC (Term, Val)
inferPair a b = do
  ctx <- getCtx
  (a', tyA) <- infer a
  cl <- sigmaClosure tyA
  let aVal = eval (ctxEnv ctx) a'
  b' <- check b (instCl cl aVal)
  pure (Pair a' b', VPair aVal (eval (ctxEnv ctx) b'))

inferFst :: Term -> TC (Term, Val)
inferFst p = do
  (p', VSigma a _) <- infer p >>= asSigmaPair
  pure (Fst p', a)

inferSnd :: Term -> TC (Term, Val)
inferSnd p = do
  ctx <- getCtx
  (p', VSigma _ cl) <- infer p >>= asSigmaPair
  let pVal = eval (ctxEnv ctx) p'
  pure (Snd p', instCl cl (pairFst pVal))

inferId :: Term -> Term -> Term -> TC (Term, Val)
inferId a u v = do
  ctx <- getCtx
  a' <- checkTypeTerm a
  let aVal = eval (ctxEnv ctx) a'
  u' <- check u aVal
  v' <- check v aVal
  pure (Id a' u' v', VId aVal (eval (ctxEnv ctx) u') (eval (ctxEnv ctx) v'))

inferRefl :: Term -> TC (Term, Val)
inferRefl t = do
  ctx <- getCtx
  (t', a) <- infer t
  let tVal = eval (ctxEnv ctx) t'
  pure (Refl t', VId a tVal tVal)

inferJ :: Term -> Term -> Term -> Term -> Term -> Term -> TC (Term, Val)
inferJ a u p r v w = do
  ctx <- getCtx
  a' <- checkTypeTerm a
  let aVal = eval (ctxEnv ctx) a'
  u' <- check u aVal
  let uVal = eval (ctxEnv ctx) u'
  p' <- check p (motiveVal aVal uVal)
  let pVal = eval (ctxEnv ctx) p'
  r' <- check r (applyMotiveVal pVal uVal (VRefl uVal))
  v' <- check v aVal
  let vVal = eval (ctxEnv ctx) v'
  w' <- check w (VId aVal uVal vVal)
  let wVal = eval (ctxEnv ctx) w'
  pure (J a' u' p' r' v' w', applyMotiveVal pVal vVal wVal)

inferSucc :: Term -> TC (Term, Val)
inferSucc n = do
  n' <- check n VNat
  pure (Succ n', VNat)

inferNatElim :: Term -> Term -> Term -> Term -> TC (Term, Val)
inferNatElim p z s n = do
  ctx <- getCtx
  let env = ctxEnv ctx
  p' <- check p (VPi VNat (Closure (env, U LZero)))
  let pVal = eval env p'
  z' <- check z (applyPiVal pVal VZero)
  s' <- check s (stepperVal pVal)
  n' <- check n VNat
  pure (NatElim p' z' s' n', natElimVal pVal (eval env n') (eval env z') (eval env s'))

inferEmptyElim :: Term -> Term -> TC (Term, Val)
inferEmptyElim p t = do
  ctx <- getCtx
  p' <- check p (VU LZero)
  _ <- check t VEmpty
  pure (EmptyElim p' t, eval (ctxEnv ctx) p')

check :: Term -> Val -> TC Term
check t ty = do
  tickFuel
  ctx <- getCtx
  case t of
    Lam x body | VPi a cl <- ty -> do
      let lvl = ctxSize ctx
      body' <- local (\c -> extendCtx c x a) (check body (instCl cl (VVar lvl)))
      pure (Lam x body')
    Pair a b | VSigma a' cl <- ty -> do
      a'' <- check a a'
      b'' <- check b (instCl cl (eval (ctxEnv ctx) a''))
      pure (Pair a'' b'')
    Star | conv (ctxSize ctx) ty VUnit -> pure Star
    ExtTerm tag args -> checkExt tag args ty
    t' -> do
      (t'', ty') <- infer t'
      forceConv ctx ty' ty
      pure t''

inferTop :: Term -> Either TypeError (Term, Val)
inferTop t = runTC (infer t) emptyCtx

checkTop :: Term -> Val -> Either TypeError Term
checkTop t v = runTC (check t v) emptyCtx

inferType :: Term -> TC (Term, Level)
inferType t = do
  (t', v) <- infer t
  l <- valAsType v
  pure (t', l)

checkTypeTerm :: Term -> TC Term
checkTypeTerm t = do
  (_, l) <- inferType t
  check t (VU l)

valAsType :: Val -> TC Level
valAsType (VU l) = pure l
valAsType v = do
  ctx <- getCtx
  throwError (NotAType (quote (ctxSize ctx) v))

expectPi :: Val -> TC (Val, Closure Val)
expectPi (VPi a cl) = pure (a, cl)
expectPi v = do
  ctx <- getCtx
  throwError (NotAFunction (quote (ctxSize ctx) v))

asSigmaPair :: (Term, Val) -> TC (Term, Val)
asSigmaPair (t, v@(VSigma _ _)) = pure (t, v)
asSigmaPair (_, v) = do
  ctx <- getCtx
  throwError (NotAPair (quote (ctxSize ctx) v))

sigmaClosure :: Val -> TC (Closure Val)
sigmaClosure (VSigma _ cl) = pure cl
sigmaClosure v = do
  c <- getCtx
  throwError (NotAPair (quote (ctxSize c) v))

forceConv :: Ctx -> Val -> Val -> TC ()
forceConv c tyGot tyExpected =
  unless (conv (ctxSize c) tyGot tyExpected) $
    throwError
      TypeMismatch
        { expected = quote (ctxSize c) tyExpected
        , got = quote (ctxSize c) tyGot
        , context = c
        }

evalTerm :: Term -> TC Val
evalTerm t = do
  c <- getCtx
  pure (eval (ctxEnv c) t)

pairFst :: Val -> Val
pairFst (VPair a _) = a
pairFst p = VFst p

motiveVal :: Val -> Val -> Val
motiveVal a u =
  let body = Pi (Name (pack "v")) (Id (quote0 a) (quote0 u) (Var (Ix 0))) (U LZero)
   in VPi a (Closure ([], body))

applyMotiveVal :: Val -> Val -> Val -> Val
applyMotiveVal p v w = go p (0 :: Int)
  where
    go (VLam cl) 0 = go (instCl cl v) 1
    go (VLam cl) 1 = instCl cl w
    go (VPi _ (Closure (env, Pi _ (Id _ _ (Var (Ix 0))) rest))) _ =
      eval (w : v : env) rest
    go (VPi _ cl) _ = go (instCl cl v) 1
    go ty _ = ty

applyPiVal :: Val -> Val -> Val
applyPiVal (VPi _ cl) x = instCl cl x
applyPiVal _ _ = VU LZero

stepperVal :: Val -> Val
stepperVal p =
  let body =
        Lam
          (Name (pack "n"))
          ( Lam
              (Name (pack "r"))
              (App (Var (Ix 2)) (Succ (Var (Ix 1))))
          )
   in VPi VNat (Closure ([p], body))

natElimVal :: Val -> Val -> Val -> Val -> Val
natElimVal _ VZero z _ = z
natElimVal p (VSucc n) z s = vApp (vApp s n) (natElimVal p n z s)
natElimVal p n z s = VNatElim p z s n

quote0 :: Val -> Term
quote0 = quote (Lvl 0)
