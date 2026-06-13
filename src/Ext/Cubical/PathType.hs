-- | Path types: @PathP@, abstraction, and application.
--
-- Corresponds to CCHM (2016).
--
-- Dependencies: 'Ext.Cubical.Interval', 'Ext.Interface', 'Core.Check'.
module Ext.Cubical.PathType
  ( pathTypeTag
  , pathAbsTag
  , pathAppTag
  , pathType
  , pathAbs
  , pathApp
  , pathExtensions
  , registerPathExtensions
  , vPathType
  , isPathAbsVal
  , pathAbsBodyVal
  , evalPathAppVal
  ) where

import Control.Monad (unless)
import Control.Monad.Except (throwError)
import Control.Monad.Reader (local)
import Core.Check (check, infer)
import Core.Context (ctxEnv, ctxSize)
import Core.Conv (conv)
import Core.Error (TypeError (..))
import Core.Eval (eval, instCl)
import Core.Name (Lvl (..), Name (..), unLvl)
import Core.Quote (quote)
import Core.Syntax (ExtTag (..), Term (..))
import Core.TC (TC, getCtx)
import Core.Value (Closure (..), Env, Val (..))
import qualified Data.Text as T
import Data.Text (Text, pack)
import Ext.Cubical.Interval
  ( IExpr (..)
  , ccSubst
  , cubCtxOp
  , evalITerm
  , getCubicalCtx
  , i0Tag
  , i1Tag
  , pushIntervalVar
  , vI0
  , vI1
  )
import Ext.Interface (TheoryExtension (..), registerExtension)
import Prettyprinter (pretty, (<+>))

pathTypeTag :: ExtTag
pathTypeTag = ExtTag "cub:path-type"

pathAbsTag :: ExtTag
pathAbsTag = ExtTag "cub:path-abs"

pathAppTag :: ExtTag
pathAppTag = ExtTag "cub:path-app"

pathType :: Term -> Term -> Term -> Term
pathType a u v = ExtTerm pathTypeTag [a, u, v]

pathAbs :: Name -> Term -> Term
pathAbs i t = ExtTerm pathAbsTag [Lam i t]

pathApp :: Term -> Term -> Term
pathApp t r = ExtTerm pathAppTag [t, r]

vPathType :: Val -> Val -> Val -> Val
vPathType a u v = VExt pathTypeTag [a, u, v]

pathExtensions :: [TheoryExtension]
pathExtensions = [pathTypeExtension, pathAbsExtension, pathAppExtension]

registerPathExtensions :: IO ()
registerPathExtensions = mapM_ registerExtension pathExtensions

pathTypeExtension :: TheoryExtension
pathTypeExtension =
  TheoryExtension
    { extTag = pathTypeTag
    , extCheck = checkPathType
    , extInfer = inferPathType
    , extEval = evalPathTypeVal
    , extConv = convPathType
    , extQuote = quotePathType
    , extCtxOp = cubCtxOp
    , extPretty = \_ args -> case args of [a, u, v] -> pretty ("PathP" :: Text) <+> a <+> u <+> v; _ -> pretty ("PathP" :: Text)
    }

pathAbsExtension :: TheoryExtension
pathAbsExtension =
  TheoryExtension
    { extTag = pathAbsTag
    , extCheck = checkPathAbs
    , extInfer = inferPathAbs
    , extEval = evalPathAbs
    , extConv = convPathAbs
    , extQuote = quotePathAbs
    , extCtxOp = cubCtxOp
    , extPretty = \_ _ -> pretty ("path-abs" :: Text)
    }

pathAppExtension :: TheoryExtension
pathAppExtension =
  TheoryExtension
    { extTag = pathAppTag
    , extCheck = checkPathApp
    , extInfer = inferPathApp
    , extEval = evalPathApp
    , extConv = convPathApp
    , extQuote = quotePathApp
    , extCtxOp = cubCtxOp
    , extPretty = \_ args -> case args of [t, r] -> t <+> pretty ("@" :: Text) <+> r; _ -> pretty ("path-app" :: Text)
    }

pathFamily :: Term -> TC (Name, Term)
pathFamily = \case
  Lam i body -> pure (i, body)
  t -> throwError (InternalError ("PathP family must be lambda, got " <> pack (show t)))

endpointVal :: Env -> Name -> Term -> IExpr -> Val
endpointVal env _ body ie =
  eval (cubEndpointVal ie : env) body
  where
    cubEndpointVal I0 = vI0
    cubEndpointVal I1 = vI1
    cubEndpointVal _ = vI0

checkPathType :: ExtTag -> [Term] -> Val -> TC Term
checkPathType _ [a, u, v] ty = do
  (i, body) <- pathFamily a
  ctx <- getCtx
  let env = ctxEnv ctx
      uTy = endpointVal env i body I0
      vTy = endpointVal env i body I1
  u' <- check u uTy
  v' <- check v vTy
  let aVal = eval env (Lam i body)
      pathTyVal = vPathType aVal (eval env u') (eval env v')
  case ty of
    VU _ -> pure (pathType (Lam i body) u' v')
    _ -> do
      unless (conv (ctxSize ctx) pathTyVal ty) $
        throwError
          TypeMismatch
            { expected = quote (ctxSize ctx) ty
            , got = pathType (Lam i body) u' v'
            , context = ctx
            }
      pure (pathType (Lam i body) u' v')
checkPathType tag args _ =
  throwError (ExtensionError tag ("PathP expects [A,u,v], got " <> pack (show (length args))))

inferPathType :: ExtTag -> [Term] -> TC (Term, Val)
inferPathType _ [a, u, v] = do
  (i, body) <- pathFamily a
  ctx <- getCtx
  let env = ctxEnv ctx
  u' <- check u (endpointVal env i body I0)
  v' <- check v (endpointVal env i body I1)
  let aVal = eval env (Lam i body)
      ty = vPathType aVal (eval env u') (eval env v')
  pure (pathType (Lam i body) u' v', ty)
inferPathType tag args =
  throwError (ExtensionError tag ("PathP expects [A,u,v], got " <> pack (show (length args))))

evalPathTypeVal :: ExtTag -> [Val] -> Val
evalPathTypeVal _ args = case args of
  [a, u, v] -> vPathType a u v
  _ -> VExt pathTypeTag args

convPathType :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convPathType n tag1 [a1, u1, v1] tag2 [a2, u2, v2]
  | tag1 == pathTypeTag && tag2 == pathTypeTag =
      conv n a1 a2 && conv n u1 u2 && conv n v1 v2
convPathType _ _ _ _ _ = False

quotePathType :: Lvl -> ExtTag -> [Term] -> Term
quotePathType _ _ [a, u, v] = pathType a u v
quotePathType _ tag args = ExtTerm tag args

checkPathAbs :: ExtTag -> [Term] -> Val -> TC Term
checkPathAbs _ [Lam i body] ty = do
  case ty of
    VExt tag [aVal, uVal, vVal] | tag == pathTypeTag -> do
      ctx0 <- getCtx
      case aVal of
        VLam (Closure (_, fam)) -> do
          let ctx1 = pushIntervalVar i ctx0
          body' <-
            local (const ctx1) $
              check body (instCl (Closure (ctxEnv ctx1, fam)) (VVar (ctxSize ctx0)))
          let left = eval (vI0 : ctxEnv ctx1) body'
              right = eval (vI1 : ctxEnv ctx1) body'
          unless (conv (ctxSize ctx0) left uVal) $
            throwError (InternalError "path-abs left endpoint mismatch")
          unless (conv (ctxSize ctx0) right vVal) $
            throwError (InternalError "path-abs right endpoint mismatch")
          pure (pathAbs i body')
        _ -> throwError (InternalError "PathP family must be a lambda")
    _ -> do
      ctx <- getCtx
      throwError (NotAType (quote (ctxSize ctx) ty))
checkPathAbs tag args _ =
  throwError (ExtensionError tag ("path-abs expects [Lam i t], got " <> pack (show (length args))))

inferPathAbs :: ExtTag -> [Term] -> TC (Term, Val)
inferPathAbs _ [Lam i body] = do
  ctx0 <- getCtx
  let ctx1 = pushIntervalVar i ctx0
  (body', tyI) <- local (const ctx1) (infer body)
  let aTerm = Lam i (quote (ctxSize ctx1) tyI)
      env1 = ctxEnv ctx1
      u = eval (vI0 : env1) body'
      v = eval (vI1 : env1) body'
      tm = pathAbs i body'
      ty = vPathType (eval (ctxEnv ctx0) aTerm) u v
  pure (tm, ty)
inferPathAbs tag args =
  throwError (ExtensionError tag ("path-abs expects [Lam i t], got " <> pack (show (length args))))

evalPathAbs :: ExtTag -> [Val] -> Val
evalPathAbs _ [VLam cl] = VExt pathAbsTag [VLam cl]
evalPathAbs tag args = VExt tag args

checkPathApp :: ExtTag -> [Term] -> Val -> TC Term
checkPathApp _ [t, r] ty = do
  ctx <- getCtx
  cc <- pure (getCubicalCtx ctx)
  _ <- case evalITerm (ccSubst cc) r of
    Just _ -> pure ()
    Nothing -> throwError (InternalError "path-app expects interval expression")
  (t', pathTy) <- infer t
  case pathTy of
    VExt tag [_, _, _] | tag == pathTypeTag -> do
      let resultVal = evalPathAppVal (eval (ctxEnv ctx) t') (eval (ctxEnv ctx) r)
      unless (conv (ctxSize ctx) resultVal ty) $
        throwError
          TypeMismatch
            { expected = quote (ctxSize ctx) ty
            , got = pathApp t' r
            , context = ctx
            }
      pure (pathApp t' r)
    _ -> throwError (InternalError "path-app expects a PathP")
checkPathApp tag args _ =
  throwError (ExtensionError tag ("path-app expects [t,r], got " <> pack (show (length args))))

inferPathApp :: ExtTag -> [Term] -> TC (Term, Val)
inferPathApp _ [t, r] = do
  ctx <- getCtx
  cc <- pure (getCubicalCtx ctx)
  ie <- case evalITerm (ccSubst cc) r of
    Just x -> pure x
    Nothing -> throwError (InternalError "path-app expects interval expression")
  (_, pathTy) <- infer t
  case pathTy of
    VExt tag [aVal, _, _] | tag == pathTypeTag -> do
      let ty = appAtI aVal ie
      pure (pathApp t r, ty)
    _ -> throwError (InternalError "path-app expects a PathP")
  where
    appAtI (VLam (Closure (e, body))) ie = eval (cubEndpointVal ie : e) body
    appAtI a _ = a
    cubEndpointVal I0 = vI0
    cubEndpointVal I1 = vI1
    cubEndpointVal _ = vI0
inferPathApp tag args =
  throwError (ExtensionError tag ("path-app expects [t,r], got " <> pack (show (length args))))

evalPathApp :: ExtTag -> [Val] -> Val
evalPathApp _ args = evalPathAppVal (headVal args) (intervalVal args)
  where
    headVal [h, _] = h
    headVal _ = VExt pathAppTag []
    intervalVal [_, r] = r
    intervalVal _ = vI0

evalPathAppVal :: Val -> Val -> Val
evalPathAppVal (VExt pathAbsTag' [VLam (Closure (env, body))]) rVal
  | pathAbsTag' == pathAbsTag =
      eval (cubIntervalVal rVal : env) body
evalPathAppVal f rVal = VExt pathAppTag [f, rVal]

cubIntervalVal :: Val -> Val
cubIntervalVal (VExt tag []) | tag == i0Tag = vI0
cubIntervalVal (VExt tag []) | tag == i1Tag = vI1
cubIntervalVal (VExt (ExtTag t) []) | "cub:ivar:" `T.isPrefixOf` t = vI0
cubIntervalVal _ = vI0

convPathApp :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convPathApp n tag1 [f1, r1] tag2 [f2, r2]
  | tag1 == pathAppTag && tag2 == pathAppTag =
      conv n (evalPathAppVal f1 r1) (evalPathAppVal f2 r2)
convPathApp _ _ _ _ _ = False

convPathAbs :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convPathAbs n tag1 [VLam c1] tag2 [VLam c2]
  | tag1 == pathAbsTag && tag2 == pathAbsTag =
      conv (Lvl (unLvl n + 1)) (instCl c1 vI0) (instCl c2 vI0)
      && conv (Lvl (unLvl n + 1)) (instCl c1 vI1) (instCl c2 vI1)
convPathAbs _ _ _ _ _ = False

quotePathAbs :: Lvl -> ExtTag -> [Term] -> Term
quotePathAbs _ _ [Lam i t] = pathAbs i t
quotePathAbs _ tag args = ExtTerm tag args

quotePathApp :: Lvl -> ExtTag -> [Term] -> Term
quotePathApp _ _ [t, r] = pathApp t r
quotePathApp _ tag args = ExtTerm tag args

isPathAbsVal :: Val -> Bool
isPathAbsVal (VExt tag [VLam _]) = tag == pathAbsTag
isPathAbsVal _ = False

pathAbsBodyVal :: Val -> Maybe (Closure Val)
pathAbsBodyVal (VExt tag [VLam cl]) | tag == pathAbsTag = Just cl
pathAbsBodyVal _ = Nothing
