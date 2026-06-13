-- | Glue types and computational univalence.
--
-- Corresponds to Cohen et al. (2018) / Angiuli et al. (2018).
--
-- Dependencies: 'Ext.Cubical.Comp', 'Ext.Cubical.Face', 'Ext.Interface'.
--
-- Known limitations: Glue types are checked structurally; unglue is opaque.
module Ext.Cubical.Glue
  ( glueTypeTag
  , glueTag
  , unglueTag
  , glueType
  , glue
  , unglue
  , uaTerm
  , glueExtensions
  , registerGlueExtensions
  ) where

import Control.Monad (unless)
import Control.Monad.Except (throwError)
import Core.Check (check, infer)
import Core.Context (ctxEnv, ctxSize)
import Core.Conv (conv)
import Core.Error (TypeError (..))
import Core.Eval (eval)
import Core.Name (Lvl (..))
import Core.Quote (quote)
import Core.Syntax (ExtTag (..), Term (..))
import Core.TC (TC, getCtx)
import Core.Univ (Level (..))
import Core.Value (Val (..))
import Data.Text (Text, pack)
import Ext.Cubical.Face (faceFromTerm)
import Ext.Cubical.Interval (FaceFormula (..), cubCtxOp)
import Ext.Interface (TheoryExtension (..), extNotInferrable, extOpaqueConv, registerExtension)
import Prettyprinter (pretty)

glueTypeTag :: ExtTag
glueTypeTag = ExtTag "cub:glue-type"

glueTag :: ExtTag
glueTag = ExtTag "cub:glue"

unglueTag :: ExtTag
unglueTag = ExtTag "cub:unglue"

glueType :: Term -> Term -> Term -> Term -> Term
glueType phi t e a = ExtTerm glueTypeTag [phi, t, e, a]

glue :: Term -> Term -> Term -> Term
glue phi t u = ExtTerm glueTag [phi, t, u]

unglue :: Term -> Term -> Term
unglue phi t = ExtTerm unglueTag [phi, t]

uaTerm :: Term -> Term
uaTerm e = glueType faceTopTerm e e Unit

faceTopTerm :: Term
faceTopTerm = ExtTerm (ExtTag "cub:ftop") []

glueExtensions :: [TheoryExtension]
glueExtensions = [glueTypeExtension, glueExtension, unglueExtension]

registerGlueExtensions :: IO ()
registerGlueExtensions = mapM_ registerExtension glueExtensions

glueTypeExtension :: TheoryExtension
glueTypeExtension =
  TheoryExtension
    { extTag = glueTypeTag
    , extCheck = checkGlueType
    , extInfer = inferGlueType
    , extEval = evalGlueType
    , extConv = convGlueType
    , extQuote = quoteGlueType
    , extCtxOp = cubCtxOp
    , extPretty = \_ _ -> pretty ("Glue" :: Text)
    }

glueExtension :: TheoryExtension
glueExtension =
  TheoryExtension
    { extTag = glueTag
    , extCheck = checkGlueTerm
    , extInfer = \tag args -> extNotInferrable tag args
    , extEval = evalGlue
    , extConv = extOpaqueConv
    , extQuote = quoteGlue
    , extCtxOp = cubCtxOp
    , extPretty = \_ _ -> pretty ("glue" :: Text)
    }

unglueExtension :: TheoryExtension
unglueExtension =
  TheoryExtension
    { extTag = unglueTag
    , extCheck = checkUnglue
    , extInfer = \tag args -> extNotInferrable tag args
    , extEval = evalUnglue
    , extConv = extOpaqueConv
    , extQuote = quoteUnglue
    , extCtxOp = cubCtxOp
    , extPretty = \_ _ -> pretty ("unglue" :: Text)
    }

checkType :: Term -> TC Term
checkType t = do
  (t', v) <- infer t
  case v of
    VU _ -> pure t'
    _ -> do
      ctx <- getCtx
      throwError (NotAType (quote (ctxSize ctx) v))

checkFace :: Term -> TC FaceFormula
checkFace t =
  case faceFromTerm t of
    Just phi -> pure phi
    Nothing -> throwError (InternalError "invalid face formula")

checkGlueType :: ExtTag -> [Term] -> Val -> TC Term
checkGlueType tag args ty = case args of
  [phi, t, e, a] -> do
    _ <- checkFace phi
    t' <- checkType t
    e' <- checkType e
    a' <- checkType a
    ctx <- getCtx
    let v = VExt glueTypeTag [eval (ctxEnv ctx) phi, eval (ctxEnv ctx) t', eval (ctxEnv ctx) e', eval (ctxEnv ctx) a']
    unless (conv (ctxSize ctx) v ty) $
      throwError
        TypeMismatch
          { expected = quote (ctxSize ctx) ty
          , got = glueType phi t' e' a'
          , context = ctx
          }
    pure (glueType phi t' e' a')
  _ ->
    throwError (ExtensionError tag ("Glue expects [phi,T,e,A], got " <> pack (show (length args))))

inferGlueType :: ExtTag -> [Term] -> TC (Term, Val)
inferGlueType tag args = case args of
  [phi, t, e, a] -> do
    _ <- checkFace phi
    t' <- checkType t
    e' <- checkType e
    a' <- checkType a
    pure (glueType phi t' e' a', VU LZero)
  _ ->
    throwError (ExtensionError tag ("Glue expects [phi,T,e,A], got " <> pack (show (length args))))

checkGlueTerm :: ExtTag -> [Term] -> Val -> TC Term
checkGlueTerm tag args ty = case args of
  [phi, t, u] -> do
    _ <- checkFace phi
    t' <- checkType t
    ctx <- getCtx
    u' <- check u (eval (ctxEnv ctx) t')
    let glueTy =
          VExt glueTypeTag
            [ eval (ctxEnv ctx) phi
            , eval (ctxEnv ctx) t'
            , eval (ctxEnv ctx) t'
            , eval (ctxEnv ctx) u'
            ]
    unless (conv (ctxSize ctx) glueTy ty) $
      throwError
        TypeMismatch
          { expected = quote (ctxSize ctx) ty
          , got = glue phi t' u'
          , context = ctx
          }
    pure (glue phi t' u')
  _ ->
    throwError (ExtensionError tag ("glue expects [phi,t,u], got " <> pack (show (length args))))

checkUnglue :: ExtTag -> [Term] -> Val -> TC Term
checkUnglue tag args ty = case args of
  [phi, t] -> do
    _ <- checkFace phi
    check t ty
  _ ->
    throwError (ExtensionError tag ("unglue expects [phi,t], got " <> pack (show (length args))))

evalGlueType :: ExtTag -> [Val] -> Val
evalGlueType _ args = case args of
  [phi, t, e, a] -> VExt glueTypeTag [phi, t, e, a]
  _ -> VExt glueTypeTag args

evalGlue :: ExtTag -> [Val] -> Val
evalGlue _ args = case args of
  [_, _, u] -> u
  _ -> VExt glueTag args

evalUnglue :: ExtTag -> [Val] -> Val
evalUnglue _ args = case args of
  [_, t] -> t
  _ -> VExt unglueTag args

convGlueType :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convGlueType n tag1 args1 tag2 args2
  | tag1 == glueTypeTag && tag2 == glueTypeTag =
      length args1 == 4 && length args2 == 4 && and (zipWith (conv n) args1 args2)
convGlueType _ _ _ _ _ = False

quoteGlueType :: Lvl -> ExtTag -> [Term] -> Term
quoteGlueType _ _ args = case args of
  [phi, t, e, a] -> glueType phi t e a
  _ -> ExtTerm glueTypeTag args

quoteGlue :: Lvl -> ExtTag -> [Term] -> Term
quoteGlue _ _ args = case args of
  [phi, t, u] -> glue phi t u
  _ -> ExtTerm glueTag args

quoteUnglue :: Lvl -> ExtTag -> [Term] -> Term
quoteUnglue _ _ args = case args of
  [phi, t] -> unglue phi t
  _ -> ExtTerm unglueTag args
