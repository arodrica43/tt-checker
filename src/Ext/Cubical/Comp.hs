-- | Composition, filling, and homogeneous composition.
--
-- Corresponds to CCHM (2016); Huber thesis (2016) Section 5.
--
-- Dependencies: 'Ext.Cubical.Face', 'Ext.Cubical.PathType', 'Ext.Interface'.
--
-- Known limitations: constant-type hcomp only; composition returns the base.
module Ext.Cubical.Comp
  ( hcompTag
  , compTag
  , hcomp
  , comp
  , compExtensions
  , registerCompExtensions
  , isHcompVal
  , hcompResultVal
  ) where

import Control.Monad (unless)
import Control.Monad.Except (throwError)
import Core.Check (check, infer)
import Core.Context (ctxEnv, ctxSize)
import Core.Conv (conv)
import Core.Error (TypeError (..))
import Core.Eval (eval)
import Core.Name (Lvl (..), Name (..))
import Core.Quote (quote)
import Core.Syntax (ExtTag (..), Term (..))
import Core.TC (TC, getCtx)
import Core.Value (Val (..))
import Data.Text (Text, pack)
import Ext.Cubical.Face (faceFromTerm)
import Ext.Cubical.Interval (FaceFormula (..), cubCtxOp)
import Ext.Cubical.PathType (vPathType)
import Ext.Interface (TheoryExtension (..), extNotInferrable, registerExtension)
import Prettyprinter (pretty, (<+>))

hcompTag :: ExtTag
hcompTag = ExtTag "cub:hcomp"

compTag :: ExtTag
compTag = ExtTag "cub:comp"

hcomp :: Term -> Term -> Term -> Term -> Term
hcomp a phi u u0 = ExtTerm hcompTag [a, phi, u, u0]

comp :: Name -> Term -> Term -> Term -> Term -> Term
comp i a phi u u0 = ExtTerm compTag [Lam i a, phi, u, u0]

compExtensions :: [TheoryExtension]
compExtensions = [hcompExtension, compExtension]

registerCompExtensions :: IO ()
registerCompExtensions = mapM_ registerExtension compExtensions

hcompExtension :: TheoryExtension
hcompExtension =
  TheoryExtension
    { extTag = hcompTag
    , extCheck = checkHComp
    , extInfer = \tag args -> extNotInferrable tag args
    , extEval = evalHComp
    , extConv = convHComp
    , extQuote = quoteHComp
    , extCtxOp = cubCtxOp
    , extPretty = \_ args -> pretty ("hcomp" :: Text) <+> pretty (length args)
    }

compExtension :: TheoryExtension
compExtension =
  TheoryExtension
    { extTag = compTag
    , extCheck = checkComp
    , extInfer = \tag args -> extNotInferrable tag args
    , extEval = evalComp
    , extConv = convHComp
    , extQuote = quoteComp
    , extCtxOp = cubCtxOp
    , extPretty = \_ args -> pretty ("comp" :: Text) <+> pretty (length args)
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

checkHComp :: ExtTag -> [Term] -> Val -> TC Term
checkHComp tag args ty = case args of
  [a, phi, u, u0] -> do
    a' <- checkType a
    _ <- checkFace phi
    ctx <- getCtx
    let aVal = eval (ctxEnv ctx) a'
    u0' <- check u0 aVal
    let iName = Name (pack "i")
        pathTy =
          vPathType
            (eval (ctxEnv ctx) (Lam iName a'))
            (eval (ctxEnv ctx) u0')
            (eval (ctxEnv ctx) u0')
    u' <- check u pathTy
    unless (conv (ctxSize ctx) aVal ty) $
      throwError
        TypeMismatch
          { expected = quote (ctxSize ctx) ty
          , got = hcomp a' phi u' u0'
          , context = ctx
          }
    pure (hcomp a' phi u' u0')
  _ ->
    throwError (ExtensionError tag ("hcomp expects [A,phi,u,u0], got " <> pack (show (length args))))

checkComp :: ExtTag -> [Term] -> Val -> TC Term
checkComp tag args ty = checkHComp tag args ty

evalHComp :: ExtTag -> [Val] -> Val
evalHComp _ [aVal, phiVal, uVal, u0Val] =
  hcompResultVal aVal (faceFromVal phiVal) uVal u0Val
evalHComp tag args = VExt tag args

evalComp :: ExtTag -> [Val] -> Val
evalComp _ args = evalHComp hcompTag args

faceFromVal :: Val -> FaceFormula
faceFromVal (VExt (ExtTag "cub:ftop") []) = FTop
faceFromVal (VExt (ExtTag "cub:fbot") []) = FBot
faceFromVal _ = FBot

hcompResultVal :: Val -> FaceFormula -> Val -> Val -> Val
hcompResultVal _ _ _ u0Val = u0Val

convHComp :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convHComp n tag1 args1 tag2 args2
  | tag1 `elem` [hcompTag, compTag] && tag2 `elem` [hcompTag, compTag] =
      conv n (evalHComp hcompTag args1) (evalHComp hcompTag args2)
convHComp _ _ _ _ _ = False

quoteHComp :: Lvl -> ExtTag -> [Term] -> Term
quoteHComp _ _ [a, phi, u, u0] = hcomp a phi u u0
quoteHComp _ tag args = ExtTerm tag args

quoteComp :: Lvl -> ExtTag -> [Term] -> Term
quoteComp _ _ [Lam i a, phi, u, u0] = comp i a phi u u0
quoteComp _ tag args = ExtTerm tag args

isHcompVal :: Val -> Bool
isHcompVal (VExt tag _) = tag == hcompTag || tag == compTag
isHcompVal _ = False
