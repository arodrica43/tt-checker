-- | Higher inductive types: syntax, elimination, and coherence checking.
--
-- Corresponds to HoTT Book Chapter 6.
--
-- Dependencies: 'Ext.Interface', 'Core.Syntax', 'Core.Check'.
module Ext.HoTT.HITs
  ( HITDecl (..)
  , HITPathCtor (..)
  , hitTypeTag
  , hitCtorTag
  , hitPathTag
  , hitElimTag
  , hitTypeTerm
  , hitCtorTerm
  , hitPathTerm
  , hitElimTerm
  , vHitType
  , checkHIT
  , registerHIT
  , hitEliminatorType
  , hitExtensionsFor
  , lookupHIT
  , registeredHITs
  ) where

import Control.Monad (unless)
import Control.Monad.Except (throwError)
import Data.Functor (void)
import Core.Check (check, infer)
import Core.Context (ctxEnv, ctxSize, emptyCtx)
import Core.Conv (conv)
import Core.Error (TypeError (..))
import Core.Eval (eval, vApp)
import Core.Name (Lvl (..), Name (..))
import Core.Quote (quote)
import Core.Syntax (ExtTag (..), Term (..))
import qualified Core.TC as TC
import Core.TC (TC, getCtx)
import Core.Univ (Level (..))
import Core.Value (Closure (..), Val (..))
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Text (Text, pack)
import Ext.Interface
  ( TheoryExtension (..)
  , extNotInferrable
  , extOpaqueConv
  , registerExtension
  )
import Prettyprinter (pretty, (<+>))
import System.IO.Unsafe (unsafePerformIO)

data HITPathCtor = HITPathCtor
  { pathName :: !Name
  , pathLeft :: !Term
  , pathRight :: !Term
  , pathType :: !Term
  }
  deriving Show

data HITDecl = HITDecl
  { hitName :: !Text
  , hitParams :: ![(Name, Term)]
  , hitPointCtors :: ![(Name, Term)]
  , hitPathCtors :: ![HITPathCtor]
  , hitElimName :: !Name
  }
  deriving Show

{-# NOINLINE hitRegistry #-}
hitRegistry :: IORef (Map Text HITDecl)
hitRegistry = unsafePerformIO (newIORef Map.empty)

lookupHIT :: Text -> Maybe HITDecl
lookupHIT name = unsafePerformIO (Map.lookup name <$> readIORef hitRegistry)

registeredHITs :: IO [HITDecl]
registeredHITs = Map.elems <$> readIORef hitRegistry

hitTypeTag :: Text -> ExtTag
hitTypeTag n = ExtTag (pack "hott:hit:" <> n <> pack ":type")

hitCtorTag :: Text -> Name -> ExtTag
hitCtorTag n (Name c) = ExtTag (pack "hott:hit:" <> n <> pack ":ctor:" <> c)

hitPathTag :: Text -> Name -> ExtTag
hitPathTag n (Name c) = ExtTag (pack "hott:hit:" <> n <> pack ":path:" <> c)

hitElimTag :: Text -> ExtTag
hitElimTag n = ExtTag (pack "hott:hit:" <> n <> pack ":elim")

hitTypeTerm :: HITDecl -> Term
hitTypeTerm decl = ExtTerm (hitTypeTag (hitName decl)) (map snd (hitParams decl))

hitCtorTerm :: HITDecl -> Name -> Term
hitCtorTerm decl ctor = ExtTerm (hitCtorTag (hitName decl) ctor) (map snd (hitParams decl))

hitPathTerm :: HITDecl -> Name -> Term
hitPathTerm decl path = ExtTerm (hitPathTag (hitName decl) path) (map snd (hitParams decl))

hitElimTerm :: HITDecl -> [Term] -> Term
hitElimTerm decl args = ExtTerm (hitElimTag (hitName decl)) args

vHitType :: HITDecl -> [Val] -> Val
vHitType decl ps = VExt (hitTypeTag (hitName decl)) ps

checkHIT :: HITDecl -> TC ()
checkHIT decl = do
  mapM_ (checkType . snd) (hitParams decl)
  hitTy <- evalHitType decl
  mapM_ (checkPointCtor hitTy decl) (hitPointCtors decl)
  mapM_ (checkPathCtor hitTy decl) (hitPathCtors decl)
  void (hitEliminatorType decl)

checkType :: Term -> TC Term
checkType t = do
  (t', v) <- infer t
  case v of
    VU _ -> pure t'
    _ -> do
      ctx <- getCtx
      throwError (NotAType (quote (ctxSize ctx) v))

evalHitType :: HITDecl -> TC Val
evalHitType decl = do
  ctx <- getCtx
  pure (eval (ctxEnv ctx) (hitTypeTerm decl))

evalInCtx :: Term -> TC Val
evalInCtx t = do
  ctx <- getCtx
  pure (eval (ctxEnv ctx) t)

checkPointCtor :: Val -> HITDecl -> (Name, Term) -> TC ()
checkPointCtor hitTy decl (ctor, ty) = do
  v <- evalInCtx ty
  ctx <- getCtx
  unless (conv (ctxSize ctx) v hitTy) $
    throwError (InternalError (pack (show ctor) <> " is not a point of " <> hitName decl))

checkPathCtor :: Val -> HITDecl -> HITPathCtor -> TC ()
checkPathCtor hitTy decl pc = do
  v <- evalInCtx (pathType pc)
  unless (isPathOverHit v hitTy) $
    throwError (InternalError ("path " <> pack (show (pathName pc)) <> " is not over " <> hitName decl))

isPathOverHit :: Val -> Val -> Bool
isPathOverHit (VId a _ _) hitTy = conv (Lvl 0) a hitTy
isPathOverHit _ _ = False

registerHIT :: HITDecl -> IO ()
registerHIT decl = do
  mapM_ registerExtension (hitExtensionsFor decl)
  case TC.runTC (checkHIT decl) emptyCtx of
    Left err -> error ("registerHIT: " <> show err)
    Right () ->
      readIORef hitRegistry >>= \m -> writeIORef hitRegistry (Map.insert (hitName decl) decl m)

hitExtensionsFor :: HITDecl -> [TheoryExtension]
hitExtensionsFor decl =
  hitTypeExtension decl
    : map (hitCtorExtension decl) (hitPointCtors decl)
      ++ map (hitPathExtension decl) (hitPathCtors decl)
      ++ [hitElimExtension decl]

hitTypeExtension :: HITDecl -> TheoryExtension
hitTypeExtension decl =
  let tag = hitTypeTag (hitName decl)
   in TheoryExtension
        { extTag = tag
        , extCheck = checkHitType decl
        , extInfer = inferHitType decl
        , extEval = \_ ps -> vHitType decl ps
        , extConv = convHitType decl
        , extQuote = \_ _ _ -> hitTypeTerm decl
        , extCtxOp = const (pure . id)
        , extPretty = \_ ps -> pretty ("HIT" :: Text) <+> pretty (hitName decl) <+> pretty (length ps)
        }

checkHitType :: HITDecl -> ExtTag -> [Term] -> Val -> TC Term
checkHitType decl _ ps ty = do
  unless (length ps == length (hitParams decl)) $
    throwError (InternalError "HIT type parameter mismatch")
  mapM_ checkType ps
  hitTy <- evalHitType decl
  ctx <- getCtx
  unless (conv (ctxSize ctx) ty hitTy) $
    throwError
      TypeMismatch
        { expected = quote (ctxSize ctx) ty
        , got = hitTypeTerm decl
        , context = ctx
        }
  pure (hitTypeTerm decl)

inferHitType :: HITDecl -> ExtTag -> [Term] -> TC (Term, Val)
inferHitType decl _ ps = do
  unless (length ps == length (hitParams decl)) $
    throwError (InternalError "HIT type parameter mismatch")
  mapM_ checkType ps
  hitTy <- evalHitType decl
  pure (hitTypeTerm decl, hitTy)

convHitType :: HITDecl -> Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convHitType decl n tag1 ps1 tag2 ps2
  | tag1 == hitTypeTag (hitName decl) && tag2 == hitTypeTag (hitName decl) =
      length ps1 == length ps2 && and (zipWith (conv n) ps1 ps2)
convHitType _ _ _ _ _ _ = False

hitCtorExtension :: HITDecl -> (Name, Term) -> TheoryExtension
hitCtorExtension decl (ctor, _) =
  let tag = hitCtorTag (hitName decl) ctor
   in TheoryExtension
        { extTag = tag
        , extCheck = checkHitCtor decl ctor
        , extInfer = inferHitCtor decl ctor
        , extEval = \_ ps -> VExt tag ps
        , extConv = convHitCtor tag
        , extQuote = \_ _ _ -> hitCtorTerm decl ctor
        , extCtxOp = const (pure . id)
        , extPretty = \_ _ -> pretty (show ctor)
        }

checkHitCtor :: HITDecl -> Name -> ExtTag -> [Term] -> Val -> TC Term
checkHitCtor decl ctor _ ps ty = do
  unless (length ps == length (hitParams decl)) $
    throwError (InternalError "HIT ctor parameter mismatch")
  mapM_ checkType ps
  hitTy <- evalHitType decl
  ctx <- getCtx
  unless (conv (ctxSize ctx) ty hitTy) $
    throwError
      TypeMismatch
        { expected = quote (ctxSize ctx) ty
        , got = hitCtorTerm decl ctor
        , context = ctx
        }
  pure (hitCtorTerm decl ctor)

inferHitCtor :: HITDecl -> Name -> ExtTag -> [Term] -> TC (Term, Val)
inferHitCtor decl ctor _ ps = do
  mapM_ checkType ps
  hitTy <- evalHitType decl
  pure (hitCtorTerm decl ctor, hitTy)

convHitCtor :: ExtTag -> Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convHitCtor tag n tag1 ps1 tag2 ps2
  | tag1 == tag && tag2 == tag = length ps1 == length ps2 && and (zipWith (conv n) ps1 ps2)
convHitCtor _ _ _ _ _ _ = False

hitPathExtension :: HITDecl -> HITPathCtor -> TheoryExtension
hitPathExtension decl pc =
  let tag = hitPathTag (hitName decl) (pathName pc)
   in TheoryExtension
        { extTag = tag
        , extCheck = checkHitPath decl pc
        , extInfer = inferHitPath decl pc
        , extEval = \_ ps -> VExt tag ps
        , extConv = extOpaqueConv
        , extQuote = \_ _ _ -> hitPathTerm decl (pathName pc)
        , extCtxOp = const (pure . id)
        , extPretty = \_ _ -> pretty (show (pathName pc))
        }

checkHitPath :: HITDecl -> HITPathCtor -> ExtTag -> [Term] -> Val -> TC Term
checkHitPath decl pc _ ps ty = do
  unless (length ps == length (hitParams decl)) $
    throwError (InternalError "HIT path parameter mismatch")
  mapM_ checkType ps
  pathTy <- evalInCtx (pathType pc)
  ctx <- getCtx
  unless (conv (ctxSize ctx) pathTy ty) $
    throwError
      TypeMismatch
        { expected = quote (ctxSize ctx) ty
        , got = hitPathTerm decl (pathName pc)
        , context = ctx
        }
  pure (hitPathTerm decl (pathName pc))

inferHitPath :: HITDecl -> HITPathCtor -> ExtTag -> [Term] -> TC (Term, Val)
inferHitPath decl pc _ ps = do
  mapM_ checkType ps
  pathTy <- evalInCtx (pathType pc)
  pure (hitPathTerm decl (pathName pc), pathTy)

hitElimExtension :: HITDecl -> TheoryExtension
hitElimExtension decl =
  let tag = hitElimTag (hitName decl)
   in TheoryExtension
        { extTag = tag
        , extCheck = \_ args ty -> checkHitElimBody decl args ty
        , extInfer = const (extNotInferrable tag)
        , extEval = \_ args -> evalHitElimBody decl args
        , extConv = extOpaqueConv
        , extQuote = \_ _ args -> hitElimTerm decl args
        , extCtxOp = const (pure . id)
        , extPretty = \_ args -> pretty ("rec" :: Text) <+> pretty (length args)
        }

hitEliminatorType :: HITDecl -> TC Val
hitEliminatorType decl = do
  hitTy <- evalHitType decl
  let motiveTy = VPi hitTy (Closure ([], U LZero))
  pure (VPi motiveTy (Closure ([], U LZero)))

basePointVal :: HITDecl -> TC Val
basePointVal decl =
  case hitPointCtors decl of
    ((ctor, _) : _) -> evalInCtx (hitCtorTerm decl ctor)
    [] -> evalHitType decl

checkHitElimBody :: HITDecl -> [Term] -> Val -> TC Term
checkHitElimBody decl args ty
  | not (null (hitPathCtors decl)) = checkHitElim4 decl args ty
  | otherwise = checkHitElim3 decl args ty

checkHitElim4 :: HITDecl -> [Term] -> Val -> TC Term
checkHitElim4 decl [p, pbase, ploop, s] ty = do
  hitTy <- evalHitType decl
  base <- basePointVal decl
  p' <- check p (VPi hitTy (Closure ([], U LZero)))
  ctx <- getCtx
  let pVal = eval (ctxEnv ctx) p'
      pbaseTy = vApp pVal base
  pbase' <- check pbase pbaseTy
  let pbaseVal = eval (ctxEnv ctx) pbase'
      ploopTy = VId pbaseTy pbaseVal pbaseVal
  ploop' <- check ploop ploopTy
  s' <- check s hitTy
  let resultTy = vApp pVal (eval (ctxEnv ctx) s')
  unless (conv (ctxSize ctx) resultTy ty) $
    throwError
      TypeMismatch
        { expected = quote (ctxSize ctx) ty
        , got = hitElimTerm decl [p', pbase', ploop', s']
        , context = ctx
        }
  pure (hitElimTerm decl [p', pbase', ploop', s'])
checkHitElim4 _ args _ =
  throwError (InternalError ("HIT elim expects 4 arguments, got " <> pack (show (length args))))

checkHitElim3 :: HITDecl -> [Term] -> Val -> TC Term
checkHitElim3 decl [p, pbase, s] ty = do
  hitTy <- evalHitType decl
  base <- basePointVal decl
  p' <- check p (VPi hitTy (Closure ([], U LZero)))
  ctx <- getCtx
  let pVal = eval (ctxEnv ctx) p'
      pbaseTy = vApp pVal base
  pbase' <- check pbase pbaseTy
  s' <- check s hitTy
  let resultTy = vApp pVal (eval (ctxEnv ctx) s')
  unless (conv (ctxSize ctx) resultTy ty) $
    throwError
      TypeMismatch
        { expected = quote (ctxSize ctx) ty
        , got = hitElimTerm decl [p', pbase', s']
        , context = ctx
        }
  pure (hitElimTerm decl [p', pbase', s'])
checkHitElim3 _ args _ =
  throwError (InternalError ("HIT elim expects 3 arguments, got " <> pack (show (length args))))

evalHitElimBody :: HITDecl -> [Val] -> Val
evalHitElimBody decl args =
  case args of
    [p, pbase, _, s] | not (null (hitPathCtors decl)) ->
      vApp (vApp p pbase) s
    [p, pbase, s] ->
      vApp (vApp p pbase) s
    _ -> VExt (hitElimTag (hitName decl)) args
