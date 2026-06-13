-- | Modal formation, introduction, elimination, and β rules.
--
-- Corresponds to Gratzer et al. (2020).
--
-- Dependencies: 'Ext.Modal.Syntax', 'Ext.Modal.Context', 'Ext.Interface'.
module Ext.Modal.Rules
  ( registerModalExtensions
  , modalExtensionsFor
  , getActiveModeTheory
  , withActiveModeTheory
  , clearActiveModeTheory
  ) where

import Control.Exception (bracket)
import Control.Monad (when)
import Control.Monad.Except (throwError)
import Control.Monad.Reader (local)
import Core.Check (check, infer)
import Core.Context (Ctx, ctxEnv, ctxSize, emptyCtx)
import Core.Conv (conv)
import Core.Error (TypeError (..))
import Core.Eval (eval, instCl)
import Core.Name (Ix (..), Lvl (..))
import Core.Quote (quote)
import Core.Syntax (ExtTag (..), Term (..))
import qualified Core.TC as TC
import Core.TC (TC, getCtx)
import Core.Univ (Level (..))
import Core.Value (Closure (..), Val (..))
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import qualified Data.Set as Set
import Data.Text (Text, pack)
import Ext.Interface
  ( CtxOperation (..)
  , TheoryExtension (..)
  , extNotInferrable
  , extOpaqueConv
  , extPassthroughEval
  , extPassthroughQuote
  , markLock
  , registerExtension
  , unmarkLock
  )
import Ext.Modal.Context
  ( extendModalVar
  , initModalCtx
  , popModalLock
  , pushModalLock
  , withRestrictedCtx
  )
import Ext.Modal.ModeTheory (ModeTheory (..), Modality (..), modalityNameText, validateModeTheory)
import Ext.Modal.Syntax
  ( isModIntro
  , isModType
  , modElim
  , modElimTag
  , modIntro
  , modIntroTag
  , modLockTag
  , modType
  , modTypeTag
  , vModIntro
  , vModType
  )
import Prettyprinter (Doc, pretty, (<+>))
import System.IO.Unsafe (unsafePerformIO)

{-# NOINLINE activeModeTheoryRef #-}
activeModeTheoryRef :: IORef (Maybe ModeTheory)
activeModeTheoryRef = unsafePerformIO (newIORef Nothing)

getActiveModeTheory :: TC ModeTheory
getActiveModeTheory =
  case unsafePerformIO (readIORef activeModeTheoryRef) of
    Just mt -> pure mt
    Nothing -> throwError (InternalError "modal mode theory not loaded")

withActiveModeTheory :: ModeTheory -> IO a -> IO a
withActiveModeTheory mt action =
  bracket
    (readIORef activeModeTheoryRef)
    (writeIORef activeModeTheoryRef)
    ( \_ -> do
        writeIORef activeModeTheoryRef (Just mt)
        action
    )

registerModalExtensions :: ModeTheory -> IO ()
registerModalExtensions mt = do
  case TC.runTC (validateModeTheory mt) (initModalCtx emptyCtx) of
    Left err -> error ("registerModalExtensions: " <> show err)
    Right () -> pure ()
  writeIORef activeModeTheoryRef (Just mt)
  mapM_ registerExtension (modalExtensionsFor mt)

clearActiveModeTheory :: IO ()
clearActiveModeTheory = writeIORef activeModeTheoryRef Nothing

modalExtensionsFor :: ModeTheory -> [TheoryExtension]
modalExtensionsFor mt =
  concat
    [ [ modalTypeExtension mt mu
      , modalIntroExtension mt mu
      , modalElimExtension mt mu
      , modalLockExtension mt mu
      ]
    | mu <- Set.toList (modalities mt)
    ]

modalTypeExtension :: ModeTheory -> Modality -> TheoryExtension
modalTypeExtension mt mu =
  TheoryExtension
    { extTag = modTypeTag mu
    , extCheck = checkModType mu mt
    , extInfer = inferModType mu mt
    , extEval = \_ args -> case args of [a] -> vModType mu a; _ -> VExt (modTypeTag mu) args
    , extConv = convModType mu
    , extQuote = quoteModType mu
    , extCtxOp = const (pure . id)
    , extPretty = prettyModType mu
    }

modalIntroExtension :: ModeTheory -> Modality -> TheoryExtension
modalIntroExtension mt mu =
  TheoryExtension
    { extTag = modIntroTag mu
    , extCheck = checkModIntro mu mt
    , extInfer = inferModIntro mu
    , extEval = \_ args -> case args of [t] -> vModIntro mu t; _ -> VExt (modIntroTag mu) args
    , extConv = convModIntro mu
    , extQuote = quoteModIntro mu
    , extCtxOp = const (pure . id)
    , extPretty = prettyModIntro mu
    }

modalElimExtension :: ModeTheory -> Modality -> TheoryExtension
modalElimExtension mt mu =
  TheoryExtension
    { extTag = modElimTag mu
    , extCheck = checkModElim mu mt
    , extInfer = const (extNotInferrable (modElimTag mu))
    , extEval = evalModElim mu
    , extConv = convModElim mu
    , extQuote = quoteModElim mu
    , extCtxOp = const (pure . id)
    , extPretty = prettyModElim mu
    }

modalLockExtension :: ModeTheory -> Modality -> TheoryExtension
modalLockExtension _ mu =
  TheoryExtension
    { extTag = modLockTag mu
    , extCheck = \tag _ _ -> throwError (ExtensionError tag "lock tag is not a term")
    , extInfer = extNotInferrable
    , extEval = extPassthroughEval
    , extConv = extOpaqueConv
    , extQuote = extPassthroughQuote
    , extCtxOp = lockCtxOp mu
    , extPretty = \_ _ -> pretty ("lock" :: Text) <+> pretty (modalityNameText mu)
    }

lockCtxOp :: Modality -> CtxOperation -> Ctx -> TC Ctx
lockCtxOp mu op ctx = case op of
  PushLock tag | tag == modLockTag mu ->
    pure (markLock tag (pushModalLock mu ctx))
  PopLock tag | tag == modLockTag mu -> do
    ctx' <- popModalLock (unmarkLock tag ctx)
    pure ctx'
  _ -> pure ctx

checkModType :: Modality -> ModeTheory -> ExtTag -> [Term] -> Val -> TC Term
checkModType mu mt _ [a] ty = do
  _ <- expectModTypeVal mu ty
  a' <- withRestrictedCtx mt mu (check a (VU LZero))
  pure (modType mu a')
checkModType _ _ tag args _ =
  throwError (ExtensionError tag ("modal type expects 1 argument, got " <> pack (show (length args))))

inferModType :: Modality -> ModeTheory -> ExtTag -> [Term] -> TC (Term, Val)
inferModType mu mt _ [a] = do
  a' <- withRestrictedCtx mt mu (check a (VU LZero))
  ctx <- getCtx
  let aVal = eval (ctxEnv ctx) a'
  pure (modType mu a', vModType mu aVal)
inferModType _ _ tag args =
  throwError (ExtensionError tag ("modal type expects 1 argument, got " <> pack (show (length args))))

checkModIntro :: Modality -> ModeTheory -> ExtTag -> [Term] -> Val -> TC Term
checkModIntro mu _ _ [t] ty = do
  aVal <- expectModTypeVal mu ty
  t' <- withModalLock mu (check t aVal)
  pure (modIntro mu t')
checkModIntro _ _ tag args _ =
  throwError (ExtensionError tag ("modal intro expects 1 argument, got " <> pack (show (length args))))

inferModIntro :: Modality -> ExtTag -> [Term] -> TC (Term, Val)
inferModIntro mu _ [t] = do
  (t', aVal) <- withModalLock mu (evalInfer t)
  pure (modIntro mu t', vModIntro mu aVal)
inferModIntro _ tag args =
  throwError (ExtensionError tag ("modal intro expects 1 argument, got " <> pack (show (length args))))

checkModElim :: Modality -> ModeTheory -> ExtTag -> [Term] -> Val -> TC Term
checkModElim mu mt _ [s, Lam xName u] ty = do
  (s', aVal) <- inferModIntroSource mu s
  when (occursModalVar u) $
    throwError (InternalError "modal elimination: body depends on modal variable")
  u' <-
    withModalLock mu $
      local (\ctx -> extendModalVar mt ctx xName mu aVal) (check u (elimBodyType u aVal ty))
  pure (modElim mu s' xName u')
checkModElim _ _ tag args _ =
  throwError
    ( ExtensionError
        tag
        ( "modal elim expects [s, Lam x u], got "
            <> pack (show (length args))
            <> " arguments"
        )
    )

inferModIntroSource :: Modality -> Term -> TC (Term, Val)
inferModIntroSource mu s = do
  (s', v) <- infer s
  case isModType mu v of
    Just aVal -> pure (s', aVal)
    Nothing -> do
      ctx <- getCtx
      throwError (NotAType (quote (ctxSize ctx) v))

withModalLock :: Modality -> TC a -> TC a
withModalLock mu action = do
  ctx0 <- getCtx
  let ctx1 = markLock (modLockTag mu) (pushModalLock mu ctx0)
  local (const ctx1) action

evalInfer :: Term -> TC (Term, Val)
evalInfer t = do
  (t', _) <- infer t
  ctx <- getCtx
  pure (t', eval (ctxEnv ctx) t')

-- | Type used to check the body of a modal elimination.
elimBodyType :: Term -> Val -> Val -> Val
elimBodyType (Var (Ix 0)) aVal _ = aVal
elimBodyType _ _ ty = ty

expectModTypeVal :: Modality -> Val -> TC Val
expectModTypeVal mu (VExt tag [a])
  | tag == modTypeTag mu = pure a
expectModTypeVal mu ty = do
  ctx <- getCtx
  throwError
    ( InternalError
        ( "expected modal type ⟨·⟩_"
            <> modalityNameText mu
            <> ", got "
            <> pack (show (quote (ctxSize ctx) ty))
        )
    )

occursModalVar :: Term -> Bool
occursModalVar = \case
  Var (Ix 0) -> False
  Var _ -> False
  App f x -> occursModalVar f || occursModalVar x
  Lam _ _ -> False
  Pi _ a b -> occursModalVar a || occursModalVar b
  Pair a b -> occursModalVar a || occursModalVar b
  Fst t -> occursModalVar t
  Snd t -> occursModalVar t
  Id a u v -> occursModalVar a || occursModalVar u || occursModalVar v
  Refl t -> occursModalVar t
  J a u p r v w ->
    occursModalVar a
      || occursModalVar u
      || occursModalVar p
      || occursModalVar r
      || occursModalVar v
      || occursModalVar w
  Succ t -> occursModalVar t
  NatElim p z s n ->
    occursModalVar p
      || occursModalVar z
      || occursModalVar s
      || occursModalVar n
  EmptyElim p t -> occursModalVar p || occursModalVar t
  Ann t a -> occursModalVar t || occursModalVar a
  ExtTerm _ args -> any occursModalVar args
  _ -> False

evalModElim :: Modality -> ExtTag -> [Val] -> Val
evalModElim mu _ [s, VLam cl] =
  case isModIntro mu s of
    Just t -> instCl cl t
    Nothing -> VExt (modElimTag mu) [s, VLam cl]
evalModElim _ tag args = VExt tag args

convModType :: Modality -> Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convModType mu n tag1 [a1] tag2 [a2]
  | tag1 == modTypeTag mu && tag2 == modTypeTag mu = conv n a1 a2
convModType _ _ _ _ _ _ = False

convModIntro :: Modality -> Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convModIntro mu n tag1 [t1] tag2 [t2]
  | tag1 == modIntroTag mu && tag2 == modIntroTag mu = conv n t1 t2
convModIntro _ _ _ _ _ _ = False

convModElim :: Modality -> Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convModElim mu n tag1 args1 tag2 args2
  | tag1 == modElimTag mu && tag2 == modElimTag mu =
      case (args1, args2) of
        ([s1, VLam cl1], [s2, VLam cl2]) ->
          convElimBody mu n s1 cl1 s2 cl2
            || extOpaqueConv n tag1 args1 tag2 args2
        _ -> extOpaqueConv n tag1 args1 tag2 args2
convModElim _ n tag1 args1 tag2 args2 = extOpaqueConv n tag1 args1 tag2 args2

convElimBody :: Modality -> Lvl -> Val -> Closure Val -> Val -> Closure Val -> Bool
convElimBody mu n s1 cl1 s2 cl2 =
  case (isModIntro mu s1, isModIntro mu s2) of
    (Just t1, Just t2)
      | conv n t1 t2 -> conv n (instCl cl1 t1) (instCl cl2 t2)
    _ -> False

quoteModType :: Modality -> Lvl -> ExtTag -> [Term] -> Term
quoteModType mu _ _ [a] = modType mu a
quoteModType _ _ tag args = ExtTerm tag args

quoteModIntro :: Modality -> Lvl -> ExtTag -> [Term] -> Term
quoteModIntro mu _ _ [t] = modIntro mu t
quoteModIntro _ _ tag args = ExtTerm tag args

quoteModElim :: Modality -> Lvl -> ExtTag -> [Term] -> Term
quoteModElim _ _ tag args = ExtTerm tag args

prettyModType :: Modality -> ExtTag -> [Doc ann] -> Doc ann
prettyModType mu _ [a] =
  pretty ("⟨" :: Text) <> a <> pretty ("⟩_" :: Text) <> pretty (modalityNameText mu)
prettyModType _ _ docs = pretty ("⟨…⟩" :: Text) <+> pretty (length docs)

prettyModIntro :: Modality -> ExtTag -> [Doc ann] -> Doc ann
prettyModIntro mu _ [t] =
  pretty ("mod_" :: Text)
    <> pretty (modalityNameText mu)
    <> pretty ("(" :: Text)
    <> t
    <> pretty (")" :: Text)
prettyModIntro _ _ docs = pretty ("mod_" :: Text) <> pretty (length docs)

prettyModElim :: Modality -> ExtTag -> [Doc ann] -> Doc ann
prettyModElim mu _ docs =
  pretty ("let mod_" :: Text)
    <> pretty (modalityNameText mu)
    <> pretty ("(…) in …" :: Text)
    <> pretty ("[" <> pack (show (length docs)) <> "]" :: Text)
