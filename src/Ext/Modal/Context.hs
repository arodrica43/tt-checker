-- | Modal contexts with locks and modality-annotated variables.
--
-- Corresponds to Gratzer et al. (2020) Section 3.
--
-- Dependencies: 'Ext.Modal.ModeTheory', 'Core.Context', 'Core.Value'.
module Ext.Modal.Context
  ( ModalEntry (..)
  , ModalCtxSegment (..)
  , ModalCtx (..)
  , modalCtxKey
  , emptyModalCtx
  , getModalCtx
  , putModalCtx
  , initModalCtx
  , extendModalVar
  , pushModalLock
  , popModalLock
  , modalLookup
  , restrictCtx
  , restrictKernelCtx
  , withRestrictedCtx
  , varAccessible
  , identityModality
  , modalVarModality
  ) where

import Control.Monad.Except (throwError)
import Control.Monad.Reader (local)
import Core.Context
import Core.Error (TypeError (..))
import Core.Name (Ix (..), Lvl (..), Name, unIx)
import Core.Syntax (ExtTag (..))
import Core.TC (TC, getCtx)
import Core.Value (Val)
import Data.Dynamic (fromDynamic, toDyn)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (pack)
import Ext.Modal.ModeTheory (Mode (..), ModeTheory (..), Modality (..), modalityNameText)

modalCtxKey :: ExtTag
modalCtxKey = ExtTag "modal:ctx"

data ModalEntry = ModalEntry
  { meName :: !Name
  , meType :: !Val
  , meModal :: !Modality
  }
  deriving Show

data ModalCtxSegment
  = MCVarSeg !ModalEntry
  | MCLockSeg !Modality
  deriving Show

data ModalCtx = ModalCtx {mcSegments :: [ModalCtxSegment]}
  deriving Show

emptyModalCtx :: ModalCtx
emptyModalCtx = ModalCtx []

getModalCtx :: Ctx -> ModalCtx
getModalCtx ctx =
  case Map.lookup modalCtxKey (unCtxExtData (ctxExt ctx)) of
    Nothing -> emptyModalCtx
    Just dyn ->
      case fromDynamic dyn of
        Just mc -> mc
        Nothing -> emptyModalCtx

putModalCtx :: ModalCtx -> Ctx -> Ctx
putModalCtx mc ctx =
  ctx
    { ctxExt =
        CtxExtData (Map.insert modalCtxKey (toDyn mc) (unCtxExtData (ctxExt ctx)))
    }

initModalCtx :: Ctx -> Ctx
initModalCtx = putModalCtx emptyModalCtx

identityModality :: ModeTheory -> Mode -> Modality
identityModality mt md = identity mt md

extendModalVar :: ModeTheory -> Ctx -> Name -> Modality -> Val -> Ctx
extendModalVar _ ctx name mu ty =
  let ctx' = extendCtx ctx name ty
      entry = ModalEntry name ty mu
      mc = getModalCtx ctx
   in putModalCtx (ModalCtx (MCVarSeg entry : mcSegments mc)) ctx'

pushModalLock :: Modality -> Ctx -> Ctx
pushModalLock mu ctx =
  let mc = getModalCtx ctx
   in putModalCtx (ModalCtx (MCLockSeg mu : mcSegments mc)) ctx

popModalLock :: Ctx -> TC Ctx
popModalLock ctx =
  case mcSegments (getModalCtx ctx) of
    MCLockSeg _ : rest -> pure (putModalCtx (ModalCtx rest) ctx)
    _ -> throwError (InternalError "popModalLock: no lock on stack")

accumulateLock :: ModeTheory -> Modality -> Modality -> Modality
accumulateLock mt outer inner =
  case compose mt inner outer of
    Just composed -> composed
    _ -> inner

varAccessible :: ModeTheory -> Modality -> Modality -> Bool
varAccessible _ _ varMu
  | modalityNameText varMu == pack "id" = True
varAccessible mt activeLock varMu
  | activeLock == varMu = True
  | otherwise =
      case compose mt varMu activeLock of
        Just composed -> composed == activeLock || composed == varMu
        Nothing -> False

modalLookup :: ModeTheory -> ModalCtx -> Modality -> Ix -> TC (ModalEntry, Modality)
modalLookup mt mc mu ix = go (mcSegments mc) mu 0
  where
    go [] _ _ =
      throwError (InternalError ("modalLookup: unbound index " <> pack (show ix)))
    go (MCLockSeg nu : segs) activeLock idx =
      go segs (accumulateLock mt activeLock nu) idx
    go (MCVarSeg entry : segs) activeLock idx
      | idx == unIx ix =
          if varAccessible mt activeLock (meModal entry)
            then pure (entry, meModal entry)
            else
              throwError
                ( InternalError
                    ( "modal variable "
                        <> pack (show (meName entry))
                        <> " not accessible under lock "
                        <> modalityNameText activeLock
                    )
                )
      | otherwise = go segs activeLock (idx + 1)

lookupVarModality :: [ModalCtxSegment] -> Int -> Int -> Maybe Modality
lookupVarModality segs idx target =
  case segs of
    MCVarSeg entry : rest
      | idx == target -> Just (meModal entry)
      | otherwise -> lookupVarModality rest (idx + 1) target
    MCLockSeg _ : rest -> lookupVarModality rest idx target
    [] -> Nothing

modalVarModality :: ModeTheory -> Ctx -> Ix -> Modality
modalVarModality mt ctx ix =
  let mc = getModalCtx ctx
      defaultMu = identityModality mt (defaultMode (modes mt))
   in maybe defaultMu id (lookupVarModality (mcSegments mc) 0 (unIx ix))

defaultMode :: Set Mode -> Mode
defaultMode s =
  case Set.toList s of
    md : _ -> md
    [] -> Mode "default"

restrictCtx :: ModeTheory -> Modality -> ModalCtx -> TC ModalCtx
restrictCtx mt mu mc = go (mcSegments mc) mu []
  where
    go [] _ acc = pure (ModalCtx (reverse acc))
    go (MCLockSeg nu : segs) activeLock acc =
      go segs (accumulateLock mt activeLock nu) (MCLockSeg nu : acc)
    go (MCVarSeg entry : segs) activeLock acc =
      if varAccessible mt activeLock (meModal entry)
        then go segs activeLock (MCVarSeg entry : acc)
        else go segs activeLock acc

restrictKernelCtx :: ModeTheory -> Modality -> Ctx -> TC Ctx
restrictKernelCtx mt mu ctx = do
  mc' <- restrictCtx mt mu (getModalCtx ctx)
  let entries = ctxEntries ctx
      env = ctxEnv ctx
      paired = zip [0 ..] (zip entries env)
      kept =
        [ (e, v)
        | (i, (e, v)) <- paired
        , varAccessible mt mu (modalVarModality mt ctx (Ix i))
        ]
      newEntries = map fst kept
      newEnv = map snd kept
  pure
    Ctx
      { ctxEntries = newEntries
      , ctxSize = Lvl (length newEntries)
      , ctxEnv = newEnv
      , ctxExt = ctxExt (putModalCtx mc' ctx)
      }

withRestrictedCtx :: ModeTheory -> Modality -> TC a -> TC a
withRestrictedCtx mt mu action = do
  ctx <- getCtx
  restricted <- restrictKernelCtx mt mu ctx
  local (const restricted) action
