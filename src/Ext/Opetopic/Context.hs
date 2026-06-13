-- | Opetopic contexts — keyed by (name, dimension).
--
-- Corresponds to Finster & Mimram (2017).
--
-- Dependencies: 'Ext.Opetopic.Frame', 'Core.Context'.
module Ext.Opetopic.Context
  ( OpCtxEntry (..)
  , OpCtx (..)
  , opCtxKey
  , emptyOpCtx
  , getOpCtx
  , putOpCtx
  , initOpCtx
  , opeLookup
  , opeExtend
  , opeCompatible
  , opCtxOp
  ) where

import Control.Monad.Except (throwError)
import Core.Context (Ctx, CtxExtData (..), ctxEnv, ctxExt)
import Core.Error (TypeError (..))
import Core.Eval (eval)
import Core.Name (Name (..))
import Core.Syntax (ExtTag (..), Term (..))
import Core.TC (TC)
import Core.Value (Val (..))
import Data.Dynamic (fromDynamic, toDyn)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Text (pack)
import Ext.Interface (CtxOperation (..))
import Ext.Opetopic.Dim (dimVal)
import Ext.Opetopic.Frame (Frame (..), frame0, frameDim)

opCtxKey :: ExtTag
opCtxKey = ExtTag "op:ctx"

opCellTypeTag :: ExtTag
opCellTypeTag = ExtTag "op:cell-type"

data OpCtxEntry = OpCtxEntry
  { opeName :: !Name
  , opeDim :: !Int
  , opeFrame :: !Frame
  , opeType :: !Val
  }
  deriving Show

newtype OpCtx = OpCtx {unOpCtx :: Map (Name, Int) OpCtxEntry}
  deriving Show

emptyOpCtx :: OpCtx
emptyOpCtx = OpCtx Map.empty

getOpCtx :: Ctx -> OpCtx
getOpCtx ctx =
  case Map.lookup opCtxKey (unCtxExtData (ctxExt ctx)) of
    Nothing -> emptyOpCtx
    Just dyn ->
      case fromDynamic dyn of
        Just oc -> oc
        Nothing -> emptyOpCtx

putOpCtx :: OpCtx -> Ctx -> Ctx
putOpCtx oc ctx =
  ctx {ctxExt = CtxExtData (Map.insert opCtxKey (toDyn oc) (unCtxExtData (ctxExt ctx)))}

initOpCtx :: Ctx -> Ctx
initOpCtx = putOpCtx emptyOpCtx

opeLookup :: OpCtx -> Name -> Int -> TC OpCtxEntry
opeLookup (OpCtx m) name d =
  case Map.lookup (name, d) m of
    Nothing -> throwError (UnboundVariable name)
    Just entry -> pure entry

opeExtend :: OpCtx -> OpCtxEntry -> TC OpCtx
opeExtend (OpCtx m) entry =
  let key = (opeName entry, opeDim entry)
   in if Map.member key m
        then throwError (InternalError ("opetopic duplicate cell " <> pack (show key)))
        else pure (OpCtx (Map.insert key entry m))

opeCompatible :: Frame -> Frame -> Bool
opeCompatible f1 f2 = frameDim f1 == frameDim f2

opCtxOp :: CtxOperation -> Ctx -> TC Ctx
opCtxOp op ctx = case op of
  PushOpCell (ExtTerm tag [_, a, b])
    | tag == opCellTypeTag -> do
        let aVal = eval (ctxEnv ctx) a
            bVal = eval (ctxEnv ctx) b
        let entry =
              OpCtxEntry
                { opeName = Name (pack "op-cell")
                , opeDim = 0
                , opeFrame = frame0 a
                , opeType = VExt opCellTypeTag [dimVal 0, aVal, bVal]
                }
        oc <- opeExtend (getOpCtx ctx) entry
        pure (putOpCtx oc ctx)
  PushOpCell _ -> pure ctx
  _ -> pure ctx
