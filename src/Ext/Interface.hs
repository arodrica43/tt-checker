-- | Extension interface — the single seam between kernel and extensions.
--
-- Corresponds to the plugin architecture described in the project spec (Phase 2).
-- The kernel calls 'checkExt', 'inferExt', 'evalExt', 'convExt', and 'quoteExt'
-- only for 'ExtTerm' nodes; extensions call back into 'Core.Check' for sub-terms.
--
-- Dependencies: 'Core.Syntax', 'Core.Value', 'Core.Context', 'Core.TC', 'Core.Error'.
module Ext.Interface
  ( TheoryExtension (..)
  , CtxOperation (..)
  , registerExtension
  , resetExtensions
  , lookupExtension
  , registeredExtensions
  , checkExt
  , inferExt
  , evalExt
  , convExt
  , quoteExt
  , ctxOpExt
  , prettyExt
  , extNotInferrable
  , extOpaqueConv
  , extPassthroughEval
  , extPassthroughQuote
  , withExtensions
  , markLock
  , unmarkLock
  , isLocked
  ) where

import Control.Exception (bracket)
import Control.Monad (foldM)
import Control.Monad.Except (throwError)
import Core.Context (Ctx, CtxExtData (..), ctxExt)
import Core.Error (TypeError (..))
import Core.Name (Lvl (..), Name)
import Core.Syntax (ExtTag (..), Term (..))
import Core.TC (TC, tickFuel)
import Core.Value (Val (..))
import Data.Dynamic (toDyn)
import Data.IORef (IORef, atomicModifyIORef', newIORef, readIORef, writeIORef)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Text (Text, pack)
import Prettyprinter (Doc, pretty, (<+>))
import System.IO.Unsafe (unsafePerformIO)

-- | Context operations extensions may request.
data CtxOperation
  = PushLock ExtTag
  | PopLock ExtTag
  | PushIVar Name
  | PushFaceHyp Term
  | PushOpCell Term
  deriving (Eq, Show)

-- | Each extension provides this record.
data TheoryExtension = TheoryExtension
  { extTag :: !ExtTag
  , extCheck :: ExtTag -> [Term] -> Val -> TC Term
  , extInfer :: ExtTag -> [Term] -> TC (Term, Val)
  , extEval :: ExtTag -> [Val] -> Val
  , extConv :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
  , extQuote :: Lvl -> ExtTag -> [Term] -> Term
  , extCtxOp :: CtxOperation -> Ctx -> TC Ctx
  , extPretty :: forall ann. ExtTag -> [Doc ann] -> Doc ann
  }

{-# NOINLINE extensionRegistry #-}
extensionRegistry :: IORef (Map ExtTag TheoryExtension)
extensionRegistry = unsafePerformIO (newIORef Map.empty)

-- | Register an extension at startup (before type checking begins).
--
-- Raises an 'error' if the tag is already registered.
registerExtension :: TheoryExtension -> IO ()
registerExtension ext =
  atomicModifyIORef' extensionRegistry $ \m ->
    if Map.member (extTag ext) m
      then
        error
          ( "Ext.Interface.registerExtension: duplicate tag "
              <> show (extTag ext)
          )
      else (Map.insert (extTag ext) ext m, ())

-- | Clear all registered extensions (for tests).
resetExtensions :: IO ()
resetExtensions = writeIORef extensionRegistry Map.empty

-- | Lookup a registered extension by tag.
lookupExtension :: ExtTag -> Maybe TheoryExtension
lookupExtension tag =
  unsafePerformIO (Map.lookup tag <$> readIORef extensionRegistry)

-- | List all currently registered extensions (snapshot).
registeredExtensions :: IO [TheoryExtension]
registeredExtensions = Map.elems <$> readIORef extensionRegistry

-- | Run an IO action with a temporary set of registered extensions.
withExtensions :: [TheoryExtension] -> IO a -> IO a
withExtensions exts action =
  bracket
    (readIORef extensionRegistry)
    (writeIORef extensionRegistry)
    ( \_ -> do
        resetExtensions
        mapM_ registerExtension exts
        action
    )

-- | Dispatch: type-check an extension term in check mode.
checkExt :: ExtTag -> [Term] -> Val -> TC Term
checkExt tag args ty = do
  tickFuel
  case lookupExtension tag of
    Nothing ->
      throwError (ExtensionError tag ("unknown extension tag: " <> tagText tag))
    Just ext -> extCheck ext tag args ty

-- | Dispatch: type-check an extension term in infer mode.
inferExt :: ExtTag -> [Term] -> TC (Term, Val)
inferExt tag args = do
  tickFuel
  case lookupExtension tag of
    Nothing ->
      throwError (ExtensionError tag ("unknown extension tag: " <> tagText tag))
    Just ext -> extInfer ext tag args

-- | Dispatch: evaluate an extension term.
evalExt :: ExtTag -> [Val] -> Val
evalExt tag args =
  case lookupExtension tag of
    Nothing -> VExt tag args
    Just ext -> extEval ext tag args

-- | Dispatch: definitional equality for extension values.
convExt :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convExt n tag1 args1 tag2 args2
  | tag1 /= tag2 = False
  | otherwise =
      case lookupExtension tag1 of
        Just ext -> extConv ext n tag1 args1 tag2 args2
        Nothing -> extArgsStructural n args1 args2

-- | Dispatch: quote extension values back to terms.
quoteExt :: Lvl -> ExtTag -> [Term] -> Term
quoteExt n tag args =
  case lookupExtension tag of
    Nothing -> ExtTerm tag args
    Just ext -> extQuote ext n tag args

-- | Dispatch: context operation to interested extensions.
--
-- Lock operations target the extension named in the 'ExtTag'.
-- Other operations are offered to every registered extension in order.
ctxOpExt :: CtxOperation -> Ctx -> TC Ctx
ctxOpExt op ctx =
  case targetedExtension op of
    Just tag ->
      case lookupExtension tag of
        Nothing ->
          throwError
            ( ExtensionError
                tag
                ("no extension registered for context operation: " <> pack (show op))
            )
        Just ext -> extCtxOp ext op ctx
    Nothing -> foldExtensionsCtx op ctx

-- | Dispatch: pretty-print an extension node.
prettyExt :: ExtTag -> [Doc ann] -> Doc ann
prettyExt tag argDocs =
  case lookupExtension tag of
    Nothing -> pretty (tagText tag) <+> pretty (length argDocs)
    Just ext -> extPretty ext tag argDocs

-- | Default infer handler: extension terms are not inferrable.
extNotInferrable :: ExtTag -> [Term] -> TC (Term, Val)
extNotInferrable tag _ =
  throwError (ExtensionError tag "extension term is not inferrable")

-- | Default conv handler: tags and arguments must match structurally (no η).
extOpaqueConv :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
extOpaqueConv _ tag1 args1 tag2 args2 =
  tag1 == tag2 && extArgsStructural (Lvl 0) args1 args2

-- | Default eval: wrap arguments in 'VExt'.
extPassthroughEval :: ExtTag -> [Val] -> Val
extPassthroughEval tag args = VExt tag args

-- | Default quote: rebuild 'ExtTerm'.
extPassthroughQuote :: Lvl -> ExtTag -> [Term] -> Term
extPassthroughQuote _ tag args = ExtTerm tag args

-- | Mark a context as locked by an extension (stored in 'ctxExt').
markLock :: ExtTag -> Ctx -> Ctx
markLock tag c =
  c {ctxExt = CtxExtData (Map.insert (extTagKey tag) (toDyn ()) (unCtxExtData (ctxExt c)))}

-- | Remove a lock marker from the context.
unmarkLock :: ExtTag -> Ctx -> Ctx
unmarkLock tag c =
  c {ctxExt = CtxExtData (Map.delete (extTagKey tag) (unCtxExtData (ctxExt c)))}

-- | Return 'True' when the context carries a lock for @tag@.
isLocked :: ExtTag -> Ctx -> Bool
isLocked tag c = Map.member (extTagKey tag) (unCtxExtData (ctxExt c))

-- | Key for storing extension data in 'CtxExtData'.
extTagKey :: ExtTag -> ExtTag
extTagKey = id

targetedExtension :: CtxOperation -> Maybe ExtTag
targetedExtension = \case
  PushLock tag -> Just tag
  PopLock tag -> Just tag
  _ -> Nothing

foldExtensionsCtx :: CtxOperation -> Ctx -> TC Ctx
foldExtensionsCtx op ctx0 = do
  exts <- liftRegisteredExtensions
  foldM (\c ext -> extCtxOp ext op c) ctx0 exts

liftRegisteredExtensions :: TC [TheoryExtension]
liftRegisteredExtensions =
  let exts = unsafePerformIO registeredExtensions
   in pure exts

extArgsStructural :: Lvl -> [Val] -> [Val] -> Bool
extArgsStructural n xs ys =
  length xs == length ys && and (zipWith (extValStructural n) xs ys)

extValStructural :: Lvl -> Val -> Val -> Bool
extValStructural n (VExt t1 a1) (VExt t2 a2) =
  t1 == t2 && extArgsStructural n a1 a2
extValStructural _ (VVar l1) (VVar l2) = l1 == l2
extValStructural _ (VU l1) (VU l2) = l1 == l2
extValStructural _ (VStar) (VStar) = True
extValStructural _ (VZero) (VZero) = True
extValStructural _ (VNat) (VNat) = True
extValStructural _ (VUnit) (VUnit) = True
extValStructural _ (VEmpty) (VEmpty) = True
extValStructural n (VSucc x) (VSucc y) = extValStructural n x y
extValStructural n (VPair x1 y1) (VPair x2 y2) =
  extValStructural n x1 x2 && extValStructural n y1 y2
extValStructural _ _ _ = False

tagText :: ExtTag -> Text
tagText (ExtTag t) = t
