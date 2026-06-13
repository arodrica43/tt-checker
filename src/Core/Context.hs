-- | Typing context and context operations.
--
-- Corresponds to standard MLTT typing contexts.
--
-- Dependencies: 'Core.Name', 'Core.Value', 'Core.Syntax'.
module Core.Context where

import Core.Name (Ix (..), Lvl (..), Name (..), ixToLvl, unLvl)
import Core.Syntax (ExtTag)
import Core.Value (Env, Val (..))
import Data.Dynamic (Dynamic)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

-- | One entry in the typing context.
data CtxEntry = CtxEntry
  { entryName :: !Name
  , entryType :: !Val
  , entryVal :: !(Maybe Val)
  }
  deriving Show

-- | Opaque extension slot for context extensions.
newtype CtxExtData = CtxExtData {unCtxExtData :: Map ExtTag Dynamic}
  deriving Show

emptyCtxExtData :: CtxExtData
emptyCtxExtData = CtxExtData Map.empty

-- | Typing context: innermost entry first.
data Ctx = Ctx
  { ctxEntries :: ![CtxEntry]
  , ctxSize :: !Lvl
  , ctxEnv :: !Env
  , ctxExt :: !CtxExtData
  }
  deriving Show

-- | Empty context.
emptyCtx :: Ctx
emptyCtx =
  Ctx
    { ctxEntries = []
    , ctxSize = Lvl 0
    , ctxEnv = []
    , ctxExt = emptyCtxExtData
    }

-- | Extend the context with a typed variable (no definition).
extendCtx :: Ctx -> Name -> Val -> Ctx
extendCtx ctx name ty =
  extendCtxVal ctx name ty Nothing

-- | Extend the context with a typed, defined variable.
extendCtxDef :: Ctx -> Name -> Val -> Val -> Ctx
extendCtxDef ctx name ty val =
  extendCtxVal ctx name ty (Just val)

extendCtxVal :: Ctx -> Name -> Val -> Maybe Val -> Ctx
extendCtxVal ctx name ty mval =
  let val = maybe (VVar (ctxSize ctx)) id mval
   in Ctx
        { ctxEntries = CtxEntry name ty mval : ctxEntries ctx
        , ctxSize = Lvl (unLvl (ctxSize ctx) + 1)
        , ctxEnv = val : ctxEnv ctx
        , ctxExt = ctxExt ctx
        }

-- | Lookup a variable by De Bruijn index.
lookupVar :: Ctx -> Ix -> Maybe CtxEntry
lookupVar ctx (Ix i) =
  if i >= 0 && i < length (ctxEntries ctx)
    then Just (ctxEntries ctx !! i)
    else Nothing

-- | Lookup a variable's name (for error messages).
lookupVarName :: Ctx -> Ix -> Maybe Name
lookupVarName ctx ix = entryName <$> lookupVar ctx ix

-- | Current evaluation environment from the context.
ctxToEnv :: Ctx -> Env
ctxToEnv = ctxEnv

-- | Convert an index to a level in this context.
ctxIxToLvl :: Ctx -> Ix -> Lvl
ctxIxToLvl ctx ix = ixToLvl (ctxSize ctx) ix
