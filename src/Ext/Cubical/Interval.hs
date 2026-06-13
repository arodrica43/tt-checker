-- | Cubical interval @I@ with De Morgan operations.
--
-- Corresponds to Cohen, Coquand, Huber, Mörtberg (2016).
--
-- Dependencies: 'Core.Syntax', 'Core.Context', 'Ext.Interface'.
--
-- Known limitations: interval variables use tag-encoded names.
module Ext.Cubical.Interval
  ( IExpr (..)
  , FaceAtom
  , FaceFormula (..)
  , cubCtxKey
  , CubicalCtx (..)
  , emptyCubicalCtx
  , getCubicalCtx
  , putCubicalCtx
  , initCubCtx
  , pushIntervalVar
  , i0Tag
  , i1Tag
  , iTypeTag
  , iVarTagFor
  , i0Term
  , i1Term
  , iExprTerm
  , iExprFromTerm
  , normalizeI
  , normalizeFace
  , evalI
  , faceSat
  , substIExpr
  , vI0
  , vI1
  , vIVar
  , vIEnd
  , evalITerm
  , intervalExtensions
  , registerIntervalExtensions
  , cubCtxOp
  ) where

import Control.Monad.Except (throwError)
import Core.Conv (conv)
import Core.Context (Ctx, CtxExtData (..), ctxExt, ctxSize, extendCtx)
import Core.Error (TypeError (..))
import Core.Name (Lvl (..), Name (..))
import Core.Syntax (ExtTag (..), Term (..))
import Core.TC (TC, getCtx)
import Core.Value (Val (..))
import Data.Dynamic (fromDynamic, toDyn)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import qualified Data.Text as T
import Data.Text (Text, pack)
import Ext.Interface
  ( CtxOperation (..)
  , TheoryExtension (..)
  , registerExtension
  )
import Prettyprinter (pretty)

data IExpr
  = I0
  | I1
  | IVar Name
  | IAnd IExpr IExpr
  | IOr IExpr IExpr
  | INeg IExpr
  deriving (Eq, Show)

type FaceAtom = (Name, IExpr)

data FaceFormula
  = FTop
  | FBot
  | FAnd FaceFormula FaceFormula
  | FOr FaceFormula FaceFormula
  | FAtom FaceAtom
  deriving (Eq, Show)

data CubicalCtx = CubicalCtx
  { ccIVars :: !(Set Name)
  , ccFace :: !FaceFormula
  , ccSubst :: !(Map Name IExpr)
  }
  deriving (Eq, Show)

cubCtxKey :: ExtTag
cubCtxKey = ExtTag "cub:ctx"

emptyCubicalCtx :: CubicalCtx
emptyCubicalCtx =
  CubicalCtx
    { ccIVars = Set.empty
    , ccFace = FTop
    , ccSubst = Map.empty
    }

getCubicalCtx :: Ctx -> CubicalCtx
getCubicalCtx ctx =
  case Map.lookup cubCtxKey (unCtxExtData (ctxExt ctx)) of
    Nothing -> emptyCubicalCtx
    Just dyn ->
      case fromDynamic dyn of
        Just cc -> cc
        Nothing -> emptyCubicalCtx

putCubicalCtx :: CubicalCtx -> Ctx -> Ctx
putCubicalCtx cc ctx =
  ctx {ctxExt = CtxExtData (Map.insert cubCtxKey (toDyn cc) (unCtxExtData (ctxExt ctx)))}

initCubCtx :: Ctx -> Ctx
initCubCtx = putCubicalCtx emptyCubicalCtx

pushIntervalVar :: Name -> Ctx -> Ctx
pushIntervalVar name ctx =
  let cc = getCubicalCtx ctx
      ctx' = extendCtx ctx name vIEnd
      cc' =
        cc
          { ccIVars = Set.insert name (ccIVars cc)
          , ccSubst = Map.insert name (IVar name) (ccSubst cc)
          }
   in putCubicalCtx cc' ctx'

i0Tag :: ExtTag
i0Tag = ExtTag "cub:i0"

i1Tag :: ExtTag
i1Tag = ExtTag "cub:i1"

iTypeTag :: ExtTag
iTypeTag = ExtTag "cub:i-type"

iVarTagFor :: Name -> ExtTag
iVarTagFor (Name nm) = ExtTag ("cub:ivar:" <> nm)

i0Term :: Term
i0Term = ExtTerm i0Tag []

i1Term :: Term
i1Term = ExtTerm i1Tag []

iExprTerm :: IExpr -> Term
iExprTerm = \case
  I0 -> i0Term
  I1 -> i1Term
  IVar n -> ExtTerm (iVarTagFor n) []
  IAnd a b -> ExtTerm (ExtTag "cub:i-and") [iExprTerm a, iExprTerm b]
  IOr a b -> ExtTerm (ExtTag "cub:i-or") [iExprTerm a, iExprTerm b]
  INeg a -> ExtTerm (ExtTag "cub:i-neg") [iExprTerm a]

iExprFromTerm :: Term -> Maybe IExpr
iExprFromTerm = \case
  ExtTerm tag [] | tag == i0Tag -> Just I0
  ExtTerm tag [] | tag == i1Tag -> Just I1
  ExtTerm (ExtTag t) [] | "cub:ivar:" `isPrefixOf` t ->
    Just (IVar (Name (T.drop 9 t)))
  ExtTerm (ExtTag "cub:i-and") [a, b] -> IAnd <$> iExprFromTerm a <*> iExprFromTerm b
  ExtTerm (ExtTag "cub:i-or") [a, b] -> IOr <$> iExprFromTerm a <*> iExprFromTerm b
  ExtTerm (ExtTag "cub:i-neg") [a] -> INeg <$> iExprFromTerm a
  _ -> Nothing
  where
    isPrefixOf pre txt = pre `T.isPrefixOf` txt

vI0 :: Val
vI0 = VExt i0Tag []

vI1 :: Val
vI1 = VExt i1Tag []

vIVar :: Name -> Val
vIVar n = VExt (iVarTagFor n) []

vIEnd :: Val
vIEnd = VExt iTypeTag []

evalI :: Map Name IExpr -> IExpr -> IExpr
evalI env = normalizeI env . go
  where
    go = \case
      I0 -> I0
      I1 -> I1
      IVar n -> Map.findWithDefault (IVar n) n env
      IAnd a b -> IAnd (go a) (go b)
      IOr a b -> IOr (go a) (go b)
      INeg a -> INeg (go a)

normalizeI :: Map Name IExpr -> IExpr -> IExpr
normalizeI env = \case
  I0 -> I0
  I1 -> I1
  IVar n -> Map.findWithDefault (IVar n) n env
  INeg I0 -> I1
  INeg I1 -> I0
  INeg (INeg a) -> normalizeI env a
  INeg (IAnd a b) -> normalizeI env (IOr (INeg a) (INeg b))
  INeg (IOr a b) -> normalizeI env (IAnd (INeg a) (INeg b))
  IAnd a b ->
    let a' = normalizeI env a
        b' = normalizeI env b
     in case (a', b') of
          (I0, _) -> I0
          (_, I0) -> I0
          (I1, x) -> x
          (x, I1) -> x
          (x, y) -> IAnd x y
  IOr a b ->
    let a' = normalizeI env a
        b' = normalizeI env b
     in case (a', b') of
          (I1, _) -> I1
          (_, I1) -> I1
          (I0, x) -> x
          (x, I0) -> x
          (x, y) -> IOr x y
  INeg a -> normalizeI env (INeg (normalizeI env a))

normalizeFace :: Map Name IExpr -> FaceFormula -> FaceFormula
normalizeFace env = \case
  FTop -> FTop
  FBot -> FBot
  FAnd a b ->
    let a' = normalizeFace env a
        b' = normalizeFace env b
     in case (a', b') of
          (FBot, _) -> FBot
          (_, FBot) -> FBot
          (FTop, x) -> x
          (x, FTop) -> x
          (x, y) -> FAnd x y
  FOr a b ->
    let a' = normalizeFace env a
        b' = normalizeFace env b
     in case (a', b') of
          (FTop, _) -> FTop
          (_, FTop) -> FTop
          (FBot, x) -> x
          (x, FBot) -> x
          (x, y) -> FOr x y
  FAtom (n, ie) ->
    case normalizeI env ie of
      I0 -> FTop
      I1 -> FBot
      ie' -> FAtom (n, ie')

faceSat :: Map Name IExpr -> FaceFormula -> Bool
faceSat env = \case
  FTop -> True
  FBot -> False
  FAnd a b -> faceSat env a && faceSat env b
  FOr a b -> faceSat env a || faceSat env b
  FAtom (n, ie) ->
    case normalizeI env ie of
      I0 -> evalI env (Map.findWithDefault (IVar n) n env) == I0
      I1 -> evalI env (Map.findWithDefault (IVar n) n env) == I1
      _ -> False

substIExpr :: Name -> IExpr -> IExpr -> IExpr
substIExpr name r = \case
  I0 -> I0
  I1 -> I1
  IVar n | n == name -> r
  IVar n -> IVar n
  IAnd a b -> IAnd (substIExpr name r a) (substIExpr name r b)
  IOr a b -> IOr (substIExpr name r a) (substIExpr name r b)
  INeg a -> INeg (substIExpr name r a)

evalITerm :: Map Name IExpr -> Term -> Maybe IExpr
evalITerm env t = iExprFromTerm t >>= \ie -> pure (evalI env ie)

intervalExtensions :: [TheoryExtension]
intervalExtensions = [i0Extension, i1Extension, iTypeExtension]

registerIntervalExtensions :: IO ()
registerIntervalExtensions = mapM_ registerExtension intervalExtensions

i0Extension :: TheoryExtension
i0Extension =
  TheoryExtension
    { extTag = i0Tag
    , extCheck = checkI0
    , extInfer = inferI0
    , extEval = \_ _ -> vI0
    , extConv = convIEnd
    , extQuote = \_ _ _ -> i0Term
    , extCtxOp = cubCtxOp
    , extPretty = \_ _ -> pretty ("I0" :: Text)
    }

i1Extension :: TheoryExtension
i1Extension =
  TheoryExtension
    { extTag = i1Tag
    , extCheck = checkI1
    , extInfer = inferI1
    , extEval = \_ _ -> vI1
    , extConv = convIEnd
    , extQuote = \_ _ _ -> i1Term
    , extCtxOp = cubCtxOp
    , extPretty = \_ _ -> pretty ("I1" :: Text)
    }

iTypeExtension :: TheoryExtension
iTypeExtension =
  TheoryExtension
    { extTag = iTypeTag
    , extCheck = checkIType
    , extInfer = inferIType
    , extEval = \_ _ -> vIEnd
    , extConv = convIEnd
    , extQuote = \_ _ _ -> ExtTerm iTypeTag []
    , extCtxOp = cubCtxOp
    , extPretty = \_ _ -> pretty ("I" :: Text)
    }

checkI0 :: ExtTag -> [Term] -> Val -> TC Term
checkI0 _ [] ty = checkIEnd ty i0Term
checkI0 tag args _ =
  throwError (ExtensionError tag ("I0 expects no args, got " <> pack (show (length args))))

inferI0 :: ExtTag -> [Term] -> TC (Term, Val)
inferI0 _ [] = pure (i0Term, vI0)
inferI0 tag args =
  throwError (ExtensionError tag ("I0 expects no args, got " <> pack (show (length args))))

checkI1 :: ExtTag -> [Term] -> Val -> TC Term
checkI1 _ [] ty = checkIEnd ty i1Term
checkI1 tag args _ =
  throwError (ExtensionError tag ("I1 expects no args, got " <> pack (show (length args))))

inferI1 :: ExtTag -> [Term] -> TC (Term, Val)
inferI1 _ [] = pure (i1Term, vI1)
inferI1 tag args =
  throwError (ExtensionError tag ("I1 expects no args, got " <> pack (show (length args))))

checkIType :: ExtTag -> [Term] -> Val -> TC Term
checkIType _ [] ty = do
  ctx <- getCtx
  if conv (ctxSize ctx) ty vIEnd
    then pure (ExtTerm iTypeTag [])
    else throwError (ExtensionError iTypeTag "expected interval type")
checkIType tag args _ =
  throwError (ExtensionError tag ("I-type expects no args, got " <> pack (show (length args))))

inferIType :: ExtTag -> [Term] -> TC (Term, Val)
inferIType _ [] = pure (ExtTerm iTypeTag [], vIEnd)
inferIType tag args =
  throwError (ExtensionError tag ("I-type expects no args, got " <> pack (show (length args))))

checkIEnd :: Val -> Term -> TC Term
checkIEnd ty tm = do
  ctx <- getCtx
  if conv (ctxSize ctx) ty vIEnd
    then pure tm
    else throwError
      TypeMismatch
        { expected = ExtTerm iTypeTag []
        , got = tm
        , context = ctx
        }

convIEnd :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convIEnd _ t1 a1 t2 a2
  | t1 == t2 && null a1 && null a2 =
      t1 `elem` [i0Tag, i1Tag, iTypeTag]
convIEnd _ _ _ _ _ = False

cubCtxOp :: CtxOperation -> Ctx -> TC Ctx
cubCtxOp op ctx = case op of
  PushIVar name -> pure (pushIntervalVar name ctx)
  PushFaceHyp _ -> pure ctx
  _ -> pure ctx
