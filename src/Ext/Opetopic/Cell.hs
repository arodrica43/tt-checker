-- | Cell syntax and dimension-generic typing rules.
--
-- Corresponds to Finster & Mimram (2017).
--
-- Dependencies: 'Ext.Opetopic.Frame', 'Ext.Opetopic.Dim', 'Ext.Interface', 'Core.Check'.
module Ext.Opetopic.Cell
  ( cellTypeTag
  , cellTag
  , cellEndpointsTag
  , idCellTag
  , cellType
  , cell
  , cellEndpoints
  , idCellAt
  , cell0Type
  , cell0
  , cell1Type
  , cell1
  , cell1Endpoints
  , idCell
  , cellExtensions
  , registerCellExtensions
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
import Core.Univ (Level (..))
import Core.Value (Closure (..), Val (..))
import Data.IORef (IORef, modifyIORef, newIORef, readIORef)
import Data.List (nub)
import Data.Text (Text, pack)
import Ext.Interface (TheoryExtension (..), extOpaqueConv, registerExtension)
import Ext.Opetopic.Context (opCtxOp)
import Ext.Opetopic.Dim (dimTerm, dimVal, readDim, readDimVal)
import Ext.Opetopic.QuoteCell (quoteCellTypeSpine, sameCellTypeHead)
import Ext.Opetopic.TreeTerm
  ( degenerateTree
  , endpointLeafTerms
  , endpointLeafVals
  , treeFromLeaves
  , validationLeaves
  , valueFromLeaves
  )
import Prettyprinter (pretty)
import System.IO.Unsafe (unsafePerformIO)
import System.Mem.StableName (hashStableName, makeStableName)
import qualified Data.HashSet as HS

cellTypeTag :: ExtTag
cellTypeTag = ExtTag "op:cell-type"

cellTag :: ExtTag
cellTag = ExtTag "op:cell"

cellEndpointsTag :: ExtTag
cellEndpointsTag = ExtTag "op:cell-endpoints"

idCellTag :: ExtTag
idCellTag = ExtTag "op:id-cell"

cellType :: Int -> Term -> Term -> Term
cellType n source target = ExtTerm cellTypeTag [dimTerm n, source, target]

cell :: Int -> Term -> Term
cell n t = ExtTerm cellTag [dimTerm n, t]

cellEndpoints :: Int -> Term -> Term -> Term
cellEndpoints n source target = ExtTerm cellEndpointsTag [dimTerm n, source, target]

idCellAt :: Int -> Term -> Term
idCellAt n x = ExtTerm idCellTag [dimTerm n, x]

cell0Type :: Term -> Term
cell0Type a = cellType 0 a a

cell0 :: Term -> Term
cell0 t = cell 0 t

cell1Type :: Term -> Term -> Term -> Term
cell1Type a b c = cellType 1 (Pair a b) c

cell1 :: Term -> Term
cell1 f = cell 1 f

cell1Endpoints :: Term -> Term -> Term -> Term
cell1Endpoints u v w = cellEndpoints 1 (Pair u v) w

idCell :: Term -> Term
idCell = idCellAt 1

cellExtensions :: [TheoryExtension]
cellExtensions =
  [ cellTypeExtension
  , cellExtension
  , cellEndpointsExtension
  , idCellExtension
  ]

registerCellExtensions :: IO ()
registerCellExtensions = mapM_ registerExtension cellExtensions

cellTypeExtension :: TheoryExtension
cellTypeExtension =
  TheoryExtension
    { extTag = cellTypeTag
    , extCheck = checkCellType
    , extInfer = inferCellType
    , extEval = evalCellTypeVal
    , extConv = convCellType
    , extQuote = quoteCellType
    , extCtxOp = opCtxOp
    , extPretty = \_ _ -> pretty ("Cell" :: Text)
    }

cellExtension :: TheoryExtension
cellExtension =
  TheoryExtension
    { extTag = cellTag
    , extCheck = checkCellIntro
    , extInfer = inferCellIntro
    , extEval = evalCellVal
    , extConv = convCell
    , extQuote = quoteCell
    , extCtxOp = opCtxOp
    , extPretty = \_ _ -> pretty ("cell" :: Text)
    }

cellEndpointsExtension :: TheoryExtension
cellEndpointsExtension =
  TheoryExtension
    { extTag = cellEndpointsTag
    , extCheck = checkCellEndpoints
    , extInfer = inferCellEndpoints
    , extEval = evalCellEndpointsVal
    , extConv = convCellEndpoints
    , extQuote = quoteCellEndpoints
    , extCtxOp = opCtxOp
    , extPretty = \_ _ -> pretty ("Cell-endpoints" :: Text)
    }

idCellExtension :: TheoryExtension
idCellExtension =
  TheoryExtension
    { extTag = idCellTag
    , extCheck = checkIdCell
    , extInfer = inferIdCell
    , extEval = evalIdCellVal
    , extConv = extOpaqueConv
    , extQuote = quoteIdCell
    , extCtxOp = opCtxOp
    , extPretty = \_ _ -> pretty ("id-cell" :: Text)
    }

checkType :: Term -> TC Term
checkType t = do
  (t', v) <- infer t
  case v of
    VU _ -> pure t'
    _ -> do
      ctx <- getCtx
      throwError (NotAType (quote (ctxSize ctx) v))

{-# NOINLINE formedAtMemoRef #-}
formedAtMemoRef :: IORef (HS.HashSet (Int, Int))
formedAtMemoRef = unsafePerformIO (newIORef HS.empty)

formedAtMemoKey :: Int -> Term -> (Int, Int)
formedAtMemoKey k tm =
  unsafePerformIO $ do
    sn <- makeStableName tm
    pure (k, hashStableName sn)

checkCellTypeFormedAt :: Int -> Term -> TC Term
checkCellTypeFormedAt k tm = do
  let key = formedAtMemoKey k tm
  if lookupFormedAtMemo key
    then pure tm
    else do
      r <- checkCellTypeFormedAtBody k tm
      _ <- pure (insertFormedAtMemo key)
      pure r

lookupFormedAtMemo :: (Int, Int) -> Bool
lookupFormedAtMemo key =
  unsafePerformIO (HS.member key <$> readIORef formedAtMemoRef)

insertFormedAtMemo :: (Int, Int) -> ()
insertFormedAtMemo key =
  unsafePerformIO (modifyIORef formedAtMemoRef (HS.insert key))

checkCellTypeFormedAtBody :: Int -> Term -> TC Term
checkCellTypeFormedAtBody 0 a = checkType a
checkCellTypeFormedAtBody k tm = do
  ctx <- getCtx
  case tm of
    ExtTerm tag [nArg, src, tgt]
      | tag == cellTypeTag -> do
          d <- readDim nArg
          unless (d == k) $
            throwError (InternalError ("expected cell type at dimension " <> pack (show k)))
          mapM_ (checkCellTypeFormedAt (k - 1)) (nub (validationLeaves src ++ [tgt]))
          pure tm
    _ -> throwError (NotAType (quote (ctxSize ctx) (eval (ctxEnv ctx) tm)))

cellTypeValue :: Int -> Term -> Term -> TC Val
cellTypeValue n source target = do
  ctx <- getCtx
  let env = ctxEnv ctx
  pure (VExt cellTypeTag [dimVal n, eval env source, eval env target])

checkCellType :: ExtTag -> [Term] -> Val -> TC Term
checkCellType tag args ty = case args of
  [nArg, source, target] -> do
    n <- readDim nArg
    ctx <- getCtx
    case n of
      0 -> do
        a' <- checkType source
        unless (conv (ctxSize ctx) (eval (ctxEnv ctx) a') (eval (ctxEnv ctx) target)) $
          throwError
            TypeMismatch
              { expected = target
              , got = source
              , context = ctx
              }
        let cellTy = VExt cellTypeTag [dimVal 0, eval (ctxEnv ctx) a', eval (ctxEnv ctx) a']
        case ty of
          VU _ -> pure (cellType 0 a' a')
          _ -> do
            unless (conv (ctxSize ctx) cellTy ty) $
              throwError
                TypeMismatch
                  { expected = quote (ctxSize ctx) ty
                  , got = cellType 0 a' a'
                  , context = ctx
                  }
            pure (cellType 0 a' a')
      _ -> do
        let subs = nub (validationLeaves source ++ [target])
        norms <- mapM (checkCellTypeFormedAt (n - 1)) subs
        let tgt' = case lookup target (zip subs norms) of
              Just t' -> t'
              Nothing -> target
        case ty of
          VU _ -> pure (cellType n source tgt')
          _ -> do
            cellTy <- cellTypeValue n source tgt'
            unless (conv (ctxSize ctx) cellTy ty) $
              throwError
                TypeMismatch
                  { expected = quote (ctxSize ctx) ty
                  , got = cellType n source tgt'
                  , context = ctx
                  }
            pure (cellType n source tgt')
  _ ->
    throwError (ExtensionError tag ("cell-type expects [n,source,target], got " <> pack (show (length args))))

inferCellType :: ExtTag -> [Term] -> TC (Term, Val)
inferCellType tag args = case args of
  [nArg, source, target] -> do
    n <- readDim nArg
    tm <-
      case n of
        0 -> do
          a' <- checkType source
          ctx <- getCtx
          unless (conv (ctxSize ctx) (eval (ctxEnv ctx) a') (eval (ctxEnv ctx) target)) $
            throwError
              TypeMismatch
                { expected = target
                , got = source
                , context = ctx
                }
          pure (cellType 0 a' a')
        _ -> do
          let subs = nub (validationLeaves source ++ [target])
          norms <- mapM (checkCellTypeFormedAt (n - 1)) subs
          let tgt' = case lookup target (zip subs norms) of
                Just t' -> t'
                Nothing -> target
          pure (cellType n source tgt')
    pure (tm, VU LZero)
  _ ->
    throwError (ExtensionError tag ("cell-type expects [n,source,target], got " <> pack (show (length args))))

buildPiType :: Lvl -> [Val] -> Val -> Val
buildPiType _ [] cod = cod
buildPiType lvl [aVal] cod =
  VPi aVal (Closure ([], Pi (Name (pack "op-x")) (quoteCellTypeSpine lvl aVal) (quoteCellTypeSpine lvl cod)))
buildPiType lvl (aVal : rest) cod =
  VPi aVal (Closure ([], Pi (Name (pack "op-x")) (quoteCellTypeSpine lvl aVal) (quotePiBody lvl rest cod)))

quotePiBody :: Lvl -> [Val] -> Val -> Term
quotePiBody lvl [] cod = quoteCellTypeSpine lvl cod
quotePiBody lvl [bVal] cod = Pi (Name (pack "op-x")) (quoteCellTypeSpine lvl bVal) (quoteCellTypeSpine lvl cod)
quotePiBody lvl (bVal : rest) cod =
  Pi (Name (pack "op-x")) (quoteCellTypeSpine lvl bVal) (quotePiBody lvl rest cod)

collectPiDomains :: Val -> ([Val], Val)
collectPiDomains (VPi aVal (Closure (env, Pi _ _ cTerm))) =
  let restVal = eval (aVal : env) cTerm
      (rest, cod) = collectPiDomains restVal
   in (aVal : rest, cod)
collectPiDomains v = ([], v)

readCellType :: Int -> Val -> TC (Val, Val)
readCellType wantDim v = do
  ctx <- getCtx
  case v of
    VExt tag [nVal, srcV, tgtV]
      | tag == cellTypeTag
      , Just d <- readDimVal nVal
      , d == wantDim ->
          pure (srcV, tgtV)
    _ -> throwError (NotAType (quote (ctxSize ctx) v))

checkCellIntro :: ExtTag -> [Term] -> Val -> TC Term
checkCellIntro tag args ty = case args of
  [nArg, filler] -> do
    n <- readDim nArg
    ctx <- getCtx
    case n of
      0 -> do
        (_, tgtV) <- readCellType 0 ty
        filler' <- check filler tgtV
        pure (cell 0 filler')
      _ -> do
        case ty of
          VExt tyTag [nVal, srcV, tgtV]
            | tyTag == cellTypeTag
            , Just d <- readDimVal nVal
            , d == n ->
                case endpointLeafVals srcV of
                  [aVal, bVal] -> do
                    let ctxLvl = ctxSize ctx
                        dom = quoteCellTypeSpine ctxLvl bVal
                        cod = quoteCellTypeSpine ctxLvl tgtV
                        arr =
                          VPi aVal
                            ( Closure
                                ( []
                                , Pi (Name (pack "y")) dom cod
                                )
                            )
                    filler' <- check filler arr
                    pure (cell n filler')
                  _ -> do
                    let leafTypes = endpointLeafVals srcV
                        arr = buildPiType (ctxSize ctx) leafTypes tgtV
                    filler' <- check filler arr
                    pure (cell n filler')
          _ -> do
            throwError (NotAType (quote (ctxSize ctx) ty))
  _ ->
    throwError (ExtensionError tag ("cell expects [n,filler], got " <> pack (show (length args))))

inferCellIntro :: ExtTag -> [Term] -> TC (Term, Val)
inferCellIntro tag args = case args of
  [nArg, filler] -> do
    n <- readDim nArg
    (filler', fillerTy) <- infer filler
    case n of
      0 -> pure (cell 0 filler', VExt cellTypeTag [dimVal 0, fillerTy, fillerTy])
      _ -> do
        (domainVals, codVal) <- pure (collectPiDomains fillerTy)
        let srcV = valueFromLeaves domainVals
            nVal = dimVal n
        pure (cell n filler', VExt cellTypeTag [nVal, srcV, codVal])
  _ ->
    throwError (ExtensionError tag ("cell expects [n,filler], got " <> pack (show (length args))))

inferAsCellAt :: Int -> Term -> TC (Term, Val)
inferAsCellAt 0 t = do
  (t', v) <- infer t
  case v of
    VExt tag [nVal, aVal, bVal]
      | tag == cellTypeTag
      , Just 0 <- readDimVal nVal ->
          pure (t', VExt cellTypeTag [dimVal 0, aVal, bVal])
    _ -> pure (t', VExt cellTypeTag [dimVal 0, v, v])
inferAsCellAt n t = do
  ctx <- getCtx
  (t', v) <- infer t
  case v of
    VExt tag [nVal, _, _]
      | tag == cellTypeTag
      , Just d <- readDimVal nVal
      , d == n ->
          pure (t', v)
    _ -> throwError (NotAType (quote (ctxSize ctx) v))

checkCellEndpoints :: ExtTag -> [Term] -> Val -> TC Term
checkCellEndpoints tag args ty = case args of
  [nArg, source, target] -> do
    n <- readDim nArg
    unless (n >= 1) $
      throwError (ExtensionError tag "cell-endpoints requires dimension >= 1")
    ctx <- getCtx
    leafTerms <- pure (endpointLeafTerms source)
    endpointResults <- mapM (inferAsCellAt (n - 1)) leafTerms
    (targetTerm, _) <- inferAsCellAt (n - 1) target
    let endpointTerms = map fst endpointResults
        endpointVals = map snd endpointResults
        srcTerm = treeFromLeaves endpointTerms
        refVal = case endpointVals of
          (v : _) -> v
          [] -> error "cell-endpoints: empty source tree"
        cellTy =
          VExt cellEndpointsTag
            [ dimVal n
            , eval (ctxEnv ctx) srcTerm
            , eval (ctxEnv ctx) targetTerm
            ]
    unless (conv (ctxSize ctx) cellTy ty) $
      throwError
        TypeMismatch
          { expected = quote (ctxSize ctx) ty
          , got = cellEndpoints n srcTerm targetTerm
          , context = ctx
          }
    mapM_ (matchEndpointTypes refVal) (drop 1 endpointVals)
    pure (cellEndpoints n srcTerm targetTerm)
  _ ->
    throwError
      ( ExtensionError
          tag
          ("cell-endpoints expects [n,source,target], got " <> pack (show (length args)))
      )

matchEndpointTypes :: Val -> Val -> TC ()
matchEndpointTypes ref v = do
  ctx <- getCtx
  unless (conv (ctxSize ctx) ref v) $
    throwError (InternalError "opetopic endpoint frame mismatch")

inferCellEndpoints :: ExtTag -> [Term] -> TC (Term, Val)
inferCellEndpoints tag args = case args of
  [nArg, source, target] -> do
    n <- readDim nArg
    unless (n >= 1) $
      throwError (ExtensionError tag "cell-endpoints requires dimension >= 1")
    ctx <- getCtx
    leafTerms <- pure (endpointLeafTerms source)
    endpointResults <- mapM (inferAsCellAt (n - 1)) leafTerms
    (targetTerm, _) <- inferAsCellAt (n - 1) target
    let endpointTerms = map fst endpointResults
        srcTerm = treeFromLeaves endpointTerms
        tm = cellEndpoints n srcTerm targetTerm
        endpoints =
          VExt cellEndpointsTag
            [ dimVal n
            , eval (ctxEnv ctx) srcTerm
            , eval (ctxEnv ctx) targetTerm
            ]
    pure (tm, endpoints)
  _ ->
    throwError
      ( ExtensionError
          tag
          ("cell-endpoints expects [n,source,target], got " <> pack (show (length args)))
      )

checkIdCell :: ExtTag -> [Term] -> Val -> TC Term
checkIdCell tag args ty = case args of
  [nArg, x] -> do
    n <- readDim nArg
    unless (n >= 1) $
      throwError (ExtensionError tag "id-cell requires dimension >= 1")
    ctx <- getCtx
    (x', _) <- inferAsCellAt (n - 1) x
    let src = degenerateTree x'
        endpointTy =
          VExt cellEndpointsTag
            [ dimVal n
            , eval (ctxEnv ctx) src
            , eval (ctxEnv ctx) x'
            ]
    unless (conv (ctxSize ctx) endpointTy ty) $
      throwError
        TypeMismatch
          { expected = quote (ctxSize ctx) ty
          , got = idCellAt n x'
          , context = ctx
          }
    pure (idCellAt n x')
  _ ->
    throwError (ExtensionError tag ("id-cell expects [n,x], got " <> pack (show (length args))))

inferIdCell :: ExtTag -> [Term] -> TC (Term, Val)
inferIdCell tag args = case args of
  [nArg, x] -> do
    n <- readDim nArg
    unless (n >= 1) $
      throwError (ExtensionError tag "id-cell requires dimension >= 1")
    ctx <- getCtx
    (x', _) <- inferAsCellAt (n - 1) x
    let src = degenerateTree x'
        tm = idCellAt n x'
        ty =
          VExt cellEndpointsTag
            [ dimVal n
            , eval (ctxEnv ctx) src
            , eval (ctxEnv ctx) x'
            ]
    pure (tm, ty)
  _ ->
    throwError (ExtensionError tag ("id-cell expects [n,x], got " <> pack (show (length args))))

convCellType :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convCellType n tag1 args1 tag2 args2
  | tag1 == cellTypeTag && tag2 == cellTypeTag =
      case (args1, args2) of
        ([d1, s1, t1], [d2, s2, t2]) ->
          case (readDimVal d1, readDimVal d2) of
            (Just k1, Just k2)
              | k1 == k2
              , conv n d1 d2
              , degenerateCellSource n s1 t1
              , degenerateCellSource n s2 t2 ->
                  convFirstLeaves n s1 s2 && convCellTypeTargets k1 n t1 t2
            _ ->
              conv n d1 d2 && convTree n s1 s2 && conv n t1 t2
        _ -> False
convCellType _ _ _ _ _ = False

-- | A degenerate cell-type frame: every source leaf equals the target.
-- Uses spine comparison only (no 'conv') so 'convCellType' cannot recurse infinitely.
degenerateCellSource :: Lvl -> Val -> Val -> Bool
degenerateCellSource _ s t =
  case endpointLeafVals s of
    [u, v] -> sameCellTypeHead u v && sameCellTypeHead u t
    [u] -> sameCellTypeHead u t
    _ -> False

convFirstLeaves :: Lvl -> Val -> Val -> Bool
convFirstLeaves n s1 s2 =
  case (endpointLeafVals s1, endpointLeafVals s2) of
    (u : _, v : _) -> conv n u v
    _ -> True

-- | Compare degenerate cell-type towers by their shared target spine.
convCellTypeTargets :: Int -> Lvl -> Val -> Val -> Bool
convCellTypeTargets 0 n t1 t2 = conv n t1 t2
convCellTypeTargets k n t1 t2 =
  case (t1, t2) of
    (VExt tag1 [d1, _, tg1], VExt tag2 [d2, _, tg2])
      | tag1 == cellTypeTag
      , tag2 == cellTypeTag
      , Just kd1 <- readDimVal d1
      , Just kd2 <- readDimVal d2
      , kd1 == k
      , kd2 == k
      , conv n d1 d2 ->
          convCellTypeTargets (k - 1) n tg1 tg2
    _ -> conv n t1 t2

convCell :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convCell n tag1 args1 tag2 args2
  | tag1 == cellTag && tag2 == cellTag =
      case (args1, args2) of
        ([d1, f1], [d2, f2]) -> conv n d1 d2 && conv n f1 f2
        _ -> False
convCell _ _ _ _ _ = False

convCellEndpoints :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convCellEndpoints n tag1 args1 tag2 args2
  | tag1 == cellEndpointsTag && tag2 == cellEndpointsTag =
      case (args1, args2) of
        ([d1, s1, t1], [d2, s2, t2]) ->
          case (readDimVal d1, readDimVal d2) of
            (Just k1, Just k2)
              | k1 == k2
              , conv n d1 d2
              , degenerateCellSource n s1 t1
              , degenerateCellSource n s2 t2 ->
                  convFirstLeaves n s1 s2 && convCellTypeTargets k1 n t1 t2
            _ ->
              conv n d1 d2 && convTree n s1 s2 && conv n t1 t2
        _ -> False
convCellEndpoints _ _ _ _ _ = False

convTree :: Lvl -> Val -> Val -> Bool
convTree n v1 v2 =
  let leaves1 = endpointLeafVals v1
      leaves2 = endpointLeafVals v2
   in length leaves1 == length leaves2
        && and (zipWith (conv n) leaves1 leaves2)

evalCellTypeVal :: ExtTag -> [Val] -> Val
evalCellTypeVal _ args = case args of
  [d, src, tgt] -> VExt cellTypeTag [d, src, tgt]
  _ -> error "cell-type eval arity"

quoteCellType :: Lvl -> ExtTag -> [Term] -> Term
quoteCellType _ _ [n, src, tgt] = ExtTerm cellTypeTag [n, src, tgt]
quoteCellType _ tag args = ExtTerm tag args

evalCellVal :: ExtTag -> [Val] -> Val
evalCellVal _ args = case args of
  [d, filler] -> VExt cellTag [d, filler]
  _ -> error "cell eval arity"

quoteCell :: Lvl -> ExtTag -> [Term] -> Term
quoteCell _ _ [n, filler] = ExtTerm cellTag [n, filler]
quoteCell _ tag args = ExtTerm tag args

evalCellEndpointsVal :: ExtTag -> [Val] -> Val
evalCellEndpointsVal _ args = case args of
  [d, src, tgt] -> VExt cellEndpointsTag [d, src, tgt]
  _ -> error "cell-endpoints eval arity"

quoteCellEndpoints :: Lvl -> ExtTag -> [Term] -> Term
quoteCellEndpoints _ _ [n, src, tgt] = ExtTerm cellEndpointsTag [n, src, tgt]
quoteCellEndpoints _ tag args = ExtTerm tag args

evalIdCellVal :: ExtTag -> [Val] -> Val
evalIdCellVal _ args = case args of
  [d, x] -> VExt idCellTag [d, x]
  _ -> error "id-cell eval arity"

quoteIdCell :: Lvl -> ExtTag -> [Term] -> Term
quoteIdCell _ _ [n, x] = ExtTerm idCellTag [n, x]
quoteIdCell _ tag args = ExtTerm tag args
