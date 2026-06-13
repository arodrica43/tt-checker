-- | Axiomatic HoTT: univalence and function extensionality.
--
-- Corresponds to The Univalent Foundations Program (2013) Chapters 2–4.
--
-- Dependencies: 'Ext.Interface', 'Core.Check'.
--
-- Known limitations: axioms are opaque (no computational rules).
module Ext.HoTT.Axiomatic
  ( uaTag
  , funextTag
  , equivTypeTag
  , idEquivTag
  , uaTerm
  , funextTerm
  , equivType
  , idEquiv
  , univalenceAxiom
  , funextAxiom
  , axiomaticExtensions
  , registerAxiomaticExtensions
  ) where

import Control.Monad (unless)
import Control.Monad.Except (throwError)
import Core.Check (check, infer)
import Core.Context (ctxEnv, ctxSize)
import Core.Conv (conv)
import Core.Error (TypeError (..))
import Core.Eval (eval, instCl)
import Core.Name (Ix (..), Lvl (..), Name (..))
import Core.Quote (quote)
import Core.Syntax (ExtTag (..), Term (..))
import Core.TC (TC, getCtx)
import Core.Univ (Level (..))
import Core.Value (Closure (..), Val (..))
import Data.Text (Text, pack)
import Ext.Interface
  ( TheoryExtension (..)
  , extNotInferrable
  , extOpaqueConv
  , registerExtension
  )
import Prettyprinter (pretty, (<+>))

uaTag :: ExtTag
uaTag = ExtTag "hott:ua"

funextTag :: ExtTag
funextTag = ExtTag "hott:funext"

equivTypeTag :: ExtTag
equivTypeTag = ExtTag "hott:equiv-type"

idEquivTag :: ExtTag
idEquivTag = ExtTag "hott:id-equiv"

uaTerm :: Term -> Term
uaTerm e = ExtTerm uaTag [e]

funextTerm :: Term -> Term -> Term -> Term
funextTerm f g h = ExtTerm funextTag [f, g, h]

equivType :: Term -> Term -> Term
equivType a b = ExtTerm equivTypeTag [a, b]

idEquiv :: Term -> Term
idEquiv a = ExtTerm idEquivTag [a]

univalenceAxiom :: TheoryExtension
univalenceAxiom = uaExtension

funextAxiom :: TheoryExtension
funextAxiom = funextExtension

axiomaticExtensions :: [TheoryExtension]
axiomaticExtensions =
  [ equivTypeExtension
  , idEquivExtension
  , uaExtension
  , funextExtension
  ]

registerAxiomaticExtensions :: IO ()
registerAxiomaticExtensions = mapM_ registerExtension axiomaticExtensions

equivTypeExtension :: TheoryExtension
equivTypeExtension =
  TheoryExtension
    { extTag = equivTypeTag
    , extCheck = checkEquivType
    , extInfer = inferEquivType
    , extEval = \_ args -> case args of [a, b] -> vEquivType a b; _ -> VExt equivTypeTag args
    , extConv = convEquivType
    , extQuote = quoteEquivType
    , extCtxOp = const (pure . id)
    , extPretty = \_ args -> case args of [a, b] -> pretty ("Equiv" :: Text) <+> a <+> b; _ -> pretty ("Equiv" :: Text)
    }

idEquivExtension :: TheoryExtension
idEquivExtension =
  TheoryExtension
    { extTag = idEquivTag
    , extCheck = checkIdEquiv
    , extInfer = inferIdEquiv
    , extEval = \_ args -> case args of [a] -> vIdEquiv a; _ -> VExt idEquivTag args
    , extConv = convIdEquiv
    , extQuote = quoteIdEquiv
    , extCtxOp = const (pure . id)
    , extPretty = \_ args -> case args of [a] -> pretty ("idEquiv" :: Text) <+> a; _ -> pretty ("idEquiv" :: Text)
    }

uaExtension :: TheoryExtension
uaExtension =
  TheoryExtension
    { extTag = uaTag
    , extCheck = checkUa
    , extInfer = extNotInferrable
    , extEval = \_ args -> case args of [e] -> VExt uaTag [e]; _ -> VExt uaTag args
    , extConv = extOpaqueConv
    , extQuote = \_ _ args -> case args of [e] -> uaTerm e; _ -> ExtTerm uaTag args
    , extCtxOp = const (pure . id)
    , extPretty = \_ args -> case args of [e] -> pretty ("ua" :: Text) <+> e; _ -> pretty ("ua" :: Text)
    }

funextExtension :: TheoryExtension
funextExtension =
  TheoryExtension
    { extTag = funextTag
    , extCheck = checkFunext
    , extInfer = extNotInferrable
    , extEval = \_ args -> case args of [f, g, h] -> VExt funextTag [f, g, h]; _ -> VExt funextTag args
    , extConv = extOpaqueConv
    , extQuote = \_ _ args -> case args of [f, g, h] -> funextTerm f g h; _ -> ExtTerm funextTag args
    , extCtxOp = const (pure . id)
    , extPretty = \_ args -> case args of [f, g, h] -> pretty ("funext" :: Text) <+> f <+> g <+> h; _ -> pretty ("funext" :: Text)
    }

vEquivType :: Val -> Val -> Val
vEquivType a b = VExt equivTypeTag [a, b]

vIdEquiv :: Val -> Val
vIdEquiv a = VExt idEquivTag [a]

checkEquivType :: ExtTag -> [Term] -> Val -> TC Term
checkEquivType _ [a, b] ty = do
  a' <- checkType a
  b' <- checkType b
  ctx <- getCtx
  let v = vEquivType (eval (ctxEnv ctx) a') (eval (ctxEnv ctx) b')
  unless (conv (ctxSize ctx) v ty) $
    throwError
      TypeMismatch
        { expected = quote (ctxSize ctx) ty
        , got = equivType a' b'
        , context = ctx
        }
  pure (equivType a' b')
checkEquivType tag args _ =
  throwError (ExtensionError tag ("Equiv expects [A,B], got " <> pack (show (length args))))

inferEquivType :: ExtTag -> [Term] -> TC (Term, Val)
inferEquivType _ [a, b] = do
  a' <- checkType a
  b' <- checkType b
  ctx <- getCtx
  let v = vEquivType (eval (ctxEnv ctx) a') (eval (ctxEnv ctx) b')
  pure (equivType a' b', v)
inferEquivType tag args =
  throwError (ExtensionError tag ("Equiv expects [A,B], got " <> pack (show (length args))))

checkIdEquiv :: ExtTag -> [Term] -> Val -> TC Term
checkIdEquiv _ [a] ty = do
  a' <- checkType a
  ctx <- getCtx
  let v = vIdEquiv (eval (ctxEnv ctx) a')
  unless (conv (ctxSize ctx) v ty) $
    throwError
      TypeMismatch
        { expected = quote (ctxSize ctx) ty
        , got = idEquiv a'
        , context = ctx
        }
  pure (idEquiv a')
checkIdEquiv tag args _ =
  throwError (ExtensionError tag ("idEquiv expects [A], got " <> pack (show (length args))))

inferIdEquiv :: ExtTag -> [Term] -> TC (Term, Val)
inferIdEquiv _ [a] = do
  a' <- checkType a
  ctx <- getCtx
  let v = vIdEquiv (eval (ctxEnv ctx) a')
  pure (idEquiv a', v)
inferIdEquiv tag args =
  throwError (ExtensionError tag ("idEquiv expects [A], got " <> pack (show (length args))))

checkUa :: ExtTag -> [Term] -> Val -> TC Term
checkUa _ [e] ty = do
  (e', equivVal) <- inferEquivWitness e
  (aVal, bVal) <- equivEndpoints equivVal
  ctx <- getCtx
  let pathTy = VId (VU LZero) aVal bVal
  unless (conv (ctxSize ctx) pathTy ty) $
    throwError
      TypeMismatch
        { expected = quote (ctxSize ctx) ty
        , got = uaTerm e'
        , context = ctx
        }
  pure (uaTerm e')
checkUa tag args _ =
  throwError (ExtensionError tag ("ua expects [e], got " <> pack (show (length args))))

checkFunext :: ExtTag -> [Term] -> Val -> TC Term
checkFunext _ [f, g, h] ty = do
  ctx <- getCtx
  (f', fTy) <- infer f
  g' <- check g fTy
  let env = ctxEnv ctx
      fVal = eval env f'
      gVal = eval env g'
  (dom, codCl) <- expectPiVal fTy
  h' <- checkPointwisePath h dom codCl f' g'
  let pathTy = VId fTy fVal gVal
  unless (conv (ctxSize ctx) pathTy ty) $
    throwError
      TypeMismatch
        { expected = quote (ctxSize ctx) ty
        , got = funextTerm f' g' h'
        , context = ctx
        }
  pure (funextTerm f' g' h')
checkFunext tag args _ =
  throwError
    ( ExtensionError
        tag
        ("funext expects [f,g,h], got " <> pack (show (length args)))
    )

checkType :: Term -> TC Term
checkType t = do
  (t', v) <- infer t
  case v of
    VU _ -> pure t'
    _ -> do
      ctx <- getCtx
      throwError (NotAType (quote (ctxSize ctx) v))

inferEquivWitness :: Term -> TC (Term, Val)
inferEquivWitness t = do
  (t', v) <- infer t
  case v of
    VExt tag _ | tag == equivTypeTag || tag == idEquivTag -> pure (t', v)
    _ -> do
      ctx <- getCtx
      throwError (NotAType (quote (ctxSize ctx) v))

equivEndpoints :: Val -> TC (Val, Val)
equivEndpoints (VExt tag args)
  | tag == equivTypeTag, [a, b] <- args = pure (a, b)
  | tag == idEquivTag, [a] <- args = pure (a, a)
equivEndpoints v = do
  ctx <- getCtx
  throwError (InternalError ("expected equivalence value, got " <> pack (show (quote (ctxSize ctx) v))))

expectPiVal :: Val -> TC (Val, Closure Val)
expectPiVal (VPi a cl) = pure (a, cl)
expectPiVal v = do
  ctx <- getCtx
  throwError (NotAFunction (quote (ctxSize ctx) v))

checkPointwisePath :: Term -> Val -> Closure Val -> Term -> Term -> TC Term
checkPointwisePath h dom codCl fTerm gTerm = do
  ctx0 <- getCtx
  let domTerm = quote (ctxSize ctx0) dom
      codTerm =
        quote (ctxSize ctx0) (instCl codCl dom)
      pt =
        Pi
          (Name (pack "x"))
          domTerm
          (Id codTerm (App fTerm (Var (Ix 0))) (App gTerm (Var (Ix 0))))
  ptVal <- evalTerm pt
  check h ptVal
  where
    evalTerm t = do
      ctx <- getCtx
      pure (eval (ctxEnv ctx) t)

convEquivType :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convEquivType n tag1 [a1, b1] tag2 [a2, b2]
  | tag1 == equivTypeTag && tag2 == equivTypeTag =
      conv n a1 a2 && conv n b1 b2
convEquivType _ _ _ _ _ = False

convIdEquiv :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
convIdEquiv n tag1 [a1] tag2 [a2]
  | tag1 == idEquivTag && tag2 == idEquivTag = conv n a1 a2
convIdEquiv _ _ _ _ _ = False

quoteEquivType :: Lvl -> ExtTag -> [Term] -> Term
quoteEquivType _ _ [a, b] = equivType a b
quoteEquivType _ tag args = ExtTerm tag args

quoteIdEquiv :: Lvl -> ExtTag -> [Term] -> Term
quoteIdEquiv _ _ [a] = idEquiv a
quoteIdEquiv _ tag args = ExtTerm tag args
