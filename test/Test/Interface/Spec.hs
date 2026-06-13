-- | Phase 2 tests for the extension interface registry and dispatch.
module Test.Interface.Spec where

import Control.Exception (SomeException, try)
import Core.Check (checkTop, inferTop)
import Core.Context (emptyCtx)
import Core.Error (TypeError (..))
import Core.Eval (evalClosed)
import Core.Name (Lvl (..))
import Core.Quote (quote0)
import Core.Syntax (ExtTag (..), Term (..))
import Core.TC (runTC)
import qualified Core.TC as TC
import Core.Value (Val (..))
import Data.Text (Text, pack)
import Ext.Interface
import Prettyprinter (pretty)
import Test.Hspec

testUnitTag :: ExtTag
testUnitTag = ExtTag "test:unit"

testUnitExtension :: TheoryExtension
testUnitExtension =
  TheoryExtension
    { extTag = testUnitTag
    , extCheck = \tag args ty -> do
        case (args, ty) of
          ([], VUnit) -> pure (ExtTerm tag [])
          _ -> TC.internal (pack "test:unit expects [] : Unit")
    , extInfer = \tag args -> case args of
        [] -> pure (ExtTerm tag [], VUnit)
        _ -> TC.internal (pack "test:unit expects no arguments")
    , extEval = extPassthroughEval
    , extConv = extOpaqueConv
    , extQuote = extPassthroughQuote
    , extCtxOp = \op ctx -> case op of
        PushLock t | t == testUnitTag -> pure (markLock t ctx)
        PopLock t | t == testUnitTag -> pure (unmarkLock t ctx)
        _ -> pure ctx
    , extPretty = \_ _ -> pretty ("test:unit" :: Text)
    }

spec :: Spec
spec = describe "Ext.Interface" $ do
  it "registers and dispatches infer/check for ExtTerm" $
    withExtensions [testUnitExtension] $ do
      case inferTop (ExtTerm testUnitTag []) of
        Right (ExtTerm t [], VUnit) | t == testUnitTag -> pure ()
        other -> expectationFailure ("unexpected infer: " ++ show other)
      case checkTop (ExtTerm testUnitTag []) VUnit of
        Right (ExtTerm t []) | t == testUnitTag -> pure ()
        other -> expectationFailure ("unexpected check: " ++ show other)

  it "evalExt and quoteExt round-trip" $
    withExtensions [testUnitExtension] $ do
      let tm = ExtTerm testUnitTag []
          back = quote0 (evalClosed tm)
      back `shouldBe` tm

  it "convExt uses opaque comparison" $
    withExtensions [testUnitExtension] $ do
      convExt (Lvl 0) testUnitTag [] testUnitTag [] `shouldBe` True
      convExt (Lvl 0) testUnitTag [] (ExtTag "other") [] `shouldBe` False

  it "ctxOpExt pushes and pops lock markers" $
    withExtensions [testUnitExtension] $ do
      case runTC (ctxOpExt (PushLock testUnitTag) emptyCtx) emptyCtx of
        Right ctx1 -> isLocked testUnitTag ctx1 `shouldBe` True
        Left err -> expectationFailure (show err)
      case
        runTC
          ( do
              ctx1 <- ctxOpExt (PushLock testUnitTag) emptyCtx
              ctxOpExt (PopLock testUnitTag) ctx1
          )
          emptyCtx
        of
        Right ctx2 -> isLocked testUnitTag ctx2 `shouldBe` False
        Left err -> expectationFailure (show err)

  it "rejects unknown extension tags" $
    withExtensions [] $
      case inferTop (ExtTerm (ExtTag "missing") []) of
        Left (ExtensionError (ExtTag "missing") _) -> pure ()
        other -> expectationFailure ("expected ExtensionError, got: " ++ show other)

  it "registerExtension rejects duplicate tags" $
    withExtensions [testUnitExtension] $ do
      res <- try (registerExtension testUnitExtension) :: IO (Either SomeException ())
      case res of
        Left _ -> pure ()
        Right _ -> expectationFailure "expected duplicate tag error"
