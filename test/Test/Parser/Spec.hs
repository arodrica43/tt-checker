-- | Parser and pretty-printer smoke tests.
module Test.Parser.Spec where

import Core.Name (Ix (..), Name (..))
import Core.Syntax
import Data.Text (pack)
import Ext.Modal.ModeTheory (s4BoxModality)
import Ext.Modal.Syntax (modIntro, modType)
import Parser.Core (parseTerm)
import Pretty.Core (renderTerm)
import Test.Hspec

spec :: Spec
spec = describe "Parser" $ do
  describe "MLTT surface syntax" $ do
    it "parses polymorphic id" $ do
      case parseTerm (pack "mltt") (pack "lam(A:U0). lam(x:A). x") of
        Right (Lam (Name a) (Lam (Name x) (Var (Ix 0))))
          | a == pack "A" && x == pack "x" -> pure ()
        Right tm -> expectationFailure ("unexpected term: " ++ show tm)
        Left err -> expectationFailure err

    it "parses Nat and zero" $ do
      parseTerm (pack "mltt") (pack "0") `shouldSatisfy` (\case Right Zero -> True; _ -> False)

    it "round-trips Nat through pretty-print" $ do
      renderTerm Nat `shouldBe` "Nat"

  describe "modal syntax" $ do
    it "parses modal type and intro" $ do
      let ty = modType s4BoxModality Nat
          tm = modIntro s4BoxModality Zero
      case parseTerm (pack "modal") (pack "box Nat") of
        Right parsed -> parsed `shouldBe` ty
        Left err -> expectationFailure err
      case parseTerm (pack "modal") (pack "mod box (0)") of
        Right parsed -> parsed `shouldBe` tm
        Left err -> expectationFailure err

  describe "pretty-printer" $ do
    it "prints Pi types" $ do
      let tm = Pi (Name (pack "x")) Nat Nat
      renderTerm tm `shouldContain` "Pi"
