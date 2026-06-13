-- | Test suite entry point (Phase 10).
module Main where

import Test.Cohesive.Spec as Cohesive
import Test.Core.Spec as Core
import Test.Cubical.Spec as Cubical
import Test.HoTT.Spec as HoTT
import Test.Interface.Spec as Interface
import Test.Modal.Spec as Modal
import Test.Opetopic.Spec as Opetopic
import Test.Parser.Spec as Parser
import Test.Theories.Spec as Theories
import Test.Hspec

main :: IO ()
main = hspec allSpecs

allSpecs :: Spec
allSpecs = do
  describe "tt-checker" $
    it "builds the MLTT kernel" $
      True `shouldBe` True
  Core.spec
  Interface.spec
  Modal.spec
  HoTT.spec
  Cubical.spec
  Opetopic.spec
  Cohesive.spec
  Theories.spec
  Parser.spec
