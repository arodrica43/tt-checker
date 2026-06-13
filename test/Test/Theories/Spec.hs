-- | Theory assembly and loader tests.
module Test.Theories.Spec where

import Ext.Interface (registeredExtensions)
import Test.Hspec
import Theories.Loader
  ( TheoryName (..)
  , allTheoryNames
  , loadTheory
  , parseTheoryName
  , showTheoryName
  , theoryUsesCubical
  , theoryUsesOpetopic
  )

spec :: Spec
spec = describe "Theories.Loader" $ do
  it "parses all shipped theory names" $ do
    mapM_ (\name -> parseTheoryName (showTheoryName name) `shouldBe` Just name) allTheoryNames

  it "loads each theory independently" $
    mapM_ loadTheory allTheoryNames

  it "leaves MLTT with no registered extensions" $ do
    loadTheory TheoryMLTT
    exts <- registeredExtensions
    length exts `shouldBe` 0

  it "registers extensions for modal theory" $ do
    loadTheory TheoryModal
    exts <- registeredExtensions
    length exts `shouldSatisfy` (> 0)

  it "registers extensions for dc-HoTT" $ do
    loadTheory TheoryDcHoTT
    exts <- registeredExtensions
    length exts `shouldSatisfy` (> 10)

  it "never combines cubical and opetopic in one theory id" $ do
    allTheoryNames
      `shouldSatisfy` all (\name -> not (theoryUsesCubical name && theoryUsesOpetopic name))
