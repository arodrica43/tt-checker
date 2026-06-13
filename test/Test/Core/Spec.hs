-- | MLTT kernel and classical MLTT test suite (Phase 10).
module Test.Core.Spec (spec) where

import qualified Test.Core.Classical as Classical
import qualified Test.Core.Smoke as Smoke
import Test.Hspec

spec :: Spec
spec = do
  Smoke.spec
  Classical.spec
