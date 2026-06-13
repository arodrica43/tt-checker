-- | Cubical type theory test suite (Phase 10).
module Test.Cubical.Spec (spec) where

import qualified Test.Cubical.Classical as Classical
import qualified Test.Cubical.Smoke as Smoke
import Test.Hspec

spec :: Spec
spec = do
  Smoke.spec
  Classical.spec
