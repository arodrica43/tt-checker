-- | Book HoTT test suite (Phase 10).
module Test.HoTT.Spec (spec) where

import qualified Test.HoTT.Classical as Classical
import qualified Test.HoTT.Smoke as Smoke
import Test.Hspec

spec :: Spec
spec = do
  Smoke.spec
  Classical.spec
