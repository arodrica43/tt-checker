-- | Opetopic type theory test suite (Phase 10).
module Test.Opetopic.Spec (spec) where

import qualified Test.Opetopic.Classical as Classical
import qualified Test.Opetopic.Smoke as Smoke
import Test.Hspec

spec :: Spec
spec = do
  Smoke.spec
  Classical.spec
