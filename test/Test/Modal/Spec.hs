-- | Modal type theory test suite (Phase 10).
module Test.Modal.Spec (spec) where

import qualified Test.Modal.Classical as Classical
import qualified Test.Modal.Smoke as Smoke
import Test.Hspec

spec :: Spec
spec = do
  Smoke.spec
  Classical.spec
