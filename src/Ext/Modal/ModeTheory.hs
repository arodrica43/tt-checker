-- | Mode category M: modes, morphisms, and 2-cells.
--
-- Corresponds to Gratzer, Kavvos, Nuyts, Birkedal (2020) multimodal DTT.
--
-- Dependencies: 'Core.Context', 'Core.TC'.
module Ext.Modal.ModeTheory
  ( Mode (..)
  , Modality (..)
  , ModeCell (..)
  , ModeTheory (..)
  , modeNameText
  , modalityNameText
  , s4ModeTheory
  , s4BoxModality
  , crispModeTheory
  , flatModeTheory
  , validateModeTheory
  ) where

import Control.Monad (when)
import Core.Context (Ctx)
import Control.Monad.Except (throwError)
import Core.Error (TypeError (..))
import Core.TC (TC)
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text, pack)

-- | A mode object in the mode category.
newtype Mode = Mode Text
  deriving (Eq, Ord, Show)

-- | A modality @μ : m → n@.
data Modality = Modality
  { modalSrc :: !Mode
  , modalTgt :: !Mode
  , modalName :: !Text
  }
  deriving (Eq, Ord, Show)

-- | A 2-cell between modalities.
data ModeCell = ModeCell
  { cellSrc :: !Modality
  , cellTgt :: !Modality
  }
  deriving (Eq, Ord, Show)

-- | A mode theory: objects, modalities, 2-cells, and operations.
data ModeTheory = ModeTheory
  { modes :: !(Set Mode)
  , modalities :: !(Set Modality)
  , cells :: !(Set ModeCell)
  , identity :: Mode -> Modality
  , compose :: Modality -> Modality -> Maybe Modality
  , restrict :: Modality -> Ctx -> TC Ctx
  }

modeNameText :: Mode -> Text
modeNameText (Mode t) = t

modalityNameText :: Modality -> Text
modalityNameText = modalName

-- | S4 mode theory: endo □ comonad on a single mode.
s4ModeTheory :: ModeTheory
s4ModeTheory =
  let m = Mode "S4"
      box = s4BoxModality
   in ModeTheory
        { modes = Set.singleton m
        , modalities = Set.singleton box
        , cells = Set.empty
        , identity = \md ->
            Modality {modalSrc = md, modalTgt = md, modalName = pack "id"}
        , compose = composeEndo
        , restrict = \_ ctx -> pure ctx
        }

-- | The □ modality of 's4ModeTheory'.
s4BoxModality :: Modality
s4BoxModality =
  Modality
    { modalSrc = Mode "S4"
    , modalTgt = Mode "S4"
    , modalName = pack "□"
    }

-- | Crisp/cohesive mode theory with two modes.
crispModeTheory :: ModeTheory
crispModeTheory =
  let crisp = Mode "crisp"
      coh = Mode "cohesive"
      flat =
        Modality
          { modalSrc = coh
          , modalTgt = crisp
          , modalName = pack "♭"
          }
      shape =
        Modality
          { modalSrc = crisp
          , modalTgt = coh
          , modalName = pack "ʃ"
          }
   in ModeTheory
        { modes = Set.fromList [crisp, coh]
        , modalities = Set.fromList [flat, shape]
        , cells = Set.empty
        , identity = \md ->
            Modality {modalSrc = md, modalTgt = md, modalName = pack "id"}
        , compose = composeGeneral
        , restrict = \_ ctx -> pure ctx
        }

-- | Flat/affine mode theory: ♭ on a single cohesive mode.
flatModeTheory :: ModeTheory
flatModeTheory =
  let m = Mode "flat"
      flat =
        Modality
          { modalSrc = m
          , modalTgt = m
          , modalName = pack "♭"
          }
   in ModeTheory
        { modes = Set.singleton m
        , modalities = Set.singleton flat
        , cells = Set.empty
        , identity = \md ->
            Modality {modalSrc = md, modalTgt = md, modalName = pack "id"}
        , compose = composeEndo
        , restrict = \_ ctx -> pure ctx
        }

composeEndo :: Modality -> Modality -> Maybe Modality
composeEndo mu nu
  | modalSrc nu == modalTgt mu =
      Just
        Modality
          { modalSrc = modalSrc mu
          , modalTgt = modalTgt nu
          , modalName = modalName mu <> pack ";" <> modalName nu
          }
  | otherwise = Nothing

composeGeneral :: Modality -> Modality -> Maybe Modality
composeGeneral = composeEndo

-- | Validate basic mode-theory well-formedness.
validateModeTheory :: ModeTheory -> TC ()
validateModeTheory mt = do
  let ids = map (identity mt) (Set.toList (modes mt))
  when (null ids) $
    throwError (InternalError "mode theory has no modes")
  mapM_ (checkModInModes mt) (Set.toList (modalities mt))
  where
    checkModInModes theory mu =
      unlessMode
        ( Set.member (modalSrc mu) (modes theory)
            && Set.member (modalTgt mu) (modes theory)
        )
        ("modality out of range: " <> pack (show mu))

    unlessMode True _ = pure ()
    unlessMode False msg = throwError (InternalError msg)
