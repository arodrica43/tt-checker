-- | Cohesive mode theory: ♭, ʃ, ♯, ℑ, & and adjunctions.
--
-- Corresponds to Schreiber (2013); Shulman (2018).
--
-- Dependencies: 'Ext.Modal.ModeTheory'.
--
-- Known limitations: context restriction delegates to 'Ext.Modal.Context';
-- adjunction 2-cells are recorded but not yet exposed as checkable terms.
module Ext.Cohesive.ModeTheory
  ( abstractMode
  , concreteMode
  , shapeModality
  , flatModality
  , sharpModality
  , infShapeModality
  , infFlatModality
  , cohesiveModeTheory
  , cohesiveModalities
  ) where

import Ext.Modal.Context (restrictKernelCtx)
import Ext.Modal.ModeTheory
  ( Mode (..)
  , ModeCell (..)
  , ModeTheory (..)
  , Modality (..)
  )
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (pack)

abstractMode :: Mode
abstractMode = Mode "abstract"

concreteMode :: Mode
concreteMode = Mode "concrete"

shapeModality :: Modality
shapeModality =
  Modality
    { modalSrc = abstractMode
    , modalTgt = concreteMode
    , modalName = pack "ʃ"
    }

flatModality :: Modality
flatModality =
  Modality
    { modalSrc = concreteMode
    , modalTgt = abstractMode
    , modalName = pack "♭"
    }

sharpModality :: Modality
sharpModality =
  Modality
    { modalSrc = concreteMode
    , modalTgt = concreteMode
    , modalName = pack "♯"
    }

infShapeModality :: Modality
infShapeModality =
  Modality
    { modalSrc = abstractMode
    , modalTgt = concreteMode
    , modalName = pack "ℑ"
    }

infFlatModality :: Modality
infFlatModality =
  Modality
    { modalSrc = concreteMode
    , modalTgt = abstractMode
    , modalName = pack "&"
    }

cohesiveModalities :: Set Modality
cohesiveModalities =
  Set.fromList
    [ shapeModality
    , flatModality
    , sharpModality
    , infShapeModality
    , infFlatModality
    ]

-- | Cohesive mode theory **M_coh** (Schreiber; Shulman).
--
-- Adjunctions: @ʃ ⊣ ♭ ⊣ ♯@ and @ℑ ⊣ &@, with @ʃ ∘ ℑ@ the de Rham shape composite.
cohesiveModeTheory :: ModeTheory
cohesiveModeTheory =
  let mt = cohesiveModeTheoryBody
   in mt {restrict = \mu ctx -> restrictKernelCtx mt mu ctx}

cohesiveModeTheoryBody :: ModeTheory
cohesiveModeTheoryBody =
  let idMod md =
        Modality {modalSrc = md, modalTgt = md, modalName = pack "id"}
      shapeFlat = mustCompose shapeModality flatModality
      flatShape = mustCompose flatModality shapeModality
      infShapeFlat = mustCompose infShapeModality infFlatModality
      flatInfShape = mustCompose infFlatModality infShapeModality
   in ModeTheory
        { modes = Set.fromList [abstractMode, concreteMode]
        , modalities = cohesiveModalities
        , cells =
            Set.fromList
              [ ModeCell {cellSrc = shapeFlat, cellTgt = idMod abstractMode}
              , ModeCell {cellSrc = idMod concreteMode, cellTgt = flatShape}
              , ModeCell {cellSrc = infShapeFlat, cellTgt = idMod abstractMode}
              , ModeCell {cellSrc = idMod concreteMode, cellTgt = flatInfShape}
              ]
        , identity = idMod
        , compose = composeCohesive
        , restrict = \_ _ -> error "cohesiveModeTheory.restrict: use cohesiveModeTheory"
        }

mustCompose :: Modality -> Modality -> Modality
mustCompose mu nu =
  case composeCohesive mu nu of
    Just composed -> composed
    Nothing ->
      error
        ( "cohesiveModeTheory: expected composable modalities "
            <> show mu
            <> " and "
            <> show nu
        )

composeCohesive :: Modality -> Modality -> Maybe Modality
composeCohesive mu nu
  | modalSrc nu == modalTgt mu =
      Just
        Modality
          { modalSrc = modalSrc mu
          , modalTgt = modalTgt nu
          , modalName = modalName mu <> pack ";" <> modalName nu
          }
  | otherwise = Nothing
