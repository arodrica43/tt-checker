-- | Central loader for all six shipped type theories.
--
-- Dependencies: 'Theories.MLTT', 'Theories.ModalTT', 'Theories.BookHoTT',
-- 'Theories.CubicalTT', 'Theories.OpTT', 'Theories.DcHoTT'.
--
-- Known limitations: theories are mutually exclusive per session; Cubical and
-- Opetopic cannot be combined (use dc-HoTT instead).
module Theories.Loader
  ( TheoryName (..)
  , allTheoryNames
  , parseTheoryName
  , showTheoryName
  , loadTheory
  , loadTheoryFromArgs
  , ctxForTheory
  , parseFuelFromArgs
  , theoryUsesCubical
  , theoryUsesOpetopic
  , assertTheoryCompatible
  ) where

import Ext.Cubical.Interval (initCubCtx)
import Ext.Modal.Context (initModalCtx)
import Ext.Opetopic.Context (initOpCtx)
import qualified Core.Context as Ctx
import qualified Core.TC as TC
import Data.Char (toLower)
import Data.List (isPrefixOf)
import Data.Text (Text, pack, unpack)
import Ext.Interface (registeredExtensions)
import Theories.BookHoTT (bookHoTTTheory)
import Theories.CubicalTT (cubicalTheory)
import Theories.DcHoTT (dcHoTTTheory)
import Theories.MLTT (mlttTheory)
import Theories.ModalTT (modalS4)
import Theories.OpTT (opetopicTheory)

data TheoryName
  = TheoryMLTT
  | TheoryModal
  | TheoryBookHoTT
  | TheoryCubical
  | TheoryOpetopic
  | TheoryDcHoTT
  deriving (Eq, Ord, Show, Enum, Bounded)

allTheoryNames :: [TheoryName]
allTheoryNames = [minBound .. maxBound]

showTheoryName :: TheoryName -> Text
showTheoryName = \case
  TheoryMLTT -> pack "mltt"
  TheoryModal -> pack "modal"
  TheoryBookHoTT -> pack "book-hott"
  TheoryCubical -> pack "cubical"
  TheoryOpetopic -> pack "opetopic"
  TheoryDcHoTT -> pack "dc-hott"

parseTheoryName :: Text -> Maybe TheoryName
parseTheoryName t =
  case map toLower (unpack t) of
    "mltt" -> Just TheoryMLTT
    "modal" -> Just TheoryModal
    "book-hott" -> Just TheoryBookHoTT
    "hott" -> Just TheoryBookHoTT
    "bookhott" -> Just TheoryBookHoTT
    "cubical" -> Just TheoryCubical
    "op" -> Just TheoryOpetopic
    "opetopic" -> Just TheoryOpetopic
    "dc-hott" -> Just TheoryDcHoTT
    "dc" -> Just TheoryDcHoTT
    "dchott" -> Just TheoryDcHoTT
    _ -> Nothing

theoryUsesCubical :: TheoryName -> Bool
theoryUsesCubical = \case
  TheoryCubical -> True
  TheoryDcHoTT -> True
  _ -> False

theoryUsesOpetopic :: TheoryName -> Bool
theoryUsesOpetopic = \case
  TheoryOpetopic -> True
  _ -> False

assertTheoryCompatible :: TheoryName -> IO ()
assertTheoryCompatible name
  | theoryUsesCubical name && theoryUsesOpetopic name =
      error
        ( "Opetopic TT and Cubical TT cannot be loaded in the same session. "
            <> "Use dc-HoTT for the cohesive combination."
        )
  | otherwise = pure ()

loadTheory :: TheoryName -> IO ()
loadTheory name = do
  assertTheoryCompatible name
  case name of
    TheoryMLTT -> mlttTheory
    TheoryModal -> modalS4
    TheoryBookHoTT -> bookHoTTTheory
    TheoryCubical -> cubicalTheory
    TheoryOpetopic -> opetopicTheory
    TheoryDcHoTT -> dcHoTTTheory
  exts <- registeredExtensions
  case name of
    TheoryMLTT
      | null exts -> pure ()
      | otherwise -> error "mlttTheory: expected no extensions after load"
    _
      | null exts -> error (show name <> ": no extensions registered after load")
      | otherwise -> pure ()

parseCliTheory :: [String] -> TheoryName
parseCliTheory args =
  case args of
    ("--theory" : name : _) -> fromMaybe TheoryMLTT (parseTheoryName (pack name))
    (arg : _) | "--theory=" `isPrefixOf` arg ->
      fromMaybe TheoryMLTT (parseTheoryName (pack (drop (length ("--theory=" :: String)) arg)))
    _ -> TheoryMLTT
  where
    fromMaybe d Nothing = d
    fromMaybe _ (Just x) = x

loadTheoryFromArgs :: [String] -> IO TheoryName
loadTheoryFromArgs args = loadTheory (parseCliTheory args) >> pure (parseCliTheory args)

ctxForTheory :: TheoryName -> Ctx.Ctx
ctxForTheory = \case
  TheoryMLTT -> Ctx.emptyCtx
  TheoryModal -> initModalCtx Ctx.emptyCtx
  TheoryBookHoTT -> Ctx.emptyCtx
  TheoryCubical -> initCubCtx Ctx.emptyCtx
  TheoryOpetopic -> initOpCtx Ctx.emptyCtx
  TheoryDcHoTT -> initCubCtx (initModalCtx Ctx.emptyCtx)

parseFuelFromArgs :: [String] -> Int
parseFuelFromArgs args =
  case [read n | arg <- args, "--fuel=" `isPrefixOf` arg, let n = drop 7 arg, not (null n)] of
    (n : _) -> n
    _ -> TC.defaultFuel
