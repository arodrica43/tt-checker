-- | Modal type theory surface syntax: @⟨A⟩_μ@, @mod_μ@, elimination.
--
-- Corresponds to Gratzer et al. (2020).
--
-- Dependencies: 'Ext.Modal.ModeTheory', 'Core.Syntax', 'Core.Value'.
module Ext.Modal.Syntax
  ( modTypeTag
  , modIntroTag
  , modElimTag
  , modLockTag
  , modType
  , modIntro
  , modElim
  , vModType
  , vModIntro
  , isModType
  , isModIntro
  , modalityFromTag
  ) where

import Core.Name (Name)
import Core.Syntax (ExtTag (..), Term (..))
import Core.Value (Val (..))
import qualified Data.Set as Set
import Data.Text (pack)
import Ext.Modal.ModeTheory (ModeTheory (..), Modality (..), modalityNameText)

modTypeTag :: Modality -> ExtTag
modTypeTag mu = ExtTag (pack "modal:" <> modalityNameText mu <> pack ":type")

modIntroTag :: Modality -> ExtTag
modIntroTag mu = ExtTag (pack "modal:" <> modalityNameText mu <> pack ":intro")

modElimTag :: Modality -> ExtTag
modElimTag mu = ExtTag (pack "modal:" <> modalityNameText mu <> pack ":elim")

modLockTag :: Modality -> ExtTag
modLockTag mu = ExtTag (pack "modal:" <> modalityNameText mu <> pack ":lock")

modType :: Modality -> Term -> Term
modType mu a = ExtTerm (modTypeTag mu) [a]

modIntro :: Modality -> Term -> Term
modIntro mu t = ExtTerm (modIntroTag mu) [t]

modElim :: Modality -> Term -> Name -> Term -> Term
modElim mu s x u = ExtTerm (modElimTag mu) [s, Lam x u]

vModType :: Modality -> Val -> Val
vModType mu a = VExt (modTypeTag mu) [a]

vModIntro :: Modality -> Val -> Val
vModIntro mu t = VExt (modIntroTag mu) [t]

isModType :: Modality -> Val -> Maybe Val
isModType mu (VExt tag [a])
  | tag == modTypeTag mu = Just a
isModType _ _ = Nothing

isModIntro :: Modality -> Val -> Maybe Val
isModIntro mu (VExt tag [t])
  | tag == modIntroTag mu = Just t
isModIntro _ _ = Nothing

-- | Recover a modality from a registered modal tag (when possible).
modalityFromTag :: ModeTheory -> ExtTag -> Maybe Modality
modalityFromTag mt tag =
  findMatch (Set.toList (modalities mt))
  where
    findMatch [] = Nothing
    findMatch (mu : rest)
      | tag `elem` [modTypeTag mu, modIntroTag mu, modElimTag mu, modLockTag mu] =
          Just mu
      | otherwise = findMatch rest
