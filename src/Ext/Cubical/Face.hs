-- | Face formulas and partial elements.
--
-- Corresponds to CCHM (2016) and CHM (2018).
--
-- Dependencies: 'Ext.Cubical.Interval'.
module Ext.Cubical.Face
  ( faceTerm
  , faceFromTerm
  , faceTop
  , faceBot
  , partialTerm
  , partialTag
  ) where

import Core.Syntax (ExtTag (..), Term (..))
import Ext.Cubical.Interval (FaceFormula (..), IExpr (..), iExprFromTerm, iExprTerm)

faceAndTag :: ExtTag
faceAndTag = ExtTag "cub:face"

partialTag :: ExtTag
partialTag = ExtTag "cub:partial"

faceTop :: Term
faceTop = ExtTerm (ExtTag "cub:ftop") []

faceBot :: Term
faceBot = ExtTerm (ExtTag "cub:fbot") []

faceTerm :: FaceFormula -> Term
faceTerm = \case
  FTop -> faceTop
  FBot -> faceBot
  FAnd a b -> ExtTerm faceAndTag [faceTerm a, faceTerm b]
  FOr a b -> ExtTerm (ExtTag "cub:face-or") [faceTerm a, faceTerm b]
  FAtom (n, ie) -> ExtTerm (ExtTag "cub:face-atom") [iExprTerm (IVar n), iExprTerm ie]

faceFromTerm :: Term -> Maybe FaceFormula
faceFromTerm = \case
  ExtTerm (ExtTag "cub:ftop") [] -> Just FTop
  ExtTerm (ExtTag "cub:fbot") [] -> Just FBot
  ExtTerm tag [a, b] | tag == faceAndTag -> FAnd <$> faceFromTerm a <*> faceFromTerm b
  ExtTerm (ExtTag "cub:face-or") [a, b] -> FOr <$> faceFromTerm a <*> faceFromTerm b
  ExtTerm (ExtTag "cub:face-atom") [n, ie] ->
    iExprFromTerm n >>= \case
      IVar name -> iExprFromTerm ie >>= \ie' -> Just (FAtom (name, ie'))
      _ -> Nothing
  ExtTerm tag [a] | tag == faceAndTag -> faceFromTerm a
  _ -> Nothing

partialTerm :: FaceFormula -> Term -> Term
partialTerm phi t = ExtTerm partialTag [faceTerm phi, t]
