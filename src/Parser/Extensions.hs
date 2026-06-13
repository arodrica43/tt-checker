-- | Surface parsers for theory extensions (modal, cubical, opetopic, HoTT, cohesive).
--
-- Dependencies: 'Parser.Lexer', extension syntax modules.
module Parser.Extensions
  ( extensionAtomP
  , extensionTypeP
  , pathAppP
  ) where

import Core.Name (Name (..))
import Core.Syntax (ExtTag (..), Term (..))
import Data.Text (Text, pack)
import Ext.Cohesive.Axioms
  ( cohesionMonoTerm
  , discreteIsFlatModalTerm
  , flatPullbackTerm
  , infIntervalTerm
  , shapeProductPreserveTerm
  , sharpIdempotentTerm
  )
import Ext.Cohesive.ModeTheory
  ( flatModality
  , infFlatModality
  , infShapeModality
  , sharpModality
  , shapeModality
  )
import Ext.Cubical.Comp (comp, hcomp)
import Ext.Cubical.Face (faceBot, faceTop)
import Ext.Cubical.Glue (glue, glueType, unglue)
import Ext.Cubical.Interval (IExpr (..), i0Term, i1Term, iExprTerm)
import Ext.Cubical.PathType (pathAbs, pathApp, pathType)
import Ext.HoTT.Axiomatic (equivType, funextTerm, idEquiv, uaTerm)
import Ext.Modal.ModeTheory (Modality (..), s4BoxModality)
import Ext.Modal.Syntax (modElim, modIntro, modType)
import Ext.Opetopic.Cell (cell, cellType, idCellAt)
import Parser.Lexer
import Text.Megaparsec

extensionAtomP :: P Term -> P Term
extensionAtomP pTerm =
  choice
    [ try (modalAtomP pTerm)
    , try (cubicalAtomP pTerm)
    , try (opetopicAtomP pTerm)
    , try (hottAxiomP pTerm)
    , try cohesiveAxiomP
    ]

extensionTypeP :: P Term -> P Term
extensionTypeP pTerm =
  choice
    [ try (modalTypeP pTerm)
    , try (cubicalTypeP pTerm)
    , try (opetopicTypeP pTerm)
    , try (equivTypeP pTerm)
    ]

pathAppP :: P Term -> P Term
pathAppP pTerm = do
  t <- pTerm
  _ <- symbol "@"
  r <- iExprP
  pure (pathApp t (iExprTerm r))

modalAtomP :: P Term -> P Term
modalAtomP pTerm =
  choice
    [ try (modIntroP pTerm)
    , try (modElimP pTerm)
    , try (modTypeP pTerm)
    ]

modalTypeP :: P Term -> P Term
modalTypeP = modTypeP

modTypeP :: P Term -> P Term
modTypeP pTerm =
  choice
    [ try $ do
        _ <- symbol "⟨" <|> symbol "<"
        a <- pTerm
        _ <- symbol "_"
        mu <- modalityP
        pure (modType mu a)
    , do
        _ <- keyword "box"
        a <- pTerm
        pure (modType s4BoxModality a)
    ]

modIntroP :: P Term -> P Term
modIntroP pTerm = do
  _ <- keyword "mod"
  mu <- modalityP
  _ <- lparen
  t <- pTerm
  _ <- rparen
  pure (modIntro mu t)

modElimP :: P Term -> P Term
modElimP pTerm = do
  _ <- keyword "let"
  _ <- keyword "mod"
  mu <- modalityP
  _ <- lparen
  x <- ident
  _ <- rparen
  _ <- symbol "="
  s <- pTerm
  _ <- keyword "in"
  u <- localBind x pTerm
  pure (modElim mu s x u)

modalityP :: P Modality
modalityP =
  choice
    [ symbol "□" >> pure s4BoxModality
    , keyword "box" >> pure s4BoxModality
    , symbol "♭" >> pure flatModality
    , symbol "♯" >> pure sharpModality
    , symbol "ʃ" >> pure shapeModality
    , symbol "ℑ" >> pure infShapeModality
    , symbol "&" >> pure infFlatModality
    , do
        nm <- ident
        case modalityByName (nameText nm) of
          Just mu -> pure mu
          Nothing -> fail ("unknown modality: " ++ show nm)
    ]

modalityByName :: Text -> Maybe Modality
modalityByName t
  | t == pack "box" = Just s4BoxModality
  | t == pack "flat" = Just flatModality
  | t == pack "sharp" = Just sharpModality
  | t == pack "shape" = Just shapeModality
  | t == pack "infShape" = Just infShapeModality
  | t == pack "infFlat" = Just infFlatModality
  | otherwise = Nothing

nameText :: Name -> Text
nameText (Name t) = t

cubicalAtomP :: P Term -> P Term
cubicalAtomP pTerm =
  choice
    [ try (pathAbsP pTerm)
    , try (hcompP pTerm)
    , try (compP pTerm)
    , try (glueIntroP pTerm)
    , try (unglueP pTerm)
    , try iEndP
    ]

cubicalTypeP :: P Term -> P Term
cubicalTypeP pTerm =
  choice
    [ try (pathTypeP pTerm)
    , try (glueTypeP pTerm)
    , try iTypeP
    ]

pathTypeP :: P Term -> P Term
pathTypeP pTerm = do
  _ <- keyword "PathP"
  _ <- lparen
  fam <- pTerm
  _ <- rparen
  u <- pTerm
  v <- pTerm
  pure (pathType fam u v)

pathAbsP :: P Term -> P Term
pathAbsP pTerm = do
  _ <- symbol "⟨"
  i <- ident
  _ <- symbol "⟩"
  t <- localBind i pTerm
  pure (pathAbs i t)

iTypeP :: P Term
iTypeP = keyword "I" >> pure (ExtTerm (ExtTag (pack "cub:i-type")) [])

iEndP :: P Term
iEndP =
  choice
    [ keyword "I0" >> pure i0Term
    , keyword "I1" >> pure i1Term
    ]

iExprP :: P IExpr
iExprP =
  choice
    [ keyword "I0" >> pure I0
    , keyword "I1" >> pure I1
    , IVar <$> ident
    , do
        _ <- lparen
        e <- iExprP
        _ <- rparen
        pure e
    ]

hcompP :: P Term -> P Term
hcompP pTerm = do
  _ <- keyword "hcomp"
  a <- pTerm
  partial <- partialP pTerm
  u0 <- pTerm
  pure (hcomp a (partialFace partial) (partialBody partial) u0)

compP :: P Term -> P Term
compP pTerm = do
  _ <- keyword "comp"
  _ <- lparen
  fam <- pTerm
  _ <- rparen
  partial <- partialP pTerm
  u0 <- pTerm
  case fam of
    Lam i a -> pure (comp i a (partialFace partial) (partialBody partial) u0)
    _ -> fail "comp family must bind an interval variable (λi. A)"

glueTypeP :: P Term -> P Term
glueTypeP pTerm = do
  _ <- keyword "Glue"
  partial <- partialPairP pTerm
  a <- pTerm
  case pairBody partial of
    Pair t e -> pure (glueType (pairFace partial) t e a)
    _ -> fail "Glue partial must be a pair (T, e)"

glueIntroP :: P Term -> P Term
glueIntroP pTerm = do
  _ <- keyword "glue"
  partial <- partialP pTerm
  u <- pTerm
  pure (glue (partialFace partial) (partialBody partial) u)

unglueP :: P Term -> P Term
unglueP pTerm = do
  _ <- keyword "unglue"
  partial <- partialPairP pTerm
  t <- pTerm
  pure (unglue (pairFace partial) t)

data Partial = Partial
  { partialFace :: Term
  , partialBody :: Term
  }

partialP :: P Term -> P Partial
partialP pTerm = do
  _ <- lbracket
  phi <- faceP
  mapsto
  tm <- pTerm
  _ <- rbracket
  pure Partial {partialFace = phi, partialBody = tm}

data PartialPair = PartialPair
  { pairFace :: Term
  , pairBody :: Term
  }

partialPairP :: P Term -> P PartialPair
partialPairP pTerm = do
  _ <- lbracket
  phi <- faceP
  mapsto
  _ <- lparen
  t <- pTerm
  _ <- comma
  e <- pTerm
  _ <- rparen
  _ <- rbracket
  pure PartialPair {pairFace = phi, pairBody = Pair t e}

faceP :: P Term
faceP =
  choice
    [ keyword "top" >> pure faceTop
    , keyword "bot" >> pure faceBot
    , faceAtomP
    , do
        a <- faceP
        _ <- symbol "∧" <|> keyword "and"
        b <- faceP
        pure (ExtTerm (ExtTag (pack "cub:face")) [a, b])
    , do
        a <- faceP
        _ <- symbol "∨" <|> keyword "or"
        b <- faceP
        pure (ExtTerm (ExtTag (pack "cub:face-or")) [a, b])
    ]

faceAtomP :: P Term
faceAtomP = do
  i <- ident
  _ <- symbol "="
  end <- choice [keyword "I0" >> pure i0Term, keyword "I1" >> pure i1Term]
  pure (ExtTerm (ExtTag (pack "cub:face-atom")) [ExtTerm (ExtTag (pack "cub:ivar:" <> nameText i)) [], end])

opetopicAtomP :: P Term -> P Term
opetopicAtomP pTerm =
  choice
    [ try (idCellP pTerm)
    , try (cellIntroP pTerm)
    ]

opetopicTypeP :: P Term -> P Term
opetopicTypeP = cellTypeP

cellTypeP :: P Term -> P Term
cellTypeP pTerm = do
  _ <- keyword "Cell"
  n <- natLit
  _ <- lparen
  src <- pTerm
  _ <- comma
  tgt <- pTerm
  _ <- rparen
  pure (cellType n src tgt)

cellIntroP :: P Term -> P Term
cellIntroP pTerm = do
  _ <- keyword "cell"
  n <- natLit
  t <- pTerm
  pure (cell n t)

idCellP :: P Term -> P Term
idCellP pTerm = do
  _ <- keyword "id-cell"
  _ <- lparen
  n <- natLit
  _ <- comma
  x <- pTerm
  _ <- rparen
  pure (idCellAt n x)

hottAxiomP :: P Term -> P Term
hottAxiomP pTerm =
  choice
    [ try (uaP pTerm)
    , try (funextP pTerm)
    , try (idEquivP pTerm)
    ]

equivTypeP :: P Term -> P Term
equivTypeP pTerm = do
  a <- pTerm
  _ <- symbol "≃"
  b <- pTerm
  pure (equivType a b)

uaP :: P Term -> P Term
uaP pTerm = do
  _ <- keyword "ua"
  _ <- lparen
  e <- pTerm
  _ <- rparen
  pure (uaTerm e)

funextP :: P Term -> P Term
funextP pTerm = do
  _ <- keyword "funext"
  _ <- lparen
  f <- pTerm
  _ <- comma
  g <- pTerm
  _ <- comma
  h <- pTerm
  _ <- rparen
  pure (funextTerm f g h)

idEquivP :: P Term -> P Term
idEquivP pTerm = do
  _ <- keyword "idEquiv"
  _ <- lparen
  a <- pTerm
  _ <- rparen
  pure (idEquiv a)

cohesiveAxiomP :: P Term
cohesiveAxiomP =
  choice
    [ keyword "cohesionMono" >> pure cohesionMonoTerm
    , keyword "shapeProductPreserve" >> pure shapeProductPreserveTerm
    , keyword "flatPullback" >> pure flatPullbackTerm
    , keyword "sharpIdempotent" >> pure sharpIdempotentTerm
    , keyword "discreteIsFlatModal" >> pure discreteIsFlatModalTerm
    , keyword "infInterval" >> pure infIntervalTerm
    ]
