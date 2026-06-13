-- | Standard HITs: circle, suspension, pushout, quotient, truncation.
--
-- Corresponds to HoTT Book Chapter 6.
--
-- Dependencies: 'Ext.HoTT.HITs'.
module Ext.HoTT.StdHITs
  ( circleHIT
  , suspHIT
  , pushoutHIT
  , truncHIT
  , registerStdHITs
  , stdHITs
  ) where

import Core.Name (Name (..))
import Core.Syntax (Term (..))
import Core.Univ (Level (..))
import Data.Text (pack)
import Ext.HoTT.HITs
  ( HITDecl (..)
  , HITPathCtor (..)
  , hitCtorTerm
  , hitTypeTerm
  , registerHIT
  )

nBase :: Name
nBase = Name (pack "base")

nLoop :: Name
nLoop = Name (pack "loop")

nN :: Name
nN = Name (pack "N")

nS :: Name
nS = Name (pack "S")

nMerid :: Name
nMerid = Name (pack "merid")

circleHIT :: HITDecl
circleHIT =
  let decl =
        HITDecl
          { hitName = pack "S1"
          , hitParams = []
          , hitPointCtors = []
          , hitPathCtors = []
          , hitElimName = Name (pack "rec")
          }
      s1 = hitTypeTerm decl
      base = hitCtorTerm decl nBase
      loopTy = Id s1 base base
   in decl
        { hitPointCtors = [(nBase, s1)]
        , hitPathCtors =
            [ HITPathCtor
                { pathName = nLoop
                , pathLeft = base
                , pathRight = base
                , pathType = loopTy
                }
            ]
        }

suspHIT :: HITDecl
suspHIT =
  let aName = Name (pack "A")
      decl =
        HITDecl
          { hitName = pack "Susp"
          , hitParams = [(aName, U LZero)]
          , hitPointCtors = []
          , hitPathCtors = []
          , hitElimName = Name (pack "rec")
          }
      susp = hitTypeTerm decl
      nVal = hitCtorTerm decl nN
      sVal = hitCtorTerm decl nS
      meridTy = Id susp nVal sVal
   in decl
        { hitPointCtors = [(nN, susp), (nS, susp)]
        , hitPathCtors =
            [ HITPathCtor
                { pathName = nMerid
                , pathLeft = nVal
                , pathRight = sVal
                , pathType = meridTy
                }
            ]
        }

pushoutHIT :: HITDecl
pushoutHIT =
  let decl =
        HITDecl
          { hitName = pack "Pushout"
          , hitParams =
              [ (Name (pack "A"), U LZero)
              , (Name (pack "B"), U LZero)
              , (Name (pack "C"), U LZero)
              ]
          , hitPointCtors = []
          , hitPathCtors = []
          , hitElimName = Name (pack "rec")
          }
      po = hitTypeTerm decl
   in decl {hitPointCtors = [(Name (pack "inl"), po), (Name (pack "inr"), po)]}

truncHIT :: HITDecl
truncHIT =
  let aName = Name (pack "A")
      decl =
        HITDecl
          { hitName = pack "Trunc"
          , hitParams = [(aName, U LZero)]
          , hitPointCtors = []
          , hitPathCtors = []
          , hitElimName = Name (pack "rec")
          }
      trunc = hitTypeTerm decl
   in decl {hitPointCtors = [(Name (pack "unit"), trunc)]}

stdHITs :: [HITDecl]
stdHITs = [circleHIT, suspHIT, pushoutHIT, truncHIT]

registerStdHITs :: IO ()
registerStdHITs = mapM_ registerHIT stdHITs
