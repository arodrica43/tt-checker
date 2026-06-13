-- | Frames: typing judgment shapes for opetopic cells at any dimension.
--
-- Corresponds to Finster & Mimram (2017).
--
-- Dependencies: 'Ext.Opetopic.TreeTerm', 'Core.Syntax'.
module Ext.Opetopic.Frame
  ( Frame (..)
  , frame0
  , frameN
  , sourceTreeTerm
  , targetTerm
  ) where

import Core.Syntax (Term (..))

data Frame = Frame
  { frameDim :: !Int
  , frameSource :: !Term
  , frameTarget :: !Term
  }
  deriving (Eq, Show)

frame0 :: Term -> Frame
frame0 a = Frame 0 a a

frameN :: Int -> Term -> Term -> Frame
frameN n source target = Frame n source target

sourceTreeTerm :: Frame -> Term
sourceTreeTerm = frameSource

targetTerm :: Frame -> Term
targetTerm = frameTarget
