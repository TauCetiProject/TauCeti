/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Basic
public import TauCeti.CategoryTheory.ObjectProperty.OfObjOn

/-!
# Proper costandard factors of finite flags

Restrict the family of proper costandards to the allowed labels, up to isomorphism.
This specifies the target factors in the vanishing theorems for Hom and Ext.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LT I] {L E : I → ModuleCat.{v} R}
  (ι : ∀ i, L i ⟶ E i)

/-- Proper costandards with labels in `s`, up to isomorphism. -/
abbrev properCostandardObjects (s : Set I) : ObjectProperty (ModuleCat.{v} R) :=
  ObjectProperty.ofObjOn (properCostandard ι) s

end TauCeti.StratifiedAlgebras
