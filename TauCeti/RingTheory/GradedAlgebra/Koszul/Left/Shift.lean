/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Left.Ext

/-!
# Internal shift and product coherence for left extension classes

The natural comparison between shifting and restricting scalars also commutes
with the induced action on extensions. This is the compatibility required for
products with shifted targets.

Adapted from the unpublished `KoszulLeftShiftTransport.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

namespace TauCeti.InternalGrading

open CategoryTheory CategoryTheory.Abelian GradedModuleCat

universe w w' u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [GradedAlgebra G.piece]

local notation "GG" => G.opposite.opposite
local notation "F₀" => leftDoubleEquivalence G

variable [h₂ : HasExt.{w} (GradedModuleCat.{u} G.opposite.opposite.piece)]
  [h₀ : HasExt.{w'} (GradedModuleCat.{u} G.piece)]

include h₂ h₀

omit [GradedAlgebra G.piece] in
/-- Transporting an already shifted class and shifting its transported class agree after the
canonical comparison on both endpoints. -/
theorem leftDoubleShift_mapExt (p : ℤ) {M N : GradedModuleCat.{u} (GG).piece} {n : ℕ}
    (x : Ext.{w} M N n) :
    extAddEquivOfIso (leftDoubleShift G p M) (leftDoubleShift G p N) n
        (((x.mapExactFunctor (shiftFunctor (𝒜 := (GG).piece) p) :
          Ext.{w} (M.shiftObj p) (N.shiftObj p) n).mapExactFunctor (F₀).functor) : Ext.{w'} _ _ n) =
      ((x.mapExactFunctor (F₀).functor : Ext.{w'} _ _ n).mapExactFunctor
        (shiftFunctor (𝒜 := G.piece) p) : Ext.{w'} _ _ n) := by
  rw [← Ext.comp_mapExactFunctor x (shiftFunctor p) (F₀).functor,
    ← Ext.comp_mapExactFunctor x (F₀).functor (shiftFunctor p)]
  exact extAddEquivOfIso_mapExactFunctor (leftDoubleShiftIso G p) x

end TauCeti.InternalGrading
