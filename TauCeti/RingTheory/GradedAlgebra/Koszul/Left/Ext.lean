/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Left.Head
public import TauCeti.Algebra.Homology.Ext.Equivalence
public import TauCeti.Algebra.Homology.Ext.Iso

/-!
# Extensions of the left augmentation module under the double opposite

For arbitrary source and target shifts, the ordinary double opposite identifies
extensions of the right head of the opposite algebra with extensions of the original
left head. These identifications preserve all composable Yoneda products.

Adapted from the unpublished `KoszulLeftDoubleExt.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

namespace TauCeti.InternalGrading

open CategoryTheory CategoryTheory.Abelian GradedModuleCat

universe w w' u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [GradedAlgebra G.piece]

local notation "H₂" => InternalGrading.rightAugmentationModule G.opposite
local notation "H₀" => leftAugmentationModule G
local notation "F₀" => leftDoubleEquivalence G

variable [h₂ : HasExt.{w} (GradedModuleCat.{u} G.opposite.opposite.piece)]
  [h₀ : HasExt.{w'} (GradedModuleCat.{u} G.piece)]

include h₂ h₀

/-- Linear transport of extensions between shifts of the left regular head, in every
homological degree. -/
def leftDoubleShiftExt (p q : ℤ) (n : ℕ) :
    Ext.{w} ((H₂).shiftObj p) ((H₂).shiftObj q) n ≃ₗ[k]
      Ext.{w'} ((H₀).shiftObj p) ((H₀).shiftObj q) n :=
  (extLinearEquivOfEquivalence k F₀ _ _ n).trans
    (extLinearEquivOfIso k (leftDoubleShiftHead G p) (leftDoubleShiftHead G q) n)

/-- Linear transport with the original, unshifted left source and its shifted target. -/
def leftDoubleExt (p : ℤ) (n : ℕ) :
    Ext.{w} H₂ ((H₂).shiftObj p) n ≃ₗ[k] Ext.{w'} H₀ ((H₀).shiftObj p) n :=
  (extLinearEquivOfEquivalence k F₀ _ _ n).trans
    (extLinearEquivOfIso k (leftDoubleHead G) (leftDoubleShiftHead G p) n)

/-- The linear transport acts by functoriality and the two head isomorphisms. -/
theorem leftDoubleExt_apply (p : ℤ) (n : ℕ) (x : Ext.{w} H₂ ((H₂).shiftObj p) n) :
    leftDoubleExt G p n x = extAddEquivOfIso (leftDoubleHead G)
      (leftDoubleShiftHead G p) n (x.mapExactFunctor (F₀).functor) := by
  simp only [leftDoubleExt, LinearEquiv.trans_apply, extLinearEquivOfEquivalence_apply,
    extLinearEquivOfIso_apply, extAddEquivOfIso_apply]

/-- The shifted transport acts by functoriality and the corresponding shifted heads. -/
theorem leftDoubleShiftExt_apply (p q : ℤ) (n : ℕ)
    (x : Ext.{w} ((H₂).shiftObj p) ((H₂).shiftObj q) n) :
    leftDoubleShiftExt G p q n x = extAddEquivOfIso (leftDoubleShiftHead G p)
      (leftDoubleShiftHead G q) n (x.mapExactFunctor (F₀).functor) := by
  simp only [leftDoubleShiftExt, LinearEquiv.trans_apply, extLinearEquivOfEquivalence_apply,
    extLinearEquivOfIso_apply, extAddEquivOfIso_apply]

/-- Conjugation of the three heads cancels at the common vertex in Yoneda composition. -/
theorem leftDoubleShiftExt_comp (p q r : ℤ) (n m : ℕ)
    (x : Ext.{w} ((H₂).shiftObj p) ((H₂).shiftObj q) n)
    (y : Ext.{w} ((H₂).shiftObj q) ((H₂).shiftObj r) m) :
    leftDoubleShiftExt G p r (n + m) (x.comp y rfl) =
      (leftDoubleShiftExt G p q n x).comp (leftDoubleShiftExt G q r m y) rfl := by
  simp only [leftDoubleShiftExt_apply, Ext.mapExactFunctor_comp]
  exact Iso.extAddEquivOfIso_comp _ (leftDoubleShiftHead G q) _ _ _ rfl

/-- An unshifted left source and two shifted left targets give a composable pair in every degree. -/
theorem leftDoubleExt_comp (p q : ℤ) (n m : ℕ)
    (x : Ext.{w} H₂ ((H₂).shiftObj p) n) (y : Ext.{w} ((H₂).shiftObj p) ((H₂).shiftObj q) m) :
    leftDoubleExt G q (n + m) (x.comp y rfl) =
      (leftDoubleExt G p n x).comp (leftDoubleShiftExt G p q m y) rfl := by
  simp only [leftDoubleExt_apply, leftDoubleShiftExt_apply, Ext.mapExactFunctor_comp]
  exact Iso.extAddEquivOfIso_comp _ (leftDoubleShiftHead G p) _ _ _ rfl

end TauCeti.InternalGrading
