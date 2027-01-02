/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Opposite
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.RestrictScalars
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Head.RestrictScalars

/-!
# The left augmentation head under the ordinary double opposite

Left modules over a graded algebra are right modules over its ordinary opposite.
The double-opposite scalar restriction transports the actual regular augmentation head
and commutes with each integer internal shift.

Adapted from the unpublished `KoszulLeftDoubleHead.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

namespace TauCeti.InternalGrading

open CategoryTheory GradedModuleCat

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ)

local notation "GG" => G.opposite.opposite
local notation "e₂" => AlgEquiv.opOp k A

variable [GradedAlgebra G.piece]

local notation "H₂" => InternalGrading.rightAugmentationModule G.opposite
local notation "H₀" => leftAugmentationModule G

/-- The right head of the ordinary opposite algebra transports to the actual left head.
The identification is induced on quotients for every integer grading. -/
def leftDoubleHead : (leftDoubleEquivalence G).functor.obj H₂ ≅ H₀ := by
  letI := (e₂).isIso_gradedPositiveMulQuotientOneMap
    (map_mem_of_algEquiv (opOp_mem_opposite_opposite_piece_iff G))
  exact (asIso ((e₂).toAlgHom.gradedPositiveMulQuotientOneMap
    (map_mem_of_algEquiv (opOp_mem_opposite_opposite_piece_iff G)))).symm

/-- The inverse comparison sends the class of each algebra element to that of
its double opposite. -/
@[simp↓] theorem leftDoubleHead_inv_apply (a : A) :
    (leftDoubleHead G).inv.hom (gradedPositiveMulQuotientMkOne G.piece a) =
      gradedPositiveMulQuotientMkOne (GG).piece (e₂ a) :=
  (e₂).toAlgHom.gradedPositiveMulQuotientOneMap_apply
    (map_mem_of_algEquiv (opOp_mem_opposite_opposite_piece_iff G)) a

/-- The comparison sends a double-opposite class back to its original class. -/
@[simp↓] theorem leftDoubleHead_hom_apply (a : A) :
    (leftDoubleHead G).hom.hom (gradedPositiveMulQuotientMkOne (GG).piece (e₂ a)) =
      gradedPositiveMulQuotientMkOne G.piece a := by
  rw [← leftDoubleHead_inv_apply]
  exact LinearMap.congr_fun (congrArg Hom.hom (leftDoubleHead G).inv_hom_id) _

/-- Identify the regular heads after any internal shift on either side of the equivalence. -/
def leftDoubleShiftHead (p : ℤ) :
    (leftDoubleEquivalence G).functor.obj ((H₂).shiftObj p) ≅ (H₀).shiftObj p :=
  leftDoubleShift G p H₂ ≪≫ (shiftFunctor p).mapIso (leftDoubleHead G)

/-- Shifting the head comparison first commutes restriction with the shift. -/
theorem leftDoubleShiftHead_eq (p : ℤ) :
    leftDoubleShiftHead G p =
      leftDoubleShift G p H₂ ≪≫ (shiftFunctor p).mapIso (leftDoubleHead G) := (rfl)

/-- Shifting the head comparison leaves its forward action unchanged. -/
@[simp↓] theorem leftDoubleShiftHead_hom_apply (p : ℤ) (x : H₂) :
    (leftDoubleShiftHead G p).hom.hom x = (leftDoubleHead G).hom.hom x := by
  simp only [leftDoubleShiftHead_eq, Iso.trans_hom, Functor.mapIso_hom,
    GradedModuleCat.hom_comp, hom_shiftFunctor_map]
  exact congrArg (leftDoubleHead G).hom.hom (leftDoubleShift_apply G p H₂ x)

/-- Shifting the head comparison leaves its inverse action unchanged. -/
@[simp↓] theorem leftDoubleShiftHead_inv_apply (p : ℤ) (x : H₀) :
    (leftDoubleShiftHead G p).inv.hom x = (leftDoubleHead G).inv.hom x := by
  simp only [leftDoubleShiftHead_eq, Iso.trans_inv, Functor.mapIso_inv,
    GradedModuleCat.hom_comp, LinearMap.comp_apply, hom_shiftFunctor_map]
  exact leftDoubleShift_inv_apply G p H₂ ((leftDoubleHead G).inv.hom x)

/-- Passing to the ordinary opposite interchanges left and right Koszulity. The comparison
transports linear resolutions, so the degree-zero ring need not be semisimple. -/
@[simp] theorem opposite_isRightKoszul_iff :
    G.opposite.IsRightKoszul ↔ G.IsLeftKoszul := by
  have hres := (e₂).exists_isLinear_restrictScalars_iff (opOp_mem_opposite_opposite_piece_iff G)
    (M := H₂) (N := H₀) G.leftDoubleHead
  constructor
  · intro h
    have hn : ∀ p < 0, G.piece p = ⊥ := fun p hp ↦
      (G.opposite_piece_eq_bot_iff p).mp (h.piece_eq_bot_of_neg p hp)
    obtain ⟨r, hr⟩ := hres.mp h.exists_isLinear
    exact G.isLeftKoszul_of_isLinear hn hr
  · intro h
    obtain ⟨r, hr⟩ := hres.mpr h.exists_isLinear
    exact G.opposite.isRightKoszul_of_isLinear
      (G.opposite_piece_eq_bot_of_neg h.piece_eq_bot_of_neg) hr

end TauCeti.InternalGrading
