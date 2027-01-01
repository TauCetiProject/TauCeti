/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Left.Basic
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

open CategoryTheory CategoryTheory.Abelian GradedModuleCat MulOpposite

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ)

local notation "GG" => G.opposite.opposite
local notation "e₂" => AlgEquiv.opOp k A

/-- The canonical double-opposite map preserves and reflects every internal degree. -/
theorem doubleOp_mem ⦃j : ℤ⦄ ⦃a : A⦄ : e₂ a ∈ (GG).piece j ↔ a ∈ G.piece j := by
  rw [mem_opposite_piece_iff, mem_opposite_piece_iff]
  rfl

/-- Scalar restriction from the double opposite with its homogeneous algebra equivalence.
The forward functor is explicitly restriction so that its action on maps computes. -/
abbrev leftDoubleEquivalence :
    GradedModuleCat.{u} (GG).piece ≌ GradedModuleCat.{u} G.piece :=
  (restrictScalarsEquivalenceOfAlgEquiv.{u} e₂ (doubleOp_mem G)).changeFunctor
    (eqToIso (restrictScalarsEquivalenceOfAlgEquiv_functor e₂ (doubleOp_mem G)))

instance : (leftDoubleEquivalence G).functor.Additive :=
  inferInstanceAs (GradedModuleCat.restrictScalars.{u} (AlgEquiv.toAlgHom e₂)
    (map_mem_of_algEquiv (doubleOp_mem G))).Additive

instance : (leftDoubleEquivalence G).functor.Linear k :=
  inferInstanceAs ((GradedModuleCat.restrictScalars.{u} (AlgEquiv.toAlgHom e₂)
    (map_mem_of_algEquiv (doubleOp_mem G))).Linear k)

/-- The natural shift comparison for the double-opposite functor. -/
abbrev leftDoubleShiftIso (p : ℤ) :
    shiftFunctor p ⋙ (leftDoubleEquivalence G).functor ≅
      (leftDoubleEquivalence G).functor ⋙ shiftFunctor p :=
  restrictScalarsShiftIso (AlgEquiv.toAlgHom e₂) (map_mem_of_algEquiv (doubleOp_mem G)) p

/-- Double-opposite restriction commutes with the internal shift at every object. -/
abbrev leftDoubleShift (p : ℤ) (M : GradedModuleCat.{u} (GG).piece) :
    (leftDoubleEquivalence G).functor.obj (M.shiftObj p) ≅
      ((leftDoubleEquivalence G).functor.obj M).shiftObj p :=
  (leftDoubleShiftIso G p).app M

/-- The shift comparison acts on the underlying module by the identity. -/
@[simp↓] theorem leftDoubleShift_apply (p : ℤ) (M : GradedModuleCat.{u} (GG).piece) (x : M) :
    (leftDoubleShift G p M).hom.hom x = x :=
  LinearMap.congr_fun
    (restrictScalarsShiftIso_hom_app_hom (AlgEquiv.toAlgHom e₂)
      (map_mem_of_algEquiv (doubleOp_mem G)) p M) x

variable [GradedAlgebra G.piece]

local notation "H₂" => InternalGrading.rightAugmentationModule G.opposite
local notation "H₀" => leftAugmentationModule G

/-- The right head of the ordinary opposite algebra transports to the actual left head.
The identification is induced on quotients for every integer grading. -/
def leftDoubleHead : (leftDoubleEquivalence G).functor.obj H₂ ≅ H₀ := by
  letI := isIso_gradedPositiveMulQuotientOneMap e₂ (doubleOp_mem G)
  exact (asIso (gradedPositiveMulQuotientOneMap (AlgEquiv.toAlgHom e₂)
    (map_mem_of_algEquiv (doubleOp_mem G)))).symm

/-- The inverse comparison sends the class of each algebra element to that of
its double opposite. -/
@[simp↓] theorem leftDoubleHead_inv_apply (a : A) :
    (leftDoubleHead G).inv.hom (gradedPositiveMulQuotientMkOne G.piece a) =
      gradedPositiveMulQuotientMkOne (GG).piece (e₂ a) :=
  gradedPositiveMulQuotientOneMap_apply (AlgEquiv.toAlgHom e₂)
    (map_mem_of_algEquiv (doubleOp_mem G)) a

/-- The comparison sends a double-opposite class back to its original class. -/
@[simp↓] theorem leftDoubleHead_hom_apply (a : A) :
    (leftDoubleHead G).hom.hom (gradedPositiveMulQuotientMkOne (GG).piece (e₂ a)) =
      gradedPositiveMulQuotientMkOne G.piece a := by
  rw [← leftDoubleHead_inv_apply]
  exact LinearMap.congr_fun (congrArg Hom.hom (leftDoubleHead G).inv_hom_id) _

/-- Passing to the ordinary opposite interchanges left and right Koszulity. The comparison
transports linear resolutions, so the degree-zero ring need not be semisimple. -/
theorem isLeftKoszul_iff_opposite_isRightKoszul :
    G.IsLeftKoszul ↔ G.opposite.IsRightKoszul := by
  constructor
  · intro h
    have hn := h.piece_eq_bot_of_neg
    obtain ⟨r, hr⟩ := (exists_isLinear_restrictScalars_iff e₂ (doubleOp_mem G)
      (M := H₂) (N := H₀) G.leftDoubleHead).mpr h.exists_isLinear
    exact G.opposite.isRightKoszul_of_isLinear (G.opposite_piece_eq_bot_of_neg hn) hr
  · intro h
    have hn : ∀ p < 0, G.piece p = ⊥ := fun p hp ↦
      (G.opposite_piece_eq_bot_iff p).mp (h.piece_eq_bot_of_neg p hp)
    obtain ⟨r, hr⟩ := (exists_isLinear_restrictScalars_iff e₂ (doubleOp_mem G)
      (M := H₂) (N := H₀) G.leftDoubleHead).mp h.exists_isLinear
    exact G.isLeftKoszul_of_isLinear hn hr

end TauCeti.InternalGrading
