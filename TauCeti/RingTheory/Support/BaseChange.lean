/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Torsion
public import TauCeti.RingTheory.FittingIdeal.BaseChange
public import TauCeti.RingTheory.FittingIdeal.Determinant
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Colon

/-!
# Annihilators of finite modules after scalar extension

A finite module vanishes after scalar extension exactly when its extended annihilator is the
unit ideal. Applied to a quotient, this detects whether a submodule spans after base change.

Applied to the image of a finitely generated submodule `P` in `M ⧸ Q`, whose annihilator is the
colon ideal `Q : P`, it detects containment of `P` in `Q` after flat base change. Over a local
algebra this becomes the condition that `Q : P` is not contained in the prime below the maximal
ideal.
-/

public section

open TensorProduct

namespace TauCeti.Module

/-- A finite module vanishes after scalar extension exactly when its extended annihilator is
the unit ideal. -/
theorem annihilator_map_eq_top_iff_subsingleton_tensorProduct {A B C : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [AddCommGroup C] [Module A C] [Module.Finite A C] :
    (Module.annihilator A C).map (algebraMap A B) = ⊤ ↔ Subsingleton (B ⊗[A] C) := by
  constructor
  · intro h
    exact TauCeti.subsingleton_tensorProduct_of_isTorsionBySet_right
      (I := Module.annihilator A C)
      (by rw [Ideal.smul_top_eq_map, h, Submodule.restrictScalars_top])
      (Module.isTorsionBySet_annihilator A C)
  · intro h
    apply top_le_iff.mp
    rw [← (TauCeti.fittingIdeal_zero_map_eq_top_iff (R := A) (M := C) B).mpr h]
    exact Ideal.map_mono TauCeti.fittingIdeal_zero_le_annihilator

end TauCeti.Module

namespace Submodule

open LinearMap

/-- Viewed as an `R`-submodule, the base change of `p` is the range of `A ⊗ p → A ⊗ M`. -/
theorem restrictScalars_baseChange_eq_range_lTensor {R A M : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M] (p : Submodule R M) :
    (p.baseChange A).restrictScalars R = range (p.subtype.lTensor A) := by
  ext x
  rw [restrictScalars_mem, baseChange, mem_range, mem_range, baseChange_eq_lTensor]

/-- After flat scalar extension to `A`, a finitely generated submodule `P` is contained in the
extension of `Q` exactly when the colon ideal `Q : P` generates the unit ideal of `A`. -/
theorem baseChange_le_iff_map_colon_eq_top {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Flat R A] [AddCommGroup M] [Module R M]
    {P Q : Submodule R M} (hP : P.FG) :
    P.baseChange A ≤ Q.baseChange A ↔ (Q.colon (P : Set M)).map (algebraMap R A) = ⊤ := by
  let f := Q.mkQ ∘ₗ P.subtype
  have hrange : range f = P.map Q.mkQ := by simp [f, range_comp]
  have hfinite : Module.Finite R (range f) := by
    rw [hrange, Module.Finite.iff_fg]
    exact hP.map _
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := A)
    (range f).subtype Subtype.val_injective
  have hAnn : Module.annihilator R (range f) = Q.colon (P : Set M) := by
    rw [hrange]
    exact annihilator_map_mkQ_eq_colon
  have hle : P.baseChange A ≤ Q.baseChange A ↔ f.lTensor A = 0 := by
    dsimp only [f]
    rw [lTensor_comp, ← range_le_ker_iff, lTensor_mkQ, ← restrictScalars_le R,
      restrictScalars_baseChange_eq_range_lTensor, restrictScalars_baseChange_eq_range_lTensor]
  rw [hle, ← hAnn, TauCeti.Module.annihilator_map_eq_top_iff_subsingleton_tensorProduct,
    ← range_eq_bot, lTensor_range, range_eq_bot]
  exact ⟨fun h ↦ ⟨fun x y ↦ hinj (by simp [h])⟩,
    fun h ↦ LinearMap.ext fun x ↦ by simp only [Subsingleton.elim x 0, map_zero]⟩

/-- After flat scalar extension to a local ring `A`, a finitely generated submodule `P` is
contained in the extension of `Q` exactly when the colon ideal `Q : P` is not contained in the
prime of `R` below the maximal ideal of `A`. -/
theorem baseChange_le_iff_not_colon_le_comap {R A M : Type*} [CommRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] [Module.Flat R A] [AddCommGroup M] [Module R M]
    {P Q : Submodule R M} (hP : P.FG) :
    P.baseChange A ≤ Q.baseChange A ↔
      ¬ Q.colon (P : Set M) ≤ (IsLocalRing.maximalIdeal A).comap (algebraMap R A) := by
  rw [baseChange_le_iff_map_colon_eq_top hP, ← Ideal.map_le_iff_le_comap]
  constructor
  · intro h hle
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (h ▸ hle))
  · intro h
    by_contra hne
    exact h (IsLocalRing.le_maximalIdeal hne)

end Submodule
