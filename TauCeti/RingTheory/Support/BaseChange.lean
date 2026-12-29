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
# Supports and annihilators of modules after scalar extension

The support of `B ⊗[A] M` lies over the support of `M`
(`Module.comap_mem_support_of_mem_support_baseChange`).

A finite module vanishes after scalar extension exactly when its extended annihilator is the
unit ideal. Applied to a quotient, this detects whether a submodule spans after base change.

Applied to the image of a finitely generated submodule `P` in `M ⧸ Q`, whose annihilator is the
colon ideal `Q : P`, it detects containment of `P` in `Q` after flat base change. Over a local
algebra this becomes the condition that `Q : P` is not contained in the prime below the maximal
ideal.
-/

public section

open TensorProduct

/-- A prime of `B` in the support of the base change `B ⊗[A] M` lies over a prime in the support
of `M`. -/
theorem Module.comap_mem_support_of_mem_support_baseChange {A B M : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M] {𝔮 : PrimeSpectrum B}
    (h : 𝔮 ∈ Module.support B (B ⊗[A] M)) :
    𝔮.comap (algebraMap A B) ∈ Module.support A M := by
  -- The elements `1 ⊗ m` span `B ⊗[A] M`, so one of them is killed by no scalar outside `𝔮`.
  have hspan : Submodule.span B (TensorProduct.mk A B M 1 '' Set.univ) = ⊤ := by
    rw [← Submodule.baseChange_span, Submodule.span_univ, Submodule.baseChange_top]
  obtain ⟨_, ⟨m, -, rfl⟩, hm⟩ := (Module.mem_support_iff_of_span_eq_top hspan).mp h
  refine Module.mem_support_iff_exists_annihilator.mpr ⟨m, fun a ha ↦ hm ?_⟩
  rw [Submodule.mem_annihilator_span_singleton] at ha ⊢
  rw [TensorProduct.mk_apply, algebraMap_smul, ← TensorProduct.tmul_smul, ha,
    TensorProduct.tmul_zero]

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
    rw [lTensor_comp, ← range_le_ker_iff, lTensor_mkQ, ← restrictScalars_le R]
    -- `Submodule.baseChange` is by definition the range of `A ⊗ P → A ⊗ M`, so both sides
    -- agree as `R`-submodules; this is the step in Mathlib's `Submodule.baseChange_le_iff`.
    exact Iff.rfl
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
