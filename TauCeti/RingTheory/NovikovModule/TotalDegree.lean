/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.BasisCoordinates
import TauCeti.RingTheory.NovikovModule.Residue
import TauCeti.Algebra.DirectSum.Internal

/-!
# Finite total degree support of vector-valued Novikov series

For a finite homogeneous basis, an exponent of degree `δ A` can contribute to total degree
`k` only through a basis vector of degree `k - δ A`. Thus a series is a finite sum of
homogeneous series exactly when its support meets finitely many exponent degrees
(`TauCeti.NovikovSeries.mem_iSup_gradeByCoeff_iff_finite`). Each such degree may still
contain infinitely many exponents.

For nonzero coefficients and a torsion-free additive grading, the completed state module
is consequently an internal direct sum exactly when the period or the exponent degree
vanishes (`TauCeti.NovikovSeries.isInternal_gradeByCoeff_iff_eq_zero_or_eq_zero`).
This distinguishes the algebraic direct sum from its completion in the presence of
a nonzero area homomorphism and nonzero Chern degree.
-/

public section

open Set

namespace TauCeti.NovikovSeries

variable {R V ι Γ H : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
  [AddGroup Γ] (b : Module.Basis ι R V) (deg : ι → Γ)
  {𝒱 : Γ → Submodule R V} (h𝒱 : ∀ k, 𝒱 k = Submodule.span R (b '' {i | deg i = k}))

section
variable [AddZeroClass H] {N : H →+ ℝ} {δ : H → Γ}

private theorem finite_image_basisCoordinates [Fintype ι] {v : NovikovSeries V H N}
    (hv : (δ '' v.support).Finite) :
    ((fun s : Σ _ : ι, H => deg s.1 + δ s.2) ''
      Function.support (basisCoordinates b v).val).Finite := by
  refine (Set.finite_iUnion fun i => hv.image (deg i + ·)).subset ?_
  rintro _ ⟨⟨i, A⟩, hs, rfl⟩
  refine mem_iUnion.mpr ⟨i, δ A, ⟨A, mem_support.mpr ?_, rfl⟩, rfl⟩
  intro hz
  exact hs (by simp [basisCoordinates_apply_val, hz])

variable [Finite ι]
include h𝒱

/-- For a finite basis `b` homogeneous for `𝒱`, a series is a finite sum of homogeneous series
iff its support meets only finitely many exponent degrees.
No additivity of the degree function is required. -/
theorem mem_iSup_gradeByCoeff_iff_finite {v : NovikovSeries V H N} :
    v ∈ ⨆ k, gradeByCoeff N 𝒱 δ k ↔ (δ '' v.support).Finite := by
  let := Fintype.ofFinite ι
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · -- Adapt the forward induction of NovikovSeries.mem_iSup_gradeBy_iff_finite,
    -- from Grading.lean at TauCeti commit 9417c6f053b8881b189573ee368b2d9a9610d05a,
    -- replacing a singleton by the possible shifts from the coefficient grading.
    exact Submodule.iSup_induction (motive := fun w => (δ '' w.support).Finite) _ hv
      (fun _ _ hw => (finite_range _).subset
        (image_support_subset_of_mem_gradeByCoeff deg b (fun j => (h𝒱 j).le) hw)) (by simp)
      fun x y hx hy => (hx.union hy).subset
        ((image_mono (support_add_subset x y)).trans (image_union δ _ _).subset)
  · let e := basisCoordinates (N := N) b
    let d := fun s : Σ _ : ι, H => deg s.1 + δ s.2
    have hm : ∀ k, (gradeByCoeff N 𝒱 δ k).map e.toLinearMap =
        NovikovModule.gradeBy R (negPeriod ι N) d k := by
      intro k
      ext a
      rw [Submodule.mem_map_equiv, ← basisCoordinates_mem_gradeBy_iff b deg δ h𝒱]
      simp only [e, LinearEquiv.apply_symm_apply, d]
    have ha : e v ∈ ⨆ k, NovikovModule.gradeBy R (negPeriod ι N) d k :=
      NovikovModule.mem_iSup_gradeBy_iff_finite.mpr (finite_image_basisCoordinates b deg hv)
    simp_rw [← hm] at ha
    rw [← Submodule.map_iSup, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] at ha
    exact ha

/-- For a finite basis `b` homogeneous for `𝒱`, the completed module is an internal direct sum
for total degree iff every series meets only finitely many exponent degrees. -/
theorem isInternal_gradeByCoeff_iff [DecidableEq Γ] :
    DirectSum.IsInternal (gradeByCoeff N 𝒱 δ) ↔
      ∀ v : NovikovSeries V H N, (δ '' v.support).Finite := by
  refine ⟨fun h v => (mem_iSup_gradeByCoeff_iff_finite b deg h𝒱).mp
    (by rw [h.submodule_iSup_eq_top]; trivial), fun h => ?_⟩
  let := Fintype.ofFinite ι
  let e := basisCoordinates (N := N) b
  let d := fun s : Σ _ : ι, H => deg s.1 + δ s.2
  have hi : DirectSum.IsInternal (NovikovModule.gradeBy R (negPeriod ι N) d) := by
    refine NovikovModule.isInternal_gradeBy_iff.mpr fun a => ?_
    obtain ⟨v, rfl⟩ := e.surjective a
    exact finite_image_basisCoordinates b deg (h v)
  let := hi.chooseDecomposition
  exact DirectSum.isInternal_comap _ _ e e.injective
    (fun _ _ => (basisCoordinates_mem_gradeBy_iff b deg δ h𝒱).symm)
    (fun _ _ => e.surjective _)

end

variable [AddGroup H] {N : H →+ ℝ} [Finite ι] [Nontrivial V] [DecidableEq Γ]
include h𝒱

/-- With a nonzero coefficient module admitting a finite homogeneous basis, the total
grading is internal exactly when the period vanishes or the exponent grading has finite
range. This includes gradings by finite cyclic groups. -/
theorem isInternal_gradeByCoeff_iff_eq_zero_or_finite_range (δ : H →+ Γ) :
    DirectSum.IsInternal (gradeByCoeff N 𝒱 δ) ↔ N = 0 ∨ (range δ).Finite := by
  rw [isInternal_gradeByCoeff_iff b deg h𝒱,
    forall_finite_image_support_iff_eq_zero_or_finite_range]

/-- For a torsion-free degree group and a nonzero module with a finite homogeneous basis,
the completed series form an internal direct sum iff the period or the degree vanishes. -/
theorem isInternal_gradeByCoeff_iff_eq_zero_or_eq_zero [IsAddTorsionFree Γ] (δ : H →+ Γ) :
    DirectSum.IsInternal (gradeByCoeff N 𝒱 δ) ↔ N = 0 ∨ δ = 0 := by
  rw [isInternal_gradeByCoeff_iff b deg h𝒱, forall_finite_image_support_iff]

end TauCeti.NovikovSeries
