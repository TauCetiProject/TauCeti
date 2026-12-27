/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.KleinFour

/-!
# Involutions of the projective line

An element of `PGL(2, K)` over a field `K` that exchanges two distinct points of the projective line
squares to the identity. In a subgroup without nonidentity involutions, the setwise stabilizer of a
pair of distinct points therefore fixes both points. Both statements transfer to `PSL(2, K)` via its
equivariant inclusion into `PGL(2, K)`.

## Main declarations

* `Matrix.ProjGenLinGroup.sq_eq_one_of_ne_of_smul_eq_of_smul_eq` states that an element exchanging
  two distinct points of `OnePoint K` squares to the identity.
* `Matrix.ProjGenLinGroup.stabilizer_pair_eq_fixingSubgroup` identifies the setwise stabilizer of a
  distinct pair in a subgroup without nonidentity involutions.
* `Matrix.ProjectiveSpecialLinearGroup.sq_eq_one_of_ne_of_smul_eq_of_smul_eq` and
  `Matrix.ProjectiveSpecialLinearGroup.stabilizer_pair_eq_fixingSubgroup` are the corresponding
  statements for `PSL(2, K)`.
-/

public section

open MulAction
open scoped MatrixGroups OnePoint Pointwise

namespace Matrix.ProjGenLinGroup

/-- An element of `PGL(2, K)` exchanging two distinct points of the projective line squares to the
identity. -/
theorem sq_eq_one_of_ne_of_smul_eq_of_smul_eq {K : Type*} [Field K] [DecidableEq K]
    {k : PGL(2, K)} {ξ η : OnePoint K} (hne : ξ ≠ η) (h₀ : k • ξ = η) (h₁ : k • η = ξ) :
    k ^ 2 = 1 := by
  obtain ⟨g, -, hξ, hη⟩ := OnePoint.exists_smul_zero_infty_eq hne
  rw [← OnePoint.pglMk_smul] at hξ hη
  obtain ⟨A, hA⟩ := mk_surjective (MulAut.conj (mk g)⁻¹ k)
  have ha₀ : mk A • ((0 : K) : OnePoint K) = ∞ := by
    rw [hA, MulAut.conj_apply, inv_inv, mul_smul, mul_smul, hξ, h₀, ← hη, inv_smul_smul]
  have ha₁ : mk A • (∞ : OnePoint K) = (0 : K) := by
    rw [hA, MulAut.conj_apply, inv_inv, mul_smul, mul_smul, hη, h₁, ← hξ, inv_smul_smul]
  have h00 : A 0 0 = 0 := by
    rw [OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite] at ha₁
    by_cases hc : A 1 0 = 0
    · simp [hc] at ha₁
    · simpa [hc, div_eq_zero_iff] using ha₁
  have h11 := (OnePoint.pglMk_smul_zero_eq_infty_iff A).1 ha₀
  have htr : (A : Matrix (Fin 2) (Fin 2) K).trace = 0 := by
    rw [trace_fin_two, h00, h11, zero_add]
  apply (MulAut.conj (mk g)⁻¹).injective
  rw [map_pow, map_one, ← hA]
  exact mk_sq_eq_one_of_trace_eq_zero htr

/-- In a subgroup of `PGL(2, K)` without nonidentity involutions, the setwise stabilizer of
two distinct projective points fixes both points. -/
theorem stabilizer_pair_eq_fixingSubgroup {K : Type*} [Field K] [DecidableEq K]
    {Γ : Subgroup PGL(2, K)} (hΓ : ∀ a : Γ, a ^ 2 = 1 → a = 1)
    {ξ η : OnePoint K} (hne : ξ ≠ η) :
    stabilizer Γ ({ξ, η} : Set (OnePoint K)) = fixingSubgroup Γ {ξ, η} := by
  refine le_antisymm ?_ (fixingSubgroup_le_stabilizer Γ _)
  intro a ha
  rw [mem_stabilizer_iff, Subgroup.smul_def, Set.smul_set_insert, Set.smul_set_singleton,
    Set.pair_eq_pair_iff] at ha
  rcases ha with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · simpa only [mem_fixingSubgroup_iff, Set.forall_mem_insert, Set.forall_mem_singleton,
      Subgroup.smul_def] using And.intro h₀ h₁
  · have ha_sq : a ^ 2 = 1 := by
      apply Subtype.ext
      simpa only [Subgroup.coe_pow, Subgroup.coe_one] using
        sq_eq_one_of_ne_of_smul_eq_of_smul_eq hne h₀ h₁
    exact (hne (by simpa only [hΓ a ha_sq, Subgroup.coe_one, one_smul] using h₀)).elim

end Matrix.ProjGenLinGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- An element of `PSL(2, K)` exchanging two distinct points of the projective line squares to the
identity. -/
theorem sq_eq_one_of_ne_of_smul_eq_of_smul_eq {K : Type*} [Field K] [DecidableEq K]
    {k : PSL(2, K)} {ξ η : OnePoint K} (hne : ξ ≠ η) (h₀ : k • ξ = η) (h₁ : k • η = ξ) :
    k ^ 2 = 1 := by
  apply toPGL_injective
  rw [map_pow, map_one]
  exact ProjGenLinGroup.sq_eq_one_of_ne_of_smul_eq_of_smul_eq hne
    (by simpa only [toPGL_smul] using h₀) (by simpa only [toPGL_smul] using h₁)

/-- In a subgroup of `PSL(2, K)` without nonidentity involutions, the setwise stabilizer of
two distinct projective points fixes both points. -/
theorem stabilizer_pair_eq_fixingSubgroup {K : Type*} [Field K] [DecidableEq K]
    {Γ : Subgroup PSL(2, K)} (hΓ : ∀ a : Γ, a ^ 2 = 1 → a = 1)
    {ξ η : OnePoint K} (hne : ξ ≠ η) :
    stabilizer Γ ({ξ, η} : Set (OnePoint K)) = fixingSubgroup Γ {ξ, η} := by
  let e := Γ.equivMapOfInjective toPGL toPGL_injective
  have hΓ' (a : Γ.map toPGL) (ha : a ^ 2 = 1) : a = 1 := by
    apply e.symm.injective
    rw [map_one]
    apply hΓ
    rw [← map_pow, ha, map_one]
  have hPair := ProjGenLinGroup.stabilizer_pair_eq_fixingSubgroup hΓ' hne
  ext a
  calc
    a ∈ stabilizer Γ ({ξ, η} : Set (OnePoint K)) ↔
        e a ∈ stabilizer (Γ.map toPGL) ({ξ, η} : Set (OnePoint K)) := by
      simp only [mem_stabilizer_iff, Subgroup.smul_def, Set.smul_set_insert,
        Set.smul_set_singleton, e, Subgroup.coe_equivMapOfInjective_apply, toPGL_smul]
    _ ↔ e a ∈ fixingSubgroup (Γ.map toPGL) {ξ, η} := by rw [hPair]
    _ ↔ a ∈ fixingSubgroup Γ {ξ, η} := by
      simp only [mem_fixingSubgroup_iff, Subgroup.smul_def, e,
        Subgroup.coe_equivMapOfInjective_apply, toPGL_smul]

end Matrix.ProjectiveSpecialLinearGroup
