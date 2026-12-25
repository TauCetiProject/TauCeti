/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Involutions of the projective line

An element of `PSL(2, K)` over a field `K` that exchanges two distinct points of the projective line
squares to the identity. In a subgroup without nonidentity involutions, the setwise stabilizer of a
pair of distinct points therefore fixes both points.

## Main declarations

* `Matrix.ProjectiveSpecialLinearGroup.sq_eq_one_of_ne_of_smul_eq_of_smul_eq` states that an element
  exchanging two distinct points of `OnePoint K` squares to the identity.
* `Matrix.ProjectiveSpecialLinearGroup.stabilizer_pair_eq_fixingSubgroup` identifies the setwise
  stabilizer of a distinct pair in a subgroup without nonidentity involutions.
-/

public section

open MulAction
open scoped MatrixGroups OnePoint Pointwise

namespace Matrix.ProjectiveSpecialLinearGroup

/-- An element of `PSL(2, K)` exchanging two distinct points of the projective line squares to the
identity. -/
theorem sq_eq_one_of_ne_of_smul_eq_of_smul_eq {K : Type*} [Field K] [DecidableEq K]
    {k : PSL(2, K)} {ξ η : OnePoint K} (hne : ξ ≠ η) (h₀ : k • ξ = η) (h₁ : k • η = ξ) :
    k ^ 2 = 1 := by
  obtain ⟨g, rfl, rfl⟩ := OnePoint.exists_psl_smul_zero_infty_eq hne
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (MulAut.conj g⁻¹ k)
  have ha₀ : (A : PSL(2, K)) • ((0 : K) : OnePoint K) = ∞ := by
    rw [hA, MulAut.conj_apply, inv_inv, mul_smul, mul_smul, h₀, inv_smul_smul]
  have ha₁ : (A : PSL(2, K)) • (∞ : OnePoint K) = (0 : K) := by
    rw [hA, MulAut.conj_apply, inv_inv, mul_smul, mul_smul, h₁, inv_smul_smul]
  have htr : (A : Matrix (Fin 2) (Fin 2) K).trace = 0 := by
    rw [trace_fin_two, (mk_smul_infty_eq_coe_iff.1 ha₁).2, (mk_smul_zero_eq_infty_iff A).1 ha₀,
      zero_mul, zero_add]
  apply (MulAut.conj g⁻¹).injective
  rw [map_pow, map_one, ← hA, ← QuotientGroup.mk_pow,
    SpecialLinearGroup.sq_eq_neg_one_of_trace_eq_zero htr, mk_neg, QuotientGroup.mk_one]

/-- In a subgroup of `PSL(2, K)` without nonidentity involutions, the setwise stabilizer of
two distinct projective points fixes both points. -/
theorem stabilizer_pair_eq_fixingSubgroup {K : Type*} [Field K] [DecidableEq K]
    {Γ : Subgroup PSL(2, K)} (hΓ : ∀ a : Γ, a ^ 2 = 1 → a = 1)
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

end Matrix.ProjectiveSpecialLinearGroup
