/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LevelForms.Action
import TauCeti.LinearAlgebra.FixedSubmodule.Codimension

/-!
# Codimension of cyclic norm conditions on level forms

A translation has period `n` modulo the level if its `n`th power is the first positive power
lying in the level. When adjoining the translation leaves the arithmetic stabilizers trivial,
its fixed space has exactly `1/n` of the original dimension. Consequently, imposing several
cyclic norm conditions loses at most the sum of those shares, even when the periods differ.

This is the dimension argument of `New.Data.finrank_ker_one_sub_scalingGenerator_le` and
`New.Data.le_finrank_ramifiedSourceForms` in `grh/src/New/UpperBound/Size/ShortColumns.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`.
-/

public section

open Module Subgroup TauCeti

namespace Representation

variable {G K M : Type*} [Group G] [Field K] [AddCommGroup M] [Module K M]
  {J₀ J : Subgroup G} (ρ : Representation K Jᵐᵒᵖ M) (Γ : Subgroup G)
  (h : J₀ ≤ J) (hn : J ≤ normalizer (J₀ : Set G))

/-- The dimension lost to simultaneous cyclic norm conditions is at most the sum of the
original dimension divided by each translation's own least positive period. Only the single
cyclic enlargements need trivial stabilizers. -/
theorem finrank_le_finrank_iInf_ker_sum_pow_levelFormsAction_add
    [FiniteDimensional K M] [Finite (DoubleCoset.Quotient (Γ : Set G) J₀)]
    {ι : Type*} [Fintype ι] (z : ι → J) {n : ι → ℕ}
    (hz : ∀ i, IsLeast {k : ℕ | 0 < k ∧ (z i : G) ^ k ∈ J₀} (n i))
    (hfree : ∀ i g, mackeySubgroup g (J₀ ⊔ zpowers (z i : G)) Γ = ⊥) :
    finrank K (levelForms (ρ.comp (MonoidHom.op (inclusion h))) Γ) ≤
      finrank K (↥(⨅ i, LinearMap.ker
        (∑ j ∈ Finset.range (n i), (ρ.levelFormsAction Γ h hn (z i)) ^ j)) : Type _) +
      ∑ i, finrank K (levelForms (ρ.comp (MonoidHom.op (inclusion h))) Γ) / n i := by
  have hpow (i : ι) : (ρ.levelFormsAction Γ h hn (z i)) ^ n i = 1 := by
    rw [← map_pow, ← SubgroupClass.inclusion_right h (z i ^ n i)
      (by simpa only [coe_pow] using (hz i).1.2)]
    exact LinearMap.ext (ρ.levelFormsAction_apply_inclusion Γ h hn _)
  refine (LinearMap.finrank_le_finrank_iInf_ker_sum_pow_add _ hpow).trans
    (Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ ?_) _)
  exact (Nat.le_div_iff_mul_le (hz i).1.1).2 (by
    rw [mul_comm, ρ.mul_finrank_fixedSubmodule_levelFormsAction_eq_of_isLeast Γ h hn
      (z i) (hz i) (hfree i)])

/-- For translations with the same least positive period `n` modulo the level, the common
kernel of their cyclic norms loses at most one `1/n` share per translation, provided each
single cyclic enlargement has trivial stabilizers. No freeness of the joint enlargement
or commutativity of the translations is required. -/
theorem mul_finrank_iInf_ker_sum_pow_levelFormsAction_ge
    [FiniteDimensional K M] [Finite (DoubleCoset.Quotient (Γ : Set G) J₀)]
    {ι : Type*} [Fintype ι] (z : ι → J) {n : ℕ}
    (hz : ∀ i, IsLeast {k : ℕ | 0 < k ∧ (z i : G) ^ k ∈ J₀} n)
    (hfree : ∀ i g, mackeySubgroup g (J₀ ⊔ zpowers (z i : G)) Γ = ⊥) :
    (n - Fintype.card ι) * finrank K (levelForms (ρ.comp (MonoidHom.op (inclusion h))) Γ) ≤
      n * finrank K (↥(⨅ i, LinearMap.ker
        (∑ j ∈ Finset.range n, (ρ.levelFormsAction Γ h hn (z i)) ^ j)) : Type _) := by
  have hpow (i : ι) : (ρ.levelFormsAction Γ h hn (z i)) ^ n = 1 := by
    rw [← map_pow, ← SubgroupClass.inclusion_right h (z i ^ n)
      (by simpa only [coe_pow] using (hz i).1.2)]
    exact LinearMap.ext (ρ.levelFormsAction_apply_inclusion Γ h hn _)
  exact LinearMap.mul_finrank_iInf_ker_sum_pow_ge _ hpow fun i ↦
    (ρ.mul_finrank_fixedSubmodule_levelFormsAction_eq_of_isLeast Γ h hn (z i) (hz i) (hfree i)).le

end Representation
