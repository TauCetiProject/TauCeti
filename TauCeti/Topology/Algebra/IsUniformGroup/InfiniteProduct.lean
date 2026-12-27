/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic.Group

/-!
# Ordered infinite products in complete groups

Let `G` be a complete topological group, not necessarily commutative, and let `F 0 ≥ F 1 ≥ ⋯` be
closed subgroups that shrink to the identity: every neighbourhood of `1` contains some `F k`. For
elements `g k ∈ F k` the ordered products `g 0 * g 1 * ⋯ * g (k - 1)` converge
(`Subgroup.exists_tendsto_prod_and_forall_inv_mul_mem`). The subgroups need not be normal.
-/

public section

open Filter Topology

namespace Subgroup

variable {G : Type*} [Group G] [UniformSpace G] [IsLeftUniformGroup G] [CompleteSpace G]

/-- **Convergence of infinite products.** Let `F` be a decreasing sequence of closed subgroups of a
complete group, shrinking to the identity. If `g k ∈ F k` for all `k`, then the products
`g 0 * ⋯ * g (k - 1)` converge to an element `x`, and `x` agrees with the `k`-th product up to right
multiplication by an element of `F k`. -/
theorem exists_tendsto_prod_and_forall_inv_mul_mem {F : ℕ → Subgroup G} (hF : Antitone F)
    (hsmall : Tendsto (fun k ↦ (F k : Set G)) atTop (𝓝 1).smallSets)
    (hclosed : ∀ k, IsClosed (F k : Set G)) {g : ℕ → G} (hg : ∀ k, g k ∈ F k) :
    ∃ x, Tendsto (fun k ↦ ((List.range k).map g).prod) atTop (𝓝 x) ∧
      ∀ k, ((List.range k).map g).prod⁻¹ * x ∈ F k := by
  set P : ℕ → G := fun k ↦ ((List.range k).map g).prod
  have hP {k n : ℕ} (hkn : k ≤ n) : (P k)⁻¹ * P n ∈ F k := by
    induction n, hkn using Nat.le_induction with
    | base => simp
    | succ n hkn ih =>
      have : P (n + 1) = P n * g n := List.prod_range_succ g n
      rw [this, ← mul_assoc]
      exact mul_mem ih (hF hkn (hg n))
  have hcauchy : CauchySeq P := by
    rw [cauchySeq_iff_tendsto, uniformity_eq_comap_inv_mul_nhds_one, tendsto_comap_iff]
    intro s hs
    obtain ⟨k, hk⟩ := (hsmall.eventually (eventually_smallSets_subset.mpr hs)).exists
    have hmem {m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) : (P m)⁻¹ * P n ∈ F k := by
      have : (P m)⁻¹ * P n = ((P k)⁻¹ * P m)⁻¹ * ((P k)⁻¹ * P n) := by group
      exact this ▸ mul_mem (inv_mem (hP hm)) (hP hn)
    exact (eventually_ge_atTop (k, k)).mono fun n hn ↦ hk (hmem hn.1 hn.2)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨x, hx, fun k ↦ (hclosed k).mem_of_tendsto (hx.const_mul _)
    ((eventually_ge_atTop k).mono fun _ ↦ hP)⟩

end Subgroup
