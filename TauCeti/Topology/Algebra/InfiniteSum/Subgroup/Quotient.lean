/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.GroupTheory.Coset.Basic

/-!
# Sums over coset spaces

A function on a group `G` that is right invariant under a subgroup `L` is summed over `G ⧸ L` by
evaluating it at the chosen representatives `q.out` of the cosets. This file compares such sums for
two subgroups `L ≤ M`, and along an isomorphism of groups.

## Main results

* `Subgroup.tsum_quotient_out_of_le`: for `L ≤ M` and a right `M`-invariant function with values in
  `ℝ≥0∞`, the sum over `G ⧸ L` is `[M : L]` times the sum over `G ⧸ M`.
* `Subgroup.tsum_quotient_out_comp_mulEquiv`: reindexing along an isomorphism `ψ`, for a function
  that is right invariant under `ψ(L)`.
-/

public section

open scoped ENNReal

/-- For `L ≤ M`, the sum over `G ⧸ L` of a function that depends only on the cosets of `M` is the
index of `L` in `M` times its sum over `G ⧸ M`. The index may be infinite. -/
@[to_additive /-- For `L ≤ M`, the sum over `G ⧸ L` of a function that depends only on the cosets of
`M` is the index of `L` in `M` times its sum over `G ⧸ M`. The index may be infinite. -/]
theorem Subgroup.tsum_quotient_out_of_le {G : Type*} [Group G] {L M : Subgroup G} (hLM : L ≤ M)
    {f : G → ℝ≥0∞} (hf : ∀ g, ∀ k ∈ M, f (g * k) = f g) :
    ∑' q : G ⧸ L, f q.out = ENat.card (M ⧸ L.subgroupOf M) * ∑' q : G ⧸ M, f q.out := by
  let e := Subgroup.quotientEquivProdOfLE hLM
  -- the first component of `e` is the map `G ⧸ L → G ⧸ M` by definition
  have he (q : G ⧸ L) : f (e q).1.out = f q.out :=
    (Subgroup.apply_eq_apply_quotientMapOfLE hLM (f' := fun q ↦ f q.out)
      (f := fun q ↦ f q.out) (fun g ↦ by
      rw [QuotientGroup.apply_out_mk hf, QuotientGroup.apply_out_mk fun g k hk ↦
        hf g k (hLM hk)]) q).symm
  calc
    _ = ∑' p : (G ⧸ M) × (M ⧸ L.subgroupOf M), f p.1.out := by
      simp_rw [← he]
      exact e.tsum_eq fun p ↦ f p.1.out
    _ = _ := by rw [tsum_prod']; simp only [ENNReal.tsum_const, ENNReal.tsum_mul_left]

/-- Reindexing a sum over the cosets of `L` along an isomorphism `ψ`: if `f` is right invariant
under `ψ(L)`, then the sum of `f ∘ ψ` over `G ⧸ L` is the sum of `f` over `G' ⧸ ψ(L)`. -/
@[to_additive /-- Reindexing a sum over the cosets of `L` along an isomorphism `ψ`: if `f` is
invariant under translation by `ψ(L)`, then the sum of `f ∘ ψ` over `G ⧸ L` is the sum of `f` over
`G' ⧸ ψ(L)`. -/]
theorem Subgroup.tsum_quotient_out_comp_mulEquiv {G G' M : Type*} [Group G] [Group G']
    [AddCommMonoid M] [TopologicalSpace M] (L : Subgroup G) (ψ : G ≃* G') {f : G' → M}
    (hf : ∀ g, ∀ k ∈ L, f (g * ψ k) = f g) :
    ∑' q : G ⧸ L, f (ψ q.out) = ∑' q : G' ⧸ L.map ψ.toMonoidHom, f q.out := by
  rw [← (Equiv.ofBijective _ (Subgroup.mk_mulEquiv_out_bijective ψ (H := L)
    (H' := L.map ψ.toMonoidHom) fun _ ↦ by simp)).tsum_eq]
  refine tsum_congr fun q ↦ (QuotientGroup.apply_out_mk (H := L.map ψ.toMonoidHom) ?_ _).symm
  rintro g _ ⟨k, hk, rfl⟩
  exact hf g k hk
