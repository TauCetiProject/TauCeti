/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.RestrictedProduct.Basic
import TauCeti.Topology.Algebra.RestrictedProduct.ProductLevel
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Smooth representations of a restricted product of groups

The vectors of a smooth representation of a restricted product `Πʳ i, [G i, K i]` of topological
groups are fixed by large subgroups of product form.

## Main results

* `Representation.eventually_forall_mem_apply_mulSingle_eq_self`: a vector of a smooth
  representation is fixed by almost all `K i`.
* `Representation.exists_compactOpen_product_le_stabilizer`: a vector of a smooth representation is
  fixed by a compact open product `∏ V i` with `V i ≤ K i`, and equality for almost all `i`.
-/

public section

open Filter TauCeti
open scoped RestrictedProduct

namespace Representation

variable {ι : Type*} {k : Type*} {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {U : Type*} [CommSemiring k] [AddCommMonoid U] [Module k U] [∀ i, TopologicalSpace (G i)]
  (τ : Representation k (Πʳ i, [G i, K i]) U) [IsSmooth τ]

/-- **A vector of a smooth representation of a restricted product of groups is fixed by almost all
of the reference subgroups.** -/
theorem eventually_forall_mem_apply_mulSingle_eq_self [DecidableEq ι] (u : U) :
    ∀ᶠ i in cofinite, ∀ g ∈ K i, τ (RestrictedProduct.mulSingle K i g) u = u :=
  ((τ.stabilizer u).eventually_le_comap_mulSingle (IsSmooth.isOpen_stabilizer u)).mono
    fun _ hi _ hg ↦ mem_stabilizer.1 (hi hg)

/-- **A vector of a smooth representation of a restricted product of groups is fixed by a compact
open product level** `∏ V i`, with `V i ≤ K i`, and equality for almost all `i`, if the reference
subgroups `K i` are compact and open. -/
theorem exists_compactOpen_product_le_stabilizer [∀ i, IsTopologicalGroup (G i)]
    (hKo : ∀ i, IsOpen (K i : Set (G i))) (hKc : ∀ i, IsCompact (K i : Set (G i))) (u : U) :
    ∃ V : ∀ i, Subgroup (G i), (∀ i, IsOpen (V i : Set (G i))) ∧
      (∀ i, IsCompact (V i : Set (G i))) ∧ (∀ i, V i ≤ K i) ∧ (∀ᶠ i in cofinite, V i = K i) ∧
      integralSubgroupOf K V ≤ τ.stabilizer u := by
  have : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨hKo⟩
  have ho := (IsSmooth.isOpen_stabilizer (ρ := τ) u).inter (isOpen_integralSubgroup K hKo)
  obtain ⟨V, hVo, hVc, hVK, hV⟩ := exists_compactOpen_product_le hKo
    ⟨τ.stabilizer u ⊓ integralSubgroup K, ho⟩ ((isCompact_integralSubgroup K hKc).of_isClosed_subset
      (Subgroup.isClosed_of_isOpen _ ho) Set.inter_subset_right)
  exact ⟨V, hVo, hVc, (integralSubgroupOf_le_integralSubgroup_iff K V).1 (hV.trans inf_le_right),
    hVK, hV.trans inf_le_left⟩

end Representation
