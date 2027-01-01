/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
import TauCeti.Topology.Compactness.Compact.Directed

/-!
# Directed intersections and homomorphisms into groups with no small subgroups

A continuous homomorphism into a group with no small subgroups that kills the intersection of a
downward directed family of closed subgroups, one compact, kills a member of the family
(`ContinuousMonoidHom.exists_le_ker_of_directed_of_hasNoSmallSubgroups`). In particular, a character
that is trivial on such an intersection is trivial on one of the subgroups.
-/

public section

open Set Topology

namespace ContinuousMonoidHom

variable {G G' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

/-- Let `K` be a family of closed subgroups, directed downwards and at least one of them compact.
If a continuous homomorphism into a group with no small subgroups is trivial on the intersection of
the `K i`, then it is trivial on some `K i`. -/
@[to_additive /-- Let `K` be a family of closed additive subgroups, directed downwards and at least
one of them compact. If a continuous additive homomorphism into an additive group with no small
additive subgroups is trivial on the intersection of the `K i`, then it is trivial on some
`K i`. -/]
theorem exists_le_ker_of_directed_of_hasNoSmallSubgroups
    (f : G →ₜ* G') (hG' : TauCeti.HasNoSmallSubgroups G') {ι : Type*} {K : ι → Subgroup G} {i₀ : ι}
    (hdir : Directed (· ≥ ·) K) (hclosed : ∀ i, IsClosed (K i : Set G))
    (hcomp : IsCompact (K i₀ : Set G)) (h : ⨅ i, K i ≤ f.ker) : ∃ i, K i ≤ f.ker := by
  obtain ⟨U, hU, hbot⟩ := TauCeti.hasNoSmallSubgroups_iff.mp hG'
  have hN : f ⁻¹' U ∈ 𝓝ˢ (⋂ i, (K i : Set G)) := by
    refine mem_nhdsSet_iff_forall.2 fun x hx ↦ f.continuous.continuousAt.preimage_mem_nhds ?_
    have hx1 : f x = 1 := MonoidHom.mem_ker.mp (h (Subgroup.mem_iInf.2 (mem_iInter.1 hx)))
    simpa only [ContinuousMonoidHom.coe_toContinuousMap, hx1] using hU
  obtain ⟨i, hi⟩ := IsCompact.exists_subset_of_directed (V := fun i ↦ (K i : Set G)) hcomp
    hclosed hdir hN
  refine ⟨i, (Subgroup.map_eq_bot_iff _).1 (hbot ((K i).map f.toMonoidHom) ?_)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hi hx

end ContinuousMonoidHom
