/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Basic
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Subgroups of pro-p groups

The pro-`p` property passes from a profinite group to each of its subgroups. Given an open normal
subgroup `V` of a subgroup `H`, profiniteness supplies an open normal subgroup `N` of the ambient
group whose pullback to `H` lies in `V`. The quotient `H / V` is then a quotient of a subgroup of
the finite `p`-group `G / N`.

Closedness of `H` is not needed for this result. It is needed only when the subgroup itself must
inherit the profinite typeclass stack.

The same factorization characterizes the pro-`p` property of an arbitrary subgroup by its images
in the ambient finite quotients. It also shows that taking the topological closure neither creates
nor destroys the pro-`p` property. This closure form is useful when a subgroup is first generated
algebraically and then promoted to a profinite subgroup.

## Main results

* `Subgroup.isProP_iff_isPGroup_map_mk'`: a subgroup is pro-`p` exactly when all its images
  in the ambient finite continuous quotients are `p`-groups.
* `IsProP.subgroup`, `IsProP.mono`: in a profinite group, the pro-`p` property passes to subgroups.
* `IsProP.comap_of_continuousMulEquiv`: the preimage of a pro-`p` subgroup under a homomorphism
  that is a topological group isomorphism onto a subgroup is pro-`p`.
* `IsProP.topologicalAbelianization`: the topological abelianization of a subgroup of a pro-`p`
  group is pro-`p`.
* `IsProP.topologicalClosure`, `Subgroup.isProP_topologicalClosure_iff`: the topological closure
  of a pro-`p` subgroup is pro-`p`, and the converse holds as well.
* `IsProP.tendsto_pow_pow_of_mem`: if `g` belongs to a compact, totally disconnected
  pro-`p` subgroup, the powers `g ^ (p ^ n)` converge to the identity.
* `IsProP.of_isInducing`: a topological group with the topology induced by a homomorphism to a
  topological group is pro-`p` if the image lies in a compact, totally disconnected pro-`p`
  subgroup.
* `IsProP.exists_index_eq_pow`: in a pro-`p` group the index of an open subgroup of finite index is
  a power of `p`.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 2.2.
-/

public section

namespace TauCeti

variable {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- A subgroup of a profinite group is pro-`p` exactly when its image in every finite
continuous quotient of the ambient group is a `p`-group. -/
theorem _root_.Subgroup.isProP_iff_isPGroup_map_mk' (H : Subgroup G) :
    IsProP p H ↔ ∀ U : OpenNormalSubgroup G,
      IsPGroup p (H.map (QuotientGroup.mk' U.toSubgroup)) := by
  constructor
  · exact fun hH U ↦ hH.isPGroup_map_mk' U
  · intro himage
    rw [isProP_iff]
    intro V
    obtain ⟨U, φ, hφ⟩ := H.exists_openNormalSubgroup_surjective_map_mk' V
    exact (himage U).of_surjective φ hφ

namespace IsProP

/-- Every subgroup of a pro-`p` profinite group is pro-`p` in the subspace topology.

In particular, a closed subgroup is again a profinite pro-`p` group, since closed subgroups
inherit the remaining profinite instances. -/
theorem subgroup (hG : IsProP p G) (H : Subgroup G) : IsProP p H := by
  exact H.isProP_iff_isPGroup_map_mk'.mpr fun U ↦ (isProP_iff.mp hG U).to_subgroup _

/-- The pro-`p` property is antitone on the subgroups of a profinite group. -/
theorem mono {K H : Subgroup G} (hH : IsProP p H) (hKH : K ≤ H) : IsProP p K := by
  rw [K.isProP_iff_isPGroup_map_mk']
  intro U
  exact (hH.isPGroup_map_mk' U).of_injective
    (Subgroup.inclusion (Subgroup.map_mono hKH)) (Subgroup.inclusion_injective _)

/-- The preimage of a pro-`p` subgroup `P` of a profinite group under a homomorphism `f : H →* G`
is pro-`p` when `f` is a topological group isomorphism `e : H ≃ₜ* U` onto a subgroup `U`: the
isomorphism carries the preimage onto `P ⊓ U`, viewed in `U`. -/
theorem comap_of_continuousMulEquiv {H : Type*} [Group H] [TopologicalSpace H] {P : Subgroup G}
    (hP : IsProP p P) {U : Subgroup G} (e : H ≃ₜ* U) {f : H →* G}
    (hf : ∀ h, (e h : G) = f h) : IsProP p (P.comap f) := by
  obtain rfl : f = U.subtype.comp ((e : H ≃* U) : H →* U) := MonoidHom.ext fun h ↦ (hf h).symm
  rw [← Subgroup.comap_comap, Subgroup.comap_subtype, isProP_congr (e.subgroupMap _),
    Subgroup.map_comap_eq_self_of_surjective e.surjective, ← Subgroup.inf_subgroupOf_right,
    Subgroup.isProP_subgroupOf_iff inf_le_right]
  exact hP.mono inf_le_left

/-- The topological abelianization of a subgroup of a pro-`p` group is pro-`p`. -/
theorem topologicalAbelianization (hG : IsProP p G) (N : Subgroup G) :
    IsProP p (TopologicalAbelianization N) :=
  (hG.subgroup N).quotient _

end IsProP

/-- Taking the topological closure of a subgroup of a profinite group preserves and reflects the
pro-`p` property. -/
@[simp]
theorem _root_.Subgroup.isProP_topologicalClosure_iff (H : Subgroup G) :
    IsProP p H.topologicalClosure ↔ IsProP p H := by
  rw [H.topologicalClosure.isProP_iff_isPGroup_map_mk', H.isProP_iff_isPGroup_map_mk']
  apply forall_congr'
  intro U
  rw [Subgroup.map_topologicalClosure_quotient_eq]

namespace IsProP

/-- The topological closure of a pro-`p` subgroup of a profinite group is pro-`p`. -/
theorem topologicalClosure {H : Subgroup G} (hH : IsProP p H) :
    IsProP p H.topologicalClosure :=
  H.isProP_topologicalClosure_iff.mpr hH

end IsProP

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
open Filter Topology in
/-- If `g` belongs to a compact, totally disconnected pro-`p` subgroup, the powers
`g ^ (p ^ n)` converge to the identity in the ambient group. -/
theorem IsProP.tendsto_pow_pow_of_mem {H : Subgroup G} {g : G}
    (hH : IsProP p H) (hc : IsCompact (H : Set G)) [TotallyDisconnectedSpace H]
    (hg : g ∈ H) : Tendsto (fun n : ℕ ↦ g ^ p ^ n) atTop (𝓝 1) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc
  have hlim := hH.tendsto_pow_pow ⟨g, hg⟩
  simpa only [Function.comp_def, Subgroup.coe_pow, Subgroup.coe_one] using
    (continuous_subtypeVal.tendsto (1 : H)).comp hlim

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Let `P` be a compact, totally disconnected pro-`p` subgroup of a topological group `G`. A
topological group that carries the topology induced by a homomorphism to `G` with image in `P` is
pro-`p`. -/
theorem IsProP.of_isInducing {P : Subgroup G} (hP : IsProP p P) (hc : IsCompact (P : Set G))
    [TotallyDisconnectedSpace P] {H : Type*} [Group H] [TopologicalSpace H] {f : H →* G}
    (hf : Topology.IsInducing f) (hfP : f.range ≤ P) : IsProP p H := by
  refine isProP_of_tendsto_pow_pow fun x ↦ hf.tendsto_nhds_iff.mpr ?_
  simpa only [Function.comp_def, map_pow, map_one] using
    hP.tendsto_pow_pow_of_mem hc (hfP ⟨x, rfl⟩)

/-- In a pro-`p` group with separately continuous multiplication, for instance a topological group,
the index of an open subgroup of finite index is a power of `p`. If the group is compact, every open
subgroup has finite index (`OpenSubgroup.finiteIndex_toSubgroup`). -/
theorem IsProP.exists_index_eq_pow {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [Fact p.Prime] (hG : IsProP p G) (U : OpenSubgroup G)
    [U.toSubgroup.FiniteIndex] : ∃ n : ℕ, U.toSubgroup.index = p ^ n := by
  obtain ⟨V, hVU, _⟩ := U.exists_openNormalSubgroup_le
  -- The index of `U` is that of its image in the finite `p`-group `G ⧸ V`.
  obtain ⟨n, hn⟩ := (isProP_iff.mp hG V).index (U.toSubgroup.map (QuotientGroup.mk' V.toSubgroup))
  rw [Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective _)
    (by rwa [QuotientGroup.ker_mk'])] at hn
  exact ⟨n, hn⟩

end TauCeti
