/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.GroupAction.Transitive

/-!
# The action of a topological group on the cosets of a compact subgroup

Let `K` be a compact subgroup of a topological group `G`. The action of `G` on `G ⧸ K` by left
translation is proper (`QuotientGroup.properSMul_of_isCompact`): it is transitive, and the orbit map
of the coset `K` is the projection `G → G ⧸ K`, which is proper. The stabilizer of the coset `g K`
is `g K g⁻¹` (`TauCeti.stabilizer_quotientGroup_mk K g`), for any subgroup `K`.

Consequently an action for which some orbit map `g ↦ g • x` is a quotient map onto the whole space
is proper as soon as the stabilizer of `x` is compact
(`Topology.IsQuotientMap.properSMul_of_isCompact_stabilizer`).

A subgroup `N` of `G` may act properly on `G ⧸ K` even if `K` is not compact. This holds when
`G = N K`, the intersection `N ∩ K` is compact and the open mapping theorem applies to the orbit map
`N → G ⧸ K` (`QuotientGroup.properSMul_of_mul_eq_univ_of_isCompact_inf`): then `G ⧸ K` is the
quotient of `N` by `N ∩ K`. An example is `G = ℝ × ℝ` with `K = 0 × ℝ` and `N` a line other than
`K`.
-/

public section

namespace QuotientGroup

variable {G : Type*} [Group G] {K : Subgroup G}

/-- **A topological group acts properly on the cosets of a compact subgroup.** -/
theorem properSMul_of_isCompact [TopologicalSpace G] [IsTopologicalGroup G]
    (hK : IsCompact (K : Set G)) : ProperSMul G (G ⧸ K) :=
  MulAction.properSMul_of_proper_orbitMap (x := ((1 : G) : G ⧸ K)) <| by
    simpa only [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] using
      isProperMap_mk_of_isCompact hK

end QuotientGroup

open Topology in
/-- **Homogeneous spaces with compact stabilizer.** If the orbit map `g ↦ g • x` of a topological
group `G` is a quotient map onto `X` and the stabilizer of `x` is compact, then `G` acts properly on
`X`. -/
theorem Topology.IsQuotientMap.properSMul_of_isCompact_stabilizer {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] [TopologicalSpace X] {x : X}
    (hq : IsQuotientMap fun g : G ↦ g • x)
    (hx : IsCompact (MulAction.stabilizer G x : Set G)) : ProperSMul G X := by
  have := hq.continuousSMul
  have := (MulAction.isPretransitive_iff_base (G := G) x).2 hq.surjective
  have h (a b : G) : b • x = a • x ↔ a⁻¹ * b ∈ MulAction.stabilizer G x := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
  refine MulAction.properSMul_of_proper_orbitMap (x := x) ?_
  convert (hq.quotientGroupHomeomorph h).isProperMap.comp
    (QuotientGroup.isProperMap_mk_of_isCompact hx) using 1
  ext g
  simp

open MulAction in
open scoped Pointwise in
/-- **Proper actions of a complementary subgroup.** Let `N` and `K` be subgroups of a topological
group `G` with `N K = G` and `N ∩ K` compact. Suppose that `N` is σ-compact and that `G ⧸ K` is a
Hausdorff Baire space; the second condition holds if `G` is locally compact and `K` is closed. Then
`N` acts properly on `G ⧸ K`. -/
theorem QuotientGroup.properSMul_of_mul_eq_univ_of_isCompact_inf {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {N K : Subgroup G} [SigmaCompactSpace N]
    [BaireSpace (G ⧸ K)] [T2Space (G ⧸ K)] (h : (N : Set G) * (K : Set G) = Set.univ)
    (hNK : IsCompact ((N ⊓ K : Subgroup G) : Set G)) : ProperSMul N (G ⧸ K) := by
  have : IsPretransitive N (G ⧸ K) := by
    refine (isPretransitive_iff_base ((1 : G) : G ⧸ K)).2 (QuotientGroup.mk_surjective.forall.2 ?_)
    intro g
    obtain ⟨n, hn, k, hk, rfl⟩ := Set.mem_mul.1 (h ▸ Set.mem_univ g)
    exact ⟨⟨n, hn⟩, by simp [Subgroup.smul_def, QuotientGroup.mk_mul_of_mem n hk]⟩
  refine (TauCeti.isOpenQuotientMap_smul_of_sigmaCompact (G := N)
    ((1 : G) : G ⧸ K)).isQuotientMap.properSMul_of_isCompact_stabilizer ?_
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  convert hNK
  ext n
  simp [Subgroup.smul_def, and_comm]
