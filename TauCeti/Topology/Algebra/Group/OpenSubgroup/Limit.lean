/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Nonarchimedean.OpenSubgroupBasis
import TauCeti.Topology.Algebra.GroupAction.LevelTower.Limit

/-!
# A group as the limit of its coset spaces by all open subgroups

For a topological group `G`, the map `g ↦ (g K)_K` sends `G` into the product of the discrete
coset spaces `G ⧸ K`, where `K` ranges over all open subgroups, not only the normal ones. A
family `x K` is compatible when a representative of `x K` represents `x K'` for every inclusion
`K ≤ K'`. This file describes the image of the map in terms of compatible families, without
assuming that `G` is compact.

* In a T₀ group in which the open subgroups form a basis of neighbourhoods of `1`, the map is a
  topological embedding.
* If some open subgroup `K₀` is compact, every compatible family is the image of an element of
  `G`.
* Together, the group is homeomorphic to the subspace of compatible families.

The coset space `G ⧸ K` is the orbit space of the right translation action of `K` on `G`, so the
first two statements are the case `X = G` of `TauCeti.MulAction.isEmbedding_pi_mk` and
`TauCeti.MulAction.exists_forall_mk_eq`, for a group acting on a space `X`.

## Main results

* `TauCeti.isEmbedding_pi_mk_openSubgroup`: the map `G → ∀ K, G ⧸ K` is a topological
  embedding.
* `TauCeti.exists_forall_mk_eq_openSubgroup`: a compatible family of cosets comes from an
  element of `G`, if some open subgroup is compact.
* `TauCeti.existsUnique_forall_mk_eq_openSubgroup`: the element is unique.
* `TauCeti.range_pi_mk_openSubgroup`: the range of the map is the set of compatible families.

## References

The compatibility condition on representatives generalizes `TauCeti.existsUnique_forall_mk_eq`,
which treats compact groups.

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343 (2017), Lemma 10.13 and its proof.
-/

public section

open Filter Topology

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- In a T₀ group whose open subgroups form a basis of neighbourhoods of `1`, the map to the
product of the coset spaces `G ⧸ K` over all open subgroups `K` is a topological embedding. All open
subgroups are used, not only the normal ones: without compactness, the normal open subgroups need
not form a basis of neighbourhoods of `1`. -/
theorem isEmbedding_pi_mk_openSubgroup [NonarchimedeanGroup G] [T0Space G] :
    IsEmbedding fun (g : G) (K : OpenSubgroup G) ↦ (g : G ⧸ K.toSubgroup) := by
  -- `G ⧸ K` is by definition the orbit space of the right translation action of `K` on `G`.
  refine MulAction.isEmbedding_pi_mk (G := Gᵐᵒᵖ) (H := fun K : OpenSubgroup G ↦ K.toSubgroup.op)
    fun s hs ↦ ?_
  obtain ⟨K, -, hK⟩ := (NonarchimedeanGroup.nhds_one_hasBasis_openSubgroup G).mem_iff.1
    (MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hs)
  exact ⟨K, fun g hg ↦ hK hg⟩

variable [SeparatelyContinuousMul G]

/-- **Compatible cosets of the open subgroups come from a group element.** If some open
subgroup `K₀` is compact, then a family of cosets `x K` of the open subgroups `K`, such that a
representative of `x K` represents `x K'` whenever `K ≤ K'`, is realized by an element of `G`.
Neither compactness of `G` nor normality of the subgroups is assumed. -/
theorem exists_forall_mk_eq_openSubgroup {K₀ : OpenSubgroup G} (hK₀ : IsCompact (K₀ : Set G))
    (x : ∀ K : OpenSubgroup G, G ⧸ K.toSubgroup)
    (hx : ∀ K K' : OpenSubgroup G, K ≤ K' → ∀ g : G,
      (g : G ⧸ K.toSubgroup) = x K → (g : G ⧸ K'.toSubgroup) = x K') :
    ∃ g : G, ∀ K : OpenSubgroup G, (g : G ⧸ K.toSubgroup) = x K := by
  -- `G ⧸ K` is by definition the orbit space of the right translation action of `K` on `G`.
  refine MulAction.exists_forall_mk_eq (G := Gᵐᵒᵖ) (H := fun K : OpenSubgroup G ↦ K.toSubgroup.op)
    (fun K K' h ↦ Subgroup.op_le_op_iff.2 h)
    (fun K ↦ K.isOpen.preimage MulOpposite.continuous_unop)
    (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 hK₀) x fun K K' h ↦ ?_
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (x K)
  rw [← hg]
  exact hx K K' h g hg

omit [SeparatelyContinuousMul G] in
/-- **Uniqueness and existence.** In a T₀ group whose open subgroups form a basis of
neighbourhoods of `1` and which has a compact open subgroup, a compatible family of cosets of
the open subgroups is realized by exactly one element of `G`. -/
theorem existsUnique_forall_mk_eq_openSubgroup [NonarchimedeanGroup G] [T0Space G]
    {K₀ : OpenSubgroup G} (hK₀ : IsCompact (K₀ : Set G))
    (x : ∀ K : OpenSubgroup G, G ⧸ K.toSubgroup)
    (hx : ∀ K K' : OpenSubgroup G, K ≤ K' → ∀ g : G,
      (g : G ⧸ K.toSubgroup) = x K → (g : G ⧸ K'.toSubgroup) = x K') :
    ∃! g : G, ∀ K : OpenSubgroup G, (g : G ⧸ K.toSubgroup) = x K := by
  obtain ⟨g, hg⟩ := exists_forall_mk_eq_openSubgroup hK₀ x hx
  exact ⟨g, hg, fun h hh ↦ isEmbedding_pi_mk_openSubgroup.injective
    (funext fun K ↦ (hh K).trans (hg K).symm)⟩

/-- The range of the map `G → ∀ K, G ⧸ K` over the open subgroups `K` is the set of compatible
families, if some open subgroup is compact. If moreover `G` is T₀ and nonarchimedean, then `G` is
homeomorphic to this subspace by `isEmbedding_pi_mk_openSubgroup`. -/
theorem range_pi_mk_openSubgroup {K₀ : OpenSubgroup G} (hK₀ : IsCompact (K₀ : Set G)) :
    Set.range (fun (g : G) (K : OpenSubgroup G) ↦ (g : G ⧸ K.toSubgroup)) =
      {x : ∀ K : OpenSubgroup G, G ⧸ K.toSubgroup | ∀ K K' : OpenSubgroup G, K ≤ K' →
        ∀ g : G, (g : G ⧸ K.toSubgroup) = x K → (g : G ⧸ K'.toSubgroup) = x K'} := by
  refine Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨h, rfl⟩ K K' hKK' g hg
    exact QuotientGroup.eq.2 (hKK' (QuotientGroup.eq.1 hg))
  · obtain ⟨g, hg⟩ := exists_forall_mk_eq_openSubgroup hK₀ x hx
    exact ⟨g, funext hg⟩

end TauCeti
