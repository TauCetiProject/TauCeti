/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.Algebra.Nonarchimedean.OpenSubgroupBasis

/-!
# A group as the limit of its coset spaces by all open subgroups

For a topological group `G`, the map `g ↦ (g K)_K` sends `G` into the product of the discrete
coset spaces `G ⧸ K`, where `K` ranges over all open subgroups, not only the normal ones. A
family `x K` is compatible when a representative of `x K` represents `x K'` for every inclusion
`K ≤ K'`. This file describes the image of the map in terms of compatible families, without
assuming that `G` is compact.

* In a T1 group in which the open subgroups form a basis of neighbourhoods of `1`, the map is a
  topological embedding.
* If some open subgroup `K₀` is compact, every compatible family is the image of an element of
  `G`: the cosets of the open subgroups inside `K₀` form a directed family of closed subsets of
  one compact coset.
* Together, the group is homeomorphic to the subspace of compatible families.

## Main results

* `TauCeti.isEmbedding_pi_mk_openSubgroup`: the map `G → ∀ K, G ⧸ K` is a topological
  embedding.
* `TauCeti.exists_forall_mk_eq_openSubgroup`: a compatible family of cosets comes from an
  element of `G`, if some open subgroup is compact.
* `TauCeti.existsUnique_forall_mk_eq_openSubgroup`: the element is unique.
* `TauCeti.range_pi_mk_openSubgroup`: the range of the map is the set of compatible families.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Lemma 10.13 and its proof.
-/

public section

open Filter Topology

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- In a T1 group whose open subgroups form a basis of neighbourhoods of `1`, the map to the
product of the coset spaces `G ⧸ K` over all open subgroups `K` is a topological embedding. The
cosets of the normal open subgroups only are not needed. -/
theorem isEmbedding_pi_mk_openSubgroup [NonarchimedeanGroup G] [T1Space G] :
    IsEmbedding fun (g : G) (K : OpenSubgroup G) ↦ (g : G ⧸ K.toSubgroup) := by
  have : ∀ K : OpenSubgroup G, DiscreteTopology (G ⧸ K.toSubgroup) :=
    fun K ↦ QuotientGroup.discreteTopology K.isOpen
  have hcont : Continuous fun (g : G) (K : OpenSubgroup G) ↦ (g : G ⧸ K.toSubgroup) :=
    continuous_pi fun _ ↦ QuotientGroup.continuous_mk
  refine ⟨isInducing_iff_nhds.2 fun g ↦ le_antisymm ?_ ?_, fun g h hgh ↦ ?_⟩
  · exact Filter.map_le_iff_le_comap.1 (hcont.tendsto g)
  · refine Filter.le_def.2 fun s hs ↦ ?_
    have hmul : Continuous fun x : G ↦ g * x := continuous_const.mul continuous_id
    have hs' : (fun x ↦ g * x) ⁻¹' s ∈ 𝓝 (1 : G) :=
      hmul.continuousAt.preimage_mem_nhds (by simpa using hs)
    obtain ⟨K, -, hK⟩ := (NonarchimedeanGroup.nhds_one_hasBasis_openSubgroup G).mem_iff.1 hs'
    refine Filter.mem_comap.2 ⟨(fun y : ∀ K : OpenSubgroup G, G ⧸ K.toSubgroup ↦ y K) ⁻¹'
      {(g : G ⧸ K.toSubgroup)}, ?_, fun h hh ↦ ?_⟩
    · exact IsOpen.mem_nhds ((isOpen_discrete _).preimage (continuous_apply K)) rfl
    · have hh' : (h : G ⧸ K.toSubgroup) = g := hh
      have hmem : g⁻¹ * h ∈ K := QuotientGroup.eq.1 hh'.symm
      simpa using hK hmem
  · by_contra hne
    have h1 : (1 : G) ≠ g⁻¹ * h := fun e ↦ hne (inv_mul_eq_one.1 e.symm)
    obtain ⟨K, -, hK⟩ := (NonarchimedeanGroup.nhds_one_hasBasis_openSubgroup G).mem_iff.1
      (isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.2 h1))
    exact hK (QuotientGroup.eq.1 (congrFun hgh K)) rfl

variable [IsTopologicalGroup G]

/-- **Compatible cosets of the open subgroups come from a group element.** If some open
subgroup `K₀` is compact, then a family of cosets `x K` of the open subgroups `K`, such that a
representative of `x K` represents `x K'` whenever `K ≤ K'`, is realized by an element of `G`.
Neither compactness of `G` nor normality of the subgroups is assumed. -/
theorem exists_forall_mk_eq_openSubgroup {K₀ : OpenSubgroup G} (hK₀ : IsCompact (K₀ : Set G))
    (x : ∀ K : OpenSubgroup G, G ⧸ K.toSubgroup)
    (hx : ∀ K K' : OpenSubgroup G, K ≤ K' → ∀ g : G,
      (g : G ⧸ K.toSubgroup) = x K → (g : G ⧸ K'.toSubgroup) = x K') :
    ∃ g : G, ∀ K : OpenSubgroup G, (g : G ⧸ K.toSubgroup) = x K := by
  have : ∀ K : OpenSubgroup G, DiscreteTopology (G ⧸ K.toSubgroup) :=
    fun K ↦ QuotientGroup.discreteTopology K.isOpen
  have hclosed (K : OpenSubgroup G) :
      IsClosed ((fun g : G ↦ (g : G ⧸ K.toSubgroup)) ⁻¹' {x K}) :=
    isClosed_singleton.preimage QuotientGroup.continuous_mk
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (x K₀)
  -- The coset `C` of `K₀` that must contain the common representative.
  have hCsub : (fun g : G ↦ (g : G ⧸ K₀.toSubgroup)) ⁻¹' {x K₀} ⊆
      (fun y ↦ g₀ * y) '' (K₀ : Set G) := fun g hg ↦
    ⟨g₀⁻¹ * g, QuotientGroup.eq.1
      (hg₀.trans (show (g : G ⧸ K₀.toSubgroup) = x K₀ from hg).symm), by simp⟩
  have hCcompact : IsCompact ((fun g : G ↦ (g : G ⧸ K₀.toSubgroup)) ⁻¹' {x K₀}) :=
    (hK₀.image (continuous_const.mul continuous_id)).of_isClosed_subset (hclosed K₀) hCsub
  let t : {K : OpenSubgroup G // K ≤ K₀} → Set G := fun K ↦
    (fun g : G ↦ (g : G ⧸ K.val.toSubgroup)) ⁻¹' {x K.val} ∩
      (fun g : G ↦ (g : G ⧸ K₀.toSubgroup)) ⁻¹' {x K₀}
  have hdir : Directed (· ⊇ ·) t := fun K₁ K₂ ↦
    ⟨⟨K₁.val ⊓ K₂.val, inf_le_left.trans K₁.property⟩,
      fun g hg ↦ ⟨hx _ _ inf_le_left g hg.1, hg.2⟩,
      fun g hg ↦ ⟨hx _ _ inf_le_right g hg.1, hg.2⟩⟩
  have hne (K : {K : OpenSubgroup G // K ≤ K₀}) : (t K).Nonempty := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (x K.val)
    exact ⟨g, hg, hx _ _ K.property g hg⟩
  have : Nonempty {K : OpenSubgroup G // K ≤ K₀} := ⟨⟨K₀, le_rfl⟩⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir hne
    (fun K ↦ hCcompact.inter_left (hclosed K.val)) fun K ↦ (hclosed K.val).inter (hclosed K₀)
  refine ⟨g, fun K ↦ ?_⟩
  exact hx (K ⊓ K₀) K inf_le_left g (Set.mem_iInter.1 hg ⟨K ⊓ K₀, inf_le_right⟩).1

omit [IsTopologicalGroup G] in
/-- **Uniqueness and existence.** In a T1 group whose open subgroups form a basis of
neighbourhoods of `1` and which has a compact open subgroup, a compatible family of cosets of
the open subgroups is realized by exactly one element of `G`. -/
theorem existsUnique_forall_mk_eq_openSubgroup [NonarchimedeanGroup G] [T1Space G]
    {K₀ : OpenSubgroup G} (hK₀ : IsCompact (K₀ : Set G))
    (x : ∀ K : OpenSubgroup G, G ⧸ K.toSubgroup)
    (hx : ∀ K K' : OpenSubgroup G, K ≤ K' → ∀ g : G,
      (g : G ⧸ K.toSubgroup) = x K → (g : G ⧸ K'.toSubgroup) = x K') :
    ∃! g : G, ∀ K : OpenSubgroup G, (g : G ⧸ K.toSubgroup) = x K := by
  obtain ⟨g, hg⟩ := exists_forall_mk_eq_openSubgroup hK₀ x hx
  exact ⟨g, hg, fun h hh ↦ isEmbedding_pi_mk_openSubgroup.injective
    (funext fun K ↦ (hh K).trans (hg K).symm)⟩

/-- The range of the map `G → ∀ K, G ⧸ K` over the open subgroups `K` is the set of compatible
families, if some open subgroup is compact. With `isEmbedding_pi_mk_openSubgroup`, `G` is
homeomorphic to this subspace. -/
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
