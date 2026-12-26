/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Nonarchimedean.OpenSubgroupBasis
import TauCeti.Topology.Algebra.GroupAction.Orbit.Limit

/-!
# A group as the limit of its coset spaces by open subgroups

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

The second statement holds for any family `H i` of open subgroups indexed by a codirected order, one
of them compact. If the family is moreover monotone and a neighbourhood basis of `1`, and `G` is T₀,
then compatible continuous maps `S → G ⧸ H i` are the same as a continuous map `S → G`.

The coset space `G ⧸ K` is the orbit space of the right translation action of `K` on `G`, so the
topology of `G` and the existence of an element above a compatible family are the case `X = G` of
`TauCeti.MulAction.isInducing_pi_mk` and `TauCeti.MulAction.exists_forall_mk_eq`, for a group acting
on a space `X`. The statement on continuous maps follows from these two.

## Main results

* `TauCeti.isInducing_pi_quotientGroupMk`: the topology of `G` is induced from the coset spaces by
  a family of subgroups, if every neighbourhood of `1` contains one of them.
* `TauCeti.isEmbedding_pi_mk_openSubgroup`: the map `G → ∀ K, G ⧸ K` is a topological
  embedding.
* `TauCeti.exists_forall_quotientGroupMk_eq`: a compatible family of cosets of open subgroups, for
  a codirected index set, comes from an element of `G`, if one of the subgroups is compact.
* `TauCeti.existsUnique_continuousMap_forall_quotientGroupMk_eq`: a compatible family of continuous
  maps to the coset spaces comes from a unique continuous map to `G`.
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

/-- **The topology of a group is induced from its coset spaces by small subgroups.** If the
multiplication of `G` is continuous and every neighbourhood of `1` contains one of the subgroups
`H i`, then the map from `G` to the product of the coset spaces `G ⧸ H i` is inducing. -/
theorem isInducing_pi_quotientGroupMk [ContinuousMul G] {ι : Type*} {H : ι → Subgroup G}
    (hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ s) :
    IsInducing fun (g : G) i ↦ (g : G ⧸ H i) := by
  -- `G ⧸ H i` is by definition the orbit space of the right translation action of `H i` on `G`.
  refine MulAction.isInducing_pi_mk (G := Gᵐᵒᵖ) (H := fun i ↦ (H i).op) fun s hs ↦ ?_
  obtain ⟨i, hi⟩ := hbasis _ (MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hs)
  exact ⟨i, fun g hg ↦ hi hg⟩

/-- In a T₀ group whose open subgroups form a basis of neighbourhoods of `1`, the map to the
product of the coset spaces `G ⧸ K` over all open subgroups `K` is a topological embedding. All open
subgroups are used, not only the normal ones: without compactness, the normal open subgroups need
not form a basis of neighbourhoods of `1`. -/
theorem isEmbedding_pi_mk_openSubgroup [NonarchimedeanGroup G] [T0Space G] :
    IsEmbedding fun (g : G) (K : OpenSubgroup G) ↦ (g : G ⧸ K.toSubgroup) :=
  (isInducing_pi_quotientGroupMk fun _ hs ↦
    let ⟨K, _, hK⟩ := (NonarchimedeanGroup.nhds_one_hasBasis_openSubgroup G).mem_iff.1 hs
    ⟨K, hK⟩).isEmbedding

section Family

variable {ι : Type*} [Preorder ι] [IsCodirectedOrder ι] {H : ι → Subgroup G}

/-- **Compatible cosets come from a group element.** Let the multiplication of `G` be
separately continuous, and let `H` be a family of open subgroups of `G` indexed by a codirected
order, at least one of them compact. Then a family of cosets `x i ∈ G ⧸ H i`, such that a
representative of `x i` represents `x j` whenever `i ≤ j`, is realized by an element of `G`. Such a
family of cosets exists only if `H` is monotone. Neither compactness of `G` nor normality of the
subgroups is assumed. -/
theorem exists_forall_quotientGroupMk_eq [SeparatelyContinuousMul G]
    (hopen : ∀ i, IsOpen (H i : Set G)) {i₀ : ι} (hcomp : IsCompact (H i₀ : Set G))
    (x : ∀ i, G ⧸ H i)
    (hx : ∀ ⦃i j⦄, i ≤ j → ∀ g : G, (g : G ⧸ H i) = x i → (g : G ⧸ H j) = x j) :
    ∃ g : G, ∀ i, (g : G ⧸ H i) = x i := by
  -- For a representative `g` of `x i` and `h ∈ H i`, both `g` and `g * h` represent `x j`.
  have hmono : Monotone H := fun i j hij h hh ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (x i)
    have hgh : ((g * h : G) : G ⧸ H i) = x i := (QuotientGroup.mk_mul_of_mem g hh).trans hg
    simpa using QuotientGroup.eq.1 ((hx hij g hg).trans (hx hij _ hgh).symm)
  -- `G ⧸ H i` is by definition the orbit space of the right translation action of `H i` on `G`.
  refine MulAction.exists_forall_mk_eq (G := Gᵐᵒᵖ) (H := fun i ↦ (H i).op)
    (fun i j hij ↦ Subgroup.op_le_op_iff.2 (hmono hij))
    (fun i ↦ (hopen i).preimage MulOpposite.continuous_unop)
    (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 hcomp) x fun i j hij ↦ ?_
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (x i)
  -- The projection of orbit spaces sends the class of `g` to the class of `g`.
  rw [← hg]
  exact (Setoid.map_of_le_mk _ g).trans (hx hij g hg)

/-- **The universal property of the tower of coset spaces.** Let `H` be a monotone codirected
family of open subgroups of a T0 group `G` with separately continuous multiplication, at least one
of them compact, such that every neighbourhood of `1` contains one. Then every compatible family of
continuous maps `φ i : S → G ⧸ H i` comes from a unique continuous map `S → G`. -/
theorem existsUnique_continuousMap_forall_quotientGroupMk_eq [SeparatelyContinuousMul G] [T0Space G]
    (hmono : Monotone H) (hopen : ∀ i, IsOpen (H i : Set G)) {i₀ : ι}
    (hcomp : IsCompact (H i₀ : Set G)) (hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ s)
    {S : Type*} [TopologicalSpace S] (φ : ∀ i, C(S, G ⧸ H i))
    (hφ : ∀ ⦃i j⦄ (hij : i ≤ j) (s : S), Subgroup.quotientMapOfLE (hmono hij) (φ i s) = φ j s) :
    ∃! f : C(S, G), ∀ i s, (f s : G ⧸ H i) = φ i s := by
  -- As open subgroups form a neighbourhood basis of `1`, the multiplication is jointly continuous.
  have : ContinuousMul G := by
    refine .of_nhds_one (fun s hs ↦ ?_)
      (fun g ↦ by simpa using ((Homeomorph.mulLeft g).map_nhds_eq 1).symm)
      (fun g ↦ by simpa using ((Homeomorph.mulRight g).map_nhds_eq 1).symm)
    obtain ⟨i, hi⟩ := hbasis s hs
    have hHi := (hopen i).mem_nhds (H i).one_mem
    exact mem_map.2 <| mem_of_superset (prod_mem_prod hHi hHi) fun _ hp ↦
      hi ((H i).mul_mem hp.1 hp.2)
  have hemb := (isInducing_pi_quotientGroupMk hbasis).isEmbedding
  choose f hf using fun s ↦ exists_forall_quotientGroupMk_eq hopen hcomp (φ · s)
    fun i j hij g hg ↦ by rw [← hφ hij, ← hg, Subgroup.quotientMapOfLE_apply_mk]
  refine ⟨⟨f, hemb.continuous_iff.2 (continuous_pi fun i ↦ ?_)⟩, fun i s ↦ hf s i, fun f' hf' ↦
    ContinuousMap.ext fun s ↦ hemb.injective (funext fun i ↦ (hf' i s).trans (hf s i).symm)⟩
  simpa only [Function.comp_def, hf] using (φ i).continuous

end Family

variable [SeparatelyContinuousMul G]

/-- **Compatible cosets of the open subgroups come from a group element.** If some open
subgroup `K₀` is compact, then a family of cosets `x K` of the open subgroups `K`, such that a
representative of `x K` represents `x K'` whenever `K ≤ K'`, is realized by an element of `G`.
Neither compactness of `G` nor normality of the subgroups is assumed. -/
theorem exists_forall_mk_eq_openSubgroup {K₀ : OpenSubgroup G} (hK₀ : IsCompact (K₀ : Set G))
    (x : ∀ K : OpenSubgroup G, G ⧸ K.toSubgroup)
    (hx : ∀ K K' : OpenSubgroup G, K ≤ K' → ∀ g : G,
      (g : G ⧸ K.toSubgroup) = x K → (g : G ⧸ K'.toSubgroup) = x K') :
    ∃ g : G, ∀ K : OpenSubgroup G, (g : G ⧸ K.toSubgroup) = x K :=
  exists_forall_quotientGroupMk_eq (H := OpenSubgroup.toSubgroup) (fun K ↦ K.isOpen) hK₀ x hx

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
