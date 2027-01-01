/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.UrysohnsLemma
import TauCeti.GroupTheory.Commensurable
import TauCeti.GroupTheory.Subgroup.Centralizer
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Algebra.Group.Quotient.SubgroupOf
import TauCeti.Topology.Algebra.GroupAction.FiniteGeneration
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Discrete subgroups with compact coset space

Let `Γ` be a discrete subgroup of a locally compact topological group `G` whose coset space
`G ⧸ Γ` is compact. This file proves four facts about such a pair.

* **Finite generation.** If `G` is connected, then `Γ` is finitely generated
  (`Subgroup.fg_of_compactSpace_quotient`). The action of `Γ` on `G` by right translation is
  properly discontinuous, with compact orbit space `G ⧸ Γ`, so this is a case of
  `ProperlyDiscontinuousSMul.fg_of_compactSpace`.
* **Real cocycles.** Every homomorphism `χ : Γ → ℝ` is the coboundary of a continuous function:
  there is a continuous `f : G → ℝ` with `f (g γ) = f g + χ γ` for all `g ∈ G` and `γ ∈ Γ`
  (`Subgroup.exists_continuousMap_mul_eq_add`). It is `f = -(∑ᶠ γ, ψ(g γ) χ γ) / ∑ᶠ γ, ψ(g γ)`,
  for a compactly supported bump function `ψ` equal to `1` on a compact set meeting every coset
  `g Γ`; both sums are locally finite because `Γ` meets every compact set in a finite set
  (`Subgroup.finite_preimage_coe_of_isCompact`).
* **Centralizers.** For `γ ∈ Γ` with centralizer `G_γ` in `G`, the coset space `G_γ ⧸ (Γ ∩ G_γ)` is
  compact, and so is `H ⧸ (Γ ∩ H)` for a closed subgroup `H ⊂ G_γ` if `Γ ∩ H` has finite index in
  `Γ ∩ G_γ` (`Subgroup.compactSpace_quotient_subgroupOf_of_le_centralizer`): only finitely many
  conjugates of `γ` in `Γ` lie in a given compact set.
* **Compactness.** If `Γ` is compact, in particular finite, then `G` is compact
  (`Subgroup.compactSpace_of_compactSpace_subgroup`), as the projection `G → G ⧸ Γ` is proper.
  This uses neither discreteness nor local compactness.
* **Conjugates near `1`.** An element `γ ≠ 1` of `Γ` does not have conjugates in `G` arbitrarily
  close to `1` (`TauCeti.eq_one_of_mem_of_one_mem_closure_conjugatesOf`). For any subgroup `Γ` with
  `G ⧸ Γ` compact, discrete or not, an element of `Γ` with conjugates in `G` arbitrarily close to
  `1` has conjugates in `Γ` arbitrarily close to `1`
  (`TauCeti.one_mem_closure_conjugatesOf_of_compactSpace_quotient`). This does not use local
  compactness of `G`.

For an arbitrary subgroup `Γ`, compactness of `G ⧸ Γ` does not change when `Γ` is replaced by a
subgroup of finite index in it, or more generally by a commensurable subgroup
(`Subgroup.Commensurable.compactSpace_quotient_iff`).

The compact-set lifting lemma `QuotientGroup.exists_isCompact_subset_image_mk` gives a compact set
meeting every coset, used in `Subgroup.exists_isOpen_isCompact_forall_exists_mul_mem`.

Real homomorphisms are written multiplicatively, as `χ : Γ →* Multiplicative ℝ`, so that they
apply to groups written multiplicatively.

The first three facts are the topological inputs of the averaging argument that extends real
characters from a discrete central subgroup with compact quotient, and so of Weyl's theorem that a
compact connected Lie group with semisimple Lie algebra has finite fundamental group. The fourth is
the criterion of Selberg and Godement: a quotient `G ⧸ Γ` by a discrete subgroup is not compact if
some `γ ≠ 1` in `Γ` has conjugates in `G` arbitrarily close to `1`, such as a nontrivial unipotent
element of an arithmetic subgroup of a reductive group.

## Main results

* `QuotientGroup.isProperMap_mk_of_isCompact`: the projection `G → G ⧸ N` is proper when `N` is
  compact.
* `QuotientGroup.isProperMap_mk_comp_subtypeVal`: the map `H → G ⧸ N` is proper when `H` is an open
  subgroup and `H ⊓ N` is compact.
* `Subgroup.compactSpace_of_compactSpace_subgroup`: if `Γ` and `G ⧸ Γ` are compact, `G` is
  compact.
* `Subgroup.compactSpace_map_quotient_subgroupOf`: if `N ⧸ (Γ ∩ N)` is compact, so is
  `f(N) ⧸ (f(Γ) ∩ f(N))`, for a continuous homomorphism `f`.
* `Subgroup.compactSpace_quotient_iff_of_isFiniteRelIndex`,
  `Subgroup.Commensurable.compactSpace_quotient_iff`: commensurable subgroups are cocompact
  together.
* `Subgroup.isClosed_setOf_exists_conj_mem`: if `Γ \ G` is compact and `Γ` normalizes the closed
  set `S`, the union of the conjugates of `S` is closed.
* `Subgroup.exists_isOpen_isCompact_forall_exists_mul_mem`: an open neighbourhood of `1` inside a
  compact set, meeting every coset `g Γ`.
* `Subgroup.compactSpace_quotient_subgroupOf_of_le_centralizer`: centralizers of elements of a
  discrete cocompact subgroup are cocompact.
* `Subgroup.fg_of_compactSpace_quotient`: a discrete subgroup with compact coset space of a
  connected locally compact group is finitely generated.
* `Subgroup.exists_continuousMap_mul_eq_add`: every real homomorphism on `Γ` is
  `γ ↦ f (g γ) - f g` for a continuous `f : G → ℝ`.
* `TauCeti.one_mem_closure_conjugatesOf_of_compactSpace_quotient`: an element of a subgroup `Γ`
  with `G ⧸ Γ` compact which has conjugates in `G` arbitrarily close to `1` has such conjugates
  in `Γ`.
* `TauCeti.eq_one_of_mem_of_one_mem_closure_conjugatesOf`: if `Γ` is also discrete, such an
  element is `1`.

## References

* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Springer (1972), for the finite
  generation of discrete subgroups with compact quotient, and Chapter I for the
  conjugates of their elements near `1`.
* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer (2012), Chapter 12,
  for Weyl's theorem on compact semisimple Lie groups.
-/

public section

open Filter Function Set Topology

open scoped Pointwise

namespace QuotientGroup

/-- **The projection onto the quotient by a compact subgroup is proper.** It is closed, and its
fibres are the cosets `g N`, which are compact. -/
@[to_additive /-- The projection onto the quotient by a compact additive subgroup is proper. -/]
theorem isProperMap_mk_of_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} (hN : IsCompact (N : Set G)) :
    IsProperMap ((↑) : G → G ⧸ N) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨continuous_mk, isClosedMap_coe hN,
    mk_surjective.forall.mpr fun g ↦ by
      simpa [← image_singleton, preimage_image_mk_eq_mul] using isCompact_singleton.mul hN⟩

/-- **An open subgroup is proper over a coset space whose stabilizer it meets in a compact
subgroup.** If `H` is an open subgroup of `G` and `H ⊓ N` is compact, then the map `H → G ⧸ N` is
proper: it is the composite of the projection `H → H ⧸ (H ⊓ N)` and a closed embedding. -/
theorem isProperMap_mk_comp_subtypeVal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H N : Subgroup G} (hH : IsOpen (H : Set G))
    (hHN : IsCompact ((H ⊓ N : Subgroup G) : Set G)) :
    IsProperMap ((mk : G → G ⧸ N) ∘ ((↑) : H → G)) := by
  let ι := Subgroup.quotientSubgroupOfToQuotient N H
  have hι : Continuous ι := Subgroup.continuous_quotientSubgroupOfToQuotient N H
  have hcomp : (mk : G → G ⧸ N) ∘ ((↑) : H → G) = ι ∘ mk :=
    (Subgroup.quotientSubgroupOfToQuotient_comp_mk N H).symm
  have hopen : IsOpenMap ι := .of_comp continuous_mk mk_surjective
    (hcomp ▸ isOpenMap_coe.comp hH.isOpenMap_subtypeVal)
  have hclosed : IsClosed (range ι) := by
    rw [← mk_surjective.range_comp, ← hcomp, range_comp, Subtype.range_coe]
    exact (OpenSubgroup.isClopen_image_mk (N := N) ⟨H, hH⟩).isClosed
  have hc : IsCompact ((N.subgroupOf H : Subgroup H) : Set H) := by
    convert (H.isClosed_of_isOpen hH).isClosedEmbedding_subtypeVal.isCompact_preimage hHN using 1
    ext h
    simp [Subgroup.mem_subgroupOf]
  have hemb : IsClosedEmbedding ι := ⟨(IsOpenEmbedding.of_continuous_injective_isOpenMap hι
    (Subgroup.quotientSubgroupOfToQuotient_injective N H) hopen).isEmbedding, hclosed⟩
  exact hcomp ▸ hemb.isProperMap.comp (isProperMap_mk_of_isCompact hc)

end QuotientGroup

namespace Subgroup

/-- **A compact subgroup with compact coset space has compact ambient group.** If `Γ` and
`G ⧸ Γ` are compact, then `G` is compact: the projection `G → G ⧸ Γ` is closed with compact
fibres `g Γ`, hence proper. Neither local compactness nor discreteness is needed. A finite `Γ`
is compact by `Finite.compactSpace`. -/
theorem compactSpace_of_compactSpace_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ : Subgroup G) [CompactSpace Γ] [CompactSpace (G ⧸ Γ)] :
    CompactSpace G := by
  have hΓ : IsCompact (Γ : Set G) := isCompact_iff_compactSpace.mpr ‹_›
  have hp := QuotientGroup.isProperMap_mk_of_isCompact hΓ
  exact ⟨by simpa using hp.isCompact_preimage isCompact_univ⟩

/-- A continuous homomorphism `f` preserves relative cocompactness: if `N ⧸ (Γ ∩ N)` is compact,
then so is `f(N) ⧸ (f(Γ) ∩ f(N))`. -/
theorem compactSpace_map_quotient_subgroupOf {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] {f : G →* H} (hf : Continuous f) (Γ N : Subgroup G)
    [CompactSpace (N ⧸ Γ.subgroupOf N)] :
    CompactSpace (N.map f ⧸ (Γ.map f).subgroupOf (N.map f)) := by
  have := compactSpace_quotient_map (Γ.subgroupOf N) (f := f.subgroupMap N)
    ((hf.comp continuous_subtypeVal).subtype_mk _) (f.subgroupMap_surjective N)
  refine compactSpace_quotient_of_le (H := (Γ.subgroupOf N).map (f.subgroupMap N)) ?_
  rintro _ ⟨n, hn, rfl⟩
  exact mem_subgroupOf.mpr (mem_map_of_mem f (mem_subgroupOf.mp hn))

/-- **Cocompactness and finite index**: if `Γ` has finite index in `Λ`, then `G ⧸ Γ` is compact
exactly when `G ⧸ Λ` is. -/
theorem compactSpace_quotient_iff_of_isFiniteRelIndex {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {Γ Λ : Subgroup G} (h : Γ ≤ Λ) [Γ.IsFiniteRelIndex Λ] :
    CompactSpace (G ⧸ Γ) ↔ CompactSpace (G ⧸ Λ) := by
  have : (Γ.subgroupOf Λ).FiniteIndex := IsFiniteRelIndex.to_finiteIndex_subgroupOf
  refine ⟨fun _ ↦ compactSpace_quotient_of_le h, fun _ ↦ ?_⟩
  -- The projection `G ⧸ Γ → G ⧸ Λ` is closed, with finite fibres.
  suffices H : IsProperMap (quotientMapOfLE h) from H.compactSpace
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_quotientMapOfLE h,
    fun C hC ↦ ?_, QuotientGroup.mk_surjective.forall.2 fun k ↦ Set.Finite.isCompact ?_⟩
  · rw [← QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isClosed_preimage,
      preimage_mk_image_quotientMapOfLE]
    exact isClosed_iUnion_of_finite fun q ↦ hC.preimage (continuous_smul_const Γ _)
  · exact (finite_range fun q ↦ k • quotientSubgroupOfToQuotient Γ Λ q).subset fun _ hc ↦
      (quotientMapOfLE_eq_mk_iff h).1 hc

/-- **Commensurable subgroups are cocompact together.** -/
theorem Commensurable.compactSpace_quotient_iff {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {Γ Λ : Subgroup G} (h : Commensurable Γ Λ) :
    CompactSpace (G ⧸ Γ) ↔ CompactSpace (G ⧸ Λ) := by
  have := h.isFiniteRelIndex_inf_left
  have := h.isFiniteRelIndex_inf_right
  exact (compactSpace_quotient_iff_of_isFiniteRelIndex inf_le_left).symm.trans
    (compactSpace_quotient_iff_of_isFiniteRelIndex inf_le_right)

open MulAction in
/-- **The conjugates of a closed set normalized by a cocompact subgroup form a closed set.** Let `S`
be a closed subset of `G`, for instance a closed subgroup, and let `Γ` be a subgroup of the
normalizer of `S` such that `Γ \ G` is compact. Then the union of the conjugates of `S` is closed in
`G`. -/
theorem isClosed_setOf_exists_conj_mem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ : Subgroup G) [CompactSpace (orbitRel.Quotient Γ G)] {S : Set G}
    (hΓ : Γ ≤ normalizer S) (hS : IsClosed S) : IsClosed {x : G | ∃ g : G, g * x * g⁻¹ ∈ S} := by
  -- As `Γ` normalizes `S`, the condition `g x g⁻¹ ∈ S` on `g` descends to the compact space
  -- `Γ \ G`. So the set is the projection of a closed subset of `(Γ \ G) × G`.
  let C : Set (G × G) := {p | p.1 * p.2 * p.1⁻¹ ∈ S}
  let π : G × G → orbitRel.Quotient Γ G × G := Prod.map (Quotient.mk _) id
  have hπ : IsOpenQuotientMap π :=
    (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := G)).prodMap .id
  have hpre : π ⁻¹' (π '' C) = C := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro ⟨g, x⟩ ⟨⟨g', x'⟩, hg', h⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : x' = x := h2
    obtain ⟨γ, rfl⟩ := orbitRel_apply.1 (Quotient.exact h1)
    exact (mem_set_normalizer_iff.1 (hΓ γ.property) (g * x' * g⁻¹)).2
      (by simpa [C, Subgroup.smul_def, mul_assoc] using hg')
  have hcl : IsClosed (π '' C) := by
    rw [← hπ.isQuotientMap.isClosed_preimage, hpre]
    exact hS.preimage (by fun_prop)
  convert isClosedMap_snd_of_compactSpace _ hcl using 1
  ext x
  simp [π, C]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] (Γ : Subgroup G) [CompactSpace (G ⧸ Γ)]

/-- **A compact set meeting every coset.** If the coset space `G ⧸ Γ` is compact and `G` is locally
compact, some open neighbourhood `U` of `1`, contained in a compact set `K`, meets every coset
`g Γ`. -/
theorem exists_isOpen_isCompact_forall_exists_mul_mem :
    ∃ U K : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ IsCompact K ∧ U ⊆ K ∧
      ∀ g : G, ∃ γ ∈ Γ, g * γ ∈ U := by
  -- Some compact `L` meets every coset; thicken it by a compact neighbourhood `K₀` of `1`.
  obtain ⟨L, hL, hLcov⟩ := QuotientGroup.exists_isCompact_subset_image_mk (H := Γ) isCompact_univ
  obtain ⟨K₀, hK₀, hK₀1⟩ := exists_compact_mem_nhds (1 : G)
  have hV1 : (1 : G) ∈ interior K₀ := mem_interior_iff_mem_nhds.mpr hK₀1
  refine ⟨L * interior K₀ ∪ interior K₀, L * K₀ ∪ K₀,
    isOpen_interior.mul_left.union isOpen_interior, Or.inr hV1, (hL.mul hK₀).union hK₀,
    union_subset_union (mul_subset_mul_left interior_subset) interior_subset, fun g ↦ ?_⟩
  obtain ⟨l, hl, hlg⟩ := hLcov (mem_univ (g : G ⧸ Γ))
  refine ⟨g⁻¹ * l, QuotientGroup.eq.mp hlg.symm, Or.inl ?_⟩
  rw [mul_inv_cancel_left]
  exact ⟨l, hl, 1, hV1, mul_one l⟩

/-- **Centralizers in a discrete cocompact subgroup are cocompact.** Let `Γ` be a discrete subgroup
of `G` with `G ⧸ Γ` compact and let `γ ∈ Γ`. For every closed subgroup `H` of the centralizer of `γ`
in `G` whose trace on `Γ` has finite index in the centralizer of `γ` in `Γ`, the quotient of `H` by
`Γ ∩ H` is compact. This applies to the centralizer itself, with index one. -/
theorem compactSpace_quotient_subgroupOf_of_le_centralizer [DiscreteTopology Γ] {γ : G}
    (hγ : γ ∈ Γ) {H : Subgroup G} (hH : IsClosed (H : Set G)) (hHγ : H ≤ centralizer {γ})
    [H.IsFiniteRelIndex (Γ ⊓ centralizer {γ})] : CompactSpace (H ⧸ Γ.subgroupOf H) := by
  obtain ⟨C, hC, hΓC⟩ :=
    QuotientGroup.compactSpace_iff_exists_isCompact_coe_mul_eq_univ.1 ‹CompactSpace (G ⧸ Γ)›
  let S := Γ ⊓ centralizer {γ}
  have : (H.subgroupOf S).FiniteIndex := IsFiniteRelIndex.to_finiteIndex_subgroupOf
  -- only finitely many conjugates of `γ` by elements of `Γ` lie in the compact set `C γ C⁻¹`
  let Z : Set G := range (fun δ : Γ ↦ (δ : G)⁻¹ * γ * δ) ∩ (C * {γ} * C⁻¹)
  have hZ : Z.Finite := by
    refine ((Γ.finite_preimage_coe_of_isCompact
      ((hC.mul (isCompact_singleton (x := γ))).mul hC.inv)).image Subtype.val).subset ?_
    rintro _ ⟨⟨δ, rfl⟩, hδ⟩
    exact ⟨⟨_, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem δ.property) hγ) δ.property⟩, hδ, rfl⟩
  have : Finite Z := hZ
  choose r hr using fun z : Z ↦ z.property.1
  -- so `H` lies in `(Γ ∩ H) T C` for the finite set `T` of the values of `t`
  let t (p : (S ⧸ H.subgroupOf S) × Z) : G := (p.1.out : G)⁻¹ * r p.2
  have hD : IsCompact (((↑) : H → G) ⁻¹' (range t * C)) :=
    hH.isClosedEmbedding_subtypeVal.isCompact_preimage ((finite_range t).isCompact.mul hC)
  refine QuotientGroup.compactSpace_of_isCompact_subgroup_mul_eq_univ hD
    (eq_univ_of_forall fun h ↦ ?_)
  obtain ⟨δ, hδ, c, hc, hh : δ * c = h⟩ := hΓC.ge (mem_univ (h : G))
  have hconj : δ⁻¹ * γ * δ = c * γ * c⁻¹ :=
    mul_mem_centralizer_singleton_iff.1 (hh ▸ hHγ h.property)
  let z : Z := ⟨δ⁻¹ * γ * δ, ⟨⟨δ, hδ⟩, rfl⟩,
    hconj ▸ mul_mem_mul (mul_mem_mul hc rfl) (inv_mem_inv.2 hc)⟩
  have hs : r z * δ⁻¹ ∈ S :=
    ⟨Γ.mul_mem (r z).property (Γ.inv_mem hδ),
      mul_mem_centralizer_singleton_iff.2 (by rw [inv_inv]; exact hr z)⟩
  obtain ⟨η, hη⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf S) ⟨_, hs⟩
  refine ⟨⟨(η : S), η.property⟩, (η : S).property.1, ⟨(η : S), η.property⟩⁻¹ * h, ?_,
    mul_inv_cancel_left _ _⟩
  refine ⟨t (_, z), mem_range_self (QuotientGroup.mk ⟨_, hs⟩, z), c, hc, ?_⟩
  simp [t, hη, ← hh, mul_assoc]

/-- **A discrete subgroup with compact coset space of a connected group is finitely generated.**
Let `G` be a connected locally compact group and `Γ` a discrete subgroup with `G ⧸ Γ` compact.
Then `Γ` is finitely generated. -/
theorem fg_of_compactSpace_quotient [ConnectedSpace G] [DiscreteTopology Γ] : Group.FG Γ := by
  have : ProperlyDiscontinuousSMul Γ.op G :=
    Γ.properlyDiscontinuousSMul_opposite_of_tendsto_cofinite
      (Γ.tendsto_coe_cofinite_of_isDiscrete (isDiscrete_iff_discreteTopology.mpr ‹_›))
  -- `G ⧸ Γ` is by definition the orbit space of the right action of `Γ` on `G`.
  have : CompactSpace (MulAction.orbitRel.Quotient Γ.op G) := ‹CompactSpace (G ⧸ Γ)›
  have := ProperlyDiscontinuousSMul.fg_of_compactSpace Γ.op G
  exact (isMulFG_congr ((MulEquiv.inv' Γ).trans Γ.mopMulEquivOp)).2 this

/-- **Real homomorphisms on a discrete cocompact subgroup are coboundaries.** Let `Γ` be a
discrete subgroup with compact coset space of a locally compact group `G`. For every
homomorphism `χ : Γ → ℝ` there is a continuous `f : G → ℝ` with `f (g γ) = f g + χ γ`. -/
theorem exists_continuousMap_mul_eq_add [DiscreteTopology Γ]
    (χ : Γ →* Multiplicative ℝ) :
    ∃ f : C(G, ℝ), ∀ (g : G) (γ : Γ), f (g * γ) = f g + (χ γ).toAdd := by
  obtain ⟨U, K, -, -, hK, hUK, hcov⟩ := Γ.exists_isOpen_isCompact_forall_exists_mul_mem
  obtain ⟨ψ, hψK, -, hψc, hψ01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  set w : Γ → G → ℝ := fun γ g ↦ ψ (g * γ)
  have hwc : ∀ γ, Continuous (w γ) := fun γ ↦ ψ.continuous.comp (continuous_mul_const _)
  -- The translates of `ψ` along `Γ` form a locally finite family.
  have hlf : LocallyFinite fun γ ↦ support (w γ) := by
    intro g
    obtain ⟨N, hN, hgN⟩ := exists_compact_mem_nhds g
    refine ⟨N, hgN, (Γ.finite_preimage_coe_of_isCompact (hN.inv.mul hψc)).subset ?_⟩
    rintro γ ⟨x, hxγ, hxN⟩
    exact ⟨x⁻¹, inv_mem_inv.mpr hxN, x * γ, subset_tsupport _ hxγ, by group⟩
  have hfin : ∀ g, (support fun γ ↦ w γ g).Finite := hlf.point_finite
  set S : G → ℝ := fun g ↦ ∑ᶠ γ, w γ g
  set T : G → ℝ := fun g ↦ ∑ᶠ γ, w γ g * (χ γ).toAdd
  have hS : Continuous S := continuous_finsum hwc hlf
  have hT : Continuous T := continuous_finsum (fun γ ↦ (hwc γ).mul continuous_const)
    (hlf.subset fun γ ↦ support_mul_subset_left _ _)
  have hS1 : ∀ g, 1 ≤ S g := fun g ↦ by
    obtain ⟨γ, hγΓ, hgγ⟩ := hcov g
    have h1 : w ⟨γ, hγΓ⟩ g = 1 := hψK (hUK hgγ)
    exact h1 ▸ single_le_finsum _ (hfin g) fun δ ↦ (hψ01 _).1
  have hS0 : ∀ g, S g ≠ 0 := fun g ↦ (zero_lt_one.trans_le (hS1 g)).ne'
  -- Translating by `γ` permutes the terms of `S` and shifts those of `T` by `χ γ`.
  have hSγ : ∀ g (γ : Γ), S (g * γ) = S g := fun g γ ↦ by
    simp only [S, w, mul_assoc, ← coe_mul]
    exact finsum_comp_equiv (Equiv.mulLeft γ) (f := fun δ ↦ ψ (g * δ))
  have hTγ : ∀ g (γ : Γ), T (g * γ) = T g - (χ γ).toAdd * S g := fun g γ ↦ by
    calc T (g * γ) = ∑ᶠ δ, w δ g * (χ (γ⁻¹ * δ)).toAdd := by
          simp only [T, w, mul_assoc, ← coe_mul]
          refine Eq.trans ?_ (finsum_comp_equiv (Equiv.mulLeft γ)
            (f := fun δ ↦ ψ (g * δ) * (χ (γ⁻¹ * δ)).toAdd))
          simp
      _ = ∑ᶠ δ, (w δ g * (χ δ).toAdd - w δ g * (χ γ).toAdd) :=
          finsum_congr fun δ ↦ by simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]; ring
      _ = T g - (χ γ).toAdd * S g := by
          rw [finsum_sub_distrib ((hfin g).subset (support_mul_subset_left _ _))
            ((hfin g).subset (support_mul_subset_left _ _)), ← finsum_mul, mul_comm]
  refine ⟨⟨fun g ↦ -T g / S g, hT.neg.div hS hS0⟩, fun g γ ↦ ?_⟩
  have hSg := hS0 g
  simp only [ContinuousMap.coe_mk, hSγ, hTγ]
  field_simp
  ring

end Subgroup

namespace TauCeti

/-- **Conjugates near `1` in a cocompact subgroup.** Let `Γ` be a subgroup of a topological group
`G` with `G ⧸ Γ` compact. If an element `γ` of `Γ` has conjugates in `G` arbitrarily close to `1`,
then it has conjugates in `Γ` arbitrarily close to `1`. -/
theorem one_mem_closure_conjugatesOf_of_compactSpace_quotient {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {Γ : Subgroup G} [CompactSpace (G ⧸ Γ)] {γ : Γ}
    (h : 1 ∈ closure (conjugatesOf (γ : G))) : 1 ∈ closure (conjugatesOf γ) := by
  rw [mem_closure_iff_frequently] at h ⊢
  rw [nhds_subtype, frequently_comap, Subgroup.coe_one]
  contrapose! h
  -- By compactness of `G ⧸ Γ` it suffices to exclude `g γ g⁻¹ = y` for `(y, g Γ)` near `(1, g₀ Γ)`.
  have key : ∀ᶠ y in 𝓝 (1 : G), ∀ q ∈ (univ : Set (G ⧸ Γ)), ∀ g : G, (g : G ⧸ Γ) = q →
      g * γ * g⁻¹ ≠ y := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ ↦ ?_
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
    have hc : Tendsto (fun p : G × G ↦ p.2⁻¹ * p.1 * p.2) (𝓝 (1, g₀)) (𝓝 1) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have hq : Filter.map (Prod.map id ((↑) : G → G ⧸ Γ)) (𝓝 (1, g₀)) =
        𝓝 ((1 : G), (g₀ : G ⧸ Γ)) :=
      (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).map_nhds_eq _
    rw [← hq, eventually_map]
    filter_upwards [hc.eventually h] with ⟨y, c⟩ hy g hg hgy
    subst hgy
    -- Here `c⁻¹ (g γ g⁻¹) c` is the conjugate of `γ` by the element `c⁻¹ g` of `Γ`.
    let δ : Γ := ⟨c⁻¹ * g, QuotientGroup.eq.1 hg.symm⟩
    exact hy (δ * γ * δ⁻¹) (by simp [δ, mul_assoc]) (isConj_iff.2 ⟨δ, rfl⟩)
  filter_upwards [key] with y hy hyγ
  obtain ⟨g, hg⟩ := isConj_iff.1 hyγ
  exact hy g trivial g rfl hg

/-- **No element `γ ≠ 1` of a cocompact discrete subgroup has conjugates arbitrarily close to
`1`.** -/
theorem eq_one_of_mem_of_one_mem_closure_conjugatesOf {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Γ : Subgroup G} [CompactSpace (G ⧸ Γ)] [DiscreteTopology Γ] {γ : G}
    (hγ : γ ∈ Γ) (h : 1 ∈ closure (conjugatesOf γ)) : γ = 1 := by
  have h1 := one_mem_closure_conjugatesOf_of_compactSpace_quotient (γ := ⟨γ, hγ⟩) h
  rw [closure_discrete] at h1
  exact congrArg Subtype.val (isConj_one_left.1 h1)

end TauCeti
