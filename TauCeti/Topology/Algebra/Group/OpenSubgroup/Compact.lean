/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
public import Mathlib.Topology.Separation.Regular
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
public import TauCeti.Topology.Algebra.MulAction.Discrete
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Nonarchimedean.OpenSubgroupBasis

/-!
# Compact open subgroups and van Dantzig's theorem

A Hausdorff topological group is *locally profinite* (an *l-group*) when its compact open
subgroups form a basis of neighbourhoods of the identity. Van Dantzig's theorem says that this
happens exactly when the group is locally compact and totally disconnected, and also exactly when
it is locally compact and nonarchimedean. Locally profinite groups are the groups whose smooth
representations are studied in the representation theory of `p`-adic groups: there a vector is
smooth when it is fixed by a compact open subgroup, so the basis of compact open subgroups is what
makes smoothness and invariants under compact open subgroups interchangeable.

The argument is the translation stabilizer `{g | g • C = C}` of a compact open set `C`, which is an
open subgroup (`IsCompact.isOpen_stabilizer`). When `1 ∈ C` the stabilizer lies inside `C`, hence
is compact, being closed. In a zero-dimensional, weakly locally compact group, such as a
Hausdorff, totally disconnected, weakly locally compact group,
the compact clopen sets form a basis at the identity, so every identity neighbourhood contains a
compact open subgroup.

## Main results

* `IsCompact.exists_openSubgroup_subset`: a compact open set containing the identity contains a
  compact open subgroup.
* `IsClopen.of_isOpen_stabilizer`, `IsCompact.inv_of_isOpen_stabilizer`: a set whose left
  translation stabilizer is open is clopen, and if it is compact, then so is its inverse. Only
  separate continuity of the multiplication is assumed.
* `TauCeti.IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace`: a
  zero-dimensional, weakly locally compact topological group is nonarchimedean. This covers
  Hausdorff, totally disconnected, locally compact groups, and in particular profinite groups.
* `NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup`: in a weakly locally compact
  nonarchimedean group the compact open subgroups form a basis of neighbourhoods of the identity.
* `NonarchimedeanGroup.nhds_hasBasis_isCompact_openSubgroup`,
  `NonarchimedeanGroup.isCoinitial_isCompact_openSubgroup`: left cosets of compact open subgroups
  form a basis at every point, and the compact open subgroups are coinitial among open subgroups.
* `NonarchimedeanGroup.eq_one_of_forall_mem_isCompact_openSubgroup`,
  `NonarchimedeanGroup.discreteTopology_of_forall_isCompact_openSubgroup_le`: in a T1 such group
  the compact open subgroups meet in `{1}`, so an open subgroup inside all of them makes the
  group discrete.
* `Subgroup.isOpen_iff_exists_isCompact_openSubgroup_le`: in such a group a subgroup is open
  exactly when it contains a compact open subgroup.
* `OpenSubgroup.directedOn_isCompact`: the compact open subgroups are directed under reverse
  inclusion.
* `OpenSubgroup.isCompact_comap_subtype`: the trace of a compact open subgroup on a closed subgroup
  is compact.
* `OpenSubgroup.nhds_one_hasBasis_isCompact_and_le`,
  `OpenSubgroup.exists_isCompact_le_normal_of_mem_nhds_one`: the compact open subgroups inside a
  compact open subgroup `U₀` form a basis at the identity, and can be chosen normal in `U₀`.
* `TauCeti.IsTopologicalGroup.locallyCompact_totallyDisconnected_tfae`: van Dantzig's theorem,
  the equivalence of the three descriptions of a locally profinite group.

All results have additive versions.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.1, p. 7.
* L. Kramer, *Locally Compact Groups and Lie Groups*, Chapter 1, version of 19 May 2020,
  Lemma 1.41, Proposition 1.43 and Theorem 1.44, pp. 17–19. Lemma 1.41 is the translation
  stabilizer argument, with right translations where this file uses left translations.
-/

public section

open Set Filter
open scoped Pointwise Topology

variable {G : Type*} [Group G] [TopologicalSpace G]

section ExistsOpenSubgroup

variable [IsTopologicalGroup G] {C : Set G}

/-- **Compact open subgroups inside compact open sets.** In a topological group, a compact open
set containing the identity contains a compact open subgroup: its left translation stabilizer. -/
@[to_additive /-- In a topological additive group, a compact open set containing zero contains a
compact open additive subgroup: its translation stabilizer. -/]
theorem IsCompact.exists_openSubgroup_subset (hC : IsCompact C) (hCo : IsOpen C)
    (h1 : (1 : G) ∈ C) : ∃ H : OpenSubgroup G, IsCompact (H : Set G) ∧ (H : Set G) ⊆ C := by
  let H : OpenSubgroup G := ⟨MulAction.stabilizer G C, hC.isOpen_stabilizer hCo⟩
  have hHC : (H : Set G) ⊆ C := fun h hh ↦ by
    simpa [MulAction.mem_stabilizer_iff.1 hh] using smul_mem_smul_set (a := h) h1
  exact ⟨H, hC.of_isClosed_subset H.isClosed hHC, hHC⟩

end ExistsOpenSubgroup

section OpenStabilizer

variable [SeparatelyContinuousMul G] {S : Set G}

/-- A set whose left translation stabilizer is open is clopen: it is a union of right cosets of that
open subgroup, and so is its complement. -/
@[to_additive IsClopen.of_isOpen_addStabilizer /-- A set whose translation stabilizer is open is
clopen: it is a union of cosets of that open additive subgroup, and so is its complement. -/]
theorem IsClopen.of_isOpen_stabilizer (h : IsOpen (MulAction.stabilizer G S : Set G)) :
    IsClopen S := by
  have hS : IsLocallyConstant (· ∈ S) :=
    OpenSubgroup.isLocallyConstant_of_forall_mul_eq ⟨_, h⟩ fun _ hu g ↦
      propext (MulAction.mem_stabilizer_set.1 hu g)
  simpa using hS.isClopen_fiber True

/-- A compact set whose left translation stabilizer is open has compact inverse. Inversion need not
be continuous: the set is a finite union of right cosets `K x` of its stabilizer `K`, which is
compact if there is such a coset, so the inverse is a finite union of compact sets `x⁻¹ K`. -/
@[to_additive IsCompact.neg_of_isOpen_addStabilizer /-- A compact set whose left translation
stabilizer is open has compact negation. Negation need not be continuous: the set is a finite union
of right cosets `K + x` of its stabilizer `K`, which is compact if there is such a coset, so the
negation is a finite union of compact sets `-x + K`. -/]
theorem IsCompact.inv_of_isOpen_stabilizer (hS : IsCompact S)
    (h : IsOpen (MulAction.stabilizer G S : Set G)) : IsCompact S⁻¹ := by
  let K : OpenSubgroup G := ⟨_, h⟩
  have hK (x) (hx : x ∈ S) : IsCompact (K : Set G) := by
    refine (Homeomorph.mulRight x).isCompact_image.1 <| hS.of_isClosed_subset
      ((Homeomorph.mulRight x).isClosed_image.2 K.isClosed) (image_subset_iff.2 fun k hk ↦ ?_)
    exact (MulAction.mem_stabilizer_set.1 hk x).2 hx
  obtain ⟨t, ht, hSt⟩ := hS.elim_nhds_subcover (fun x ↦ (· * x⁻¹) ⁻¹' (K : Set G)) fun x _ ↦
    (K.isOpen.preimage (continuous_mul_const _)).mem_nhds (by simp)
  convert t.isCompact_biUnion fun x hx ↦ (hK x (ht x hx)).smul x⁻¹ using 1
  ext g
  simp only [Set.mem_inv, mem_iUnion, mem_smul_set_iff_inv_smul_mem, inv_inv, exists_prop,
    smul_eq_mul, SetLike.mem_coe]
  refine ⟨fun hg ↦ ?_, fun ⟨x, hx, hxg⟩ ↦ ?_⟩
  · obtain ⟨x, hx, hxg⟩ := mem_iUnion₂.1 (hSt hg)
    exact ⟨x, hx, by simpa using K.inv_mem hxg⟩
  · simpa using (MulAction.mem_stabilizer_set.1 (K.inv_mem hxg) x).2 (ht x hx)

end OpenStabilizer

/-- The compact open subgroups of a topological group are directed under reverse inclusion: the
intersection of two of them is again one. -/
@[to_additive /-- The compact open additive subgroups of a topological additive group are
directed under reverse inclusion. -/]
theorem OpenSubgroup.directedOn_isCompact [SeparatelyContinuousMul G] :
    DirectedOn (· ≥ ·) {H : OpenSubgroup G | IsCompact (H : Set G)} := fun H₁ h₁ H₂ _ ↦
  ⟨H₁ ⊓ H₂, h₁.of_isClosed_subset (H₁ ⊓ H₂).isClosed inter_subset_left, inf_le_left, inf_le_right⟩

/-- In a weakly locally compact nonarchimedean group the compact open subgroups form a basis of
neighbourhoods of the identity. -/
@[to_additive /-- In a weakly locally compact nonarchimedean additive group the compact open
additive subgroups form a basis of neighbourhoods of zero. -/]
theorem NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] :
    (𝓝 (1 : G)).HasBasis (fun H : OpenSubgroup G ↦ IsCompact (H : Set G)) (↑) := by
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨H, _, hHU⟩ ↦ mem_of_superset H.mem_nhds_one hHU⟩⟩
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨H, hH⟩ := NonarchimedeanGroup.is_nonarchimedean _ (inter_mem hU hK1)
  exact ⟨H, hK.of_isClosed_subset H.isClosed (hH.trans inter_subset_right),
    hH.trans inter_subset_left⟩

namespace NonarchimedeanGroup

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- In a weakly locally compact nonarchimedean group, left cosets of compact open subgroups form a
neighbourhood basis at every point `g : G`. -/
@[to_additive /-- In a weakly locally compact nonarchimedean additive group, left cosets of compact
open additive subgroups form a neighbourhood basis at every point `g : G`. -/]
theorem nhds_hasBasis_isCompact_openSubgroup (g : G) :
    (𝓝 g).HasBasis (fun H : OpenSubgroup G ↦ IsCompact (H : Set G)) fun H ↦ g • (H : Set G) := by
  have h := (nhds_one_hasBasis_isCompact_openSubgroup (G := G)).map (Homeomorph.mulLeft g)
  rw [(Homeomorph.mulLeft g).map_nhds_eq 1] at h
  simpa [← Set.image_smul, smul_eq_mul] using h

/-- In a weakly locally compact nonarchimedean group, the compact open subgroups are coinitial in
`OpenSubgroup G` (cofinal under reverse inclusion `≥`). -/
@[to_additive /-- In a weakly locally compact nonarchimedean additive group, the compact open
additive subgroups are coinitial in `OpenAddSubgroup G` (cofinal under reverse inclusion `≥`). -/]
theorem isCoinitial_isCompact_openSubgroup :
    IsCoinitial {V : OpenSubgroup G | IsCompact (V : Set G)} := fun W ↦
  (nhds_one_hasBasis_isCompact_openSubgroup (G := G)).mem_iff.1 W.mem_nhds_one

variable [T1Space G]

/-- In a T1, weakly locally compact nonarchimedean group, an element lying in every compact open
subgroup is the identity. -/
@[to_additive /-- In a T1, weakly locally compact nonarchimedean additive group, an element lying
in every compact open additive subgroup is zero. -/]
theorem eq_one_of_forall_mem_isCompact_openSubgroup {g : G}
    (h : ∀ V : OpenSubgroup G, IsCompact (V : Set G) → g ∈ V) : g = 1 := by
  by_contra hne
  obtain ⟨V, hVc, hVg⟩ := (nhds_one_hasBasis_isCompact_openSubgroup (G := G)).mem_iff.1
    (isOpen_compl_singleton.mem_nhds (Ne.symm hne))
  exact hVg (h V hVc) rfl

/-- A T1, weakly locally compact nonarchimedean group is discrete as soon as some open subgroup `U`
lies in every compact open subgroup. -/
@[to_additive /-- A T1, weakly locally compact nonarchimedean additive group is discrete as soon
as some open additive subgroup `U` lies in every compact open additive subgroup. -/]
theorem discreteTopology_of_forall_isCompact_openSubgroup_le {U : OpenSubgroup G}
    (h : ∀ V : OpenSubgroup G, IsCompact (V : Set G) → U ≤ V) : DiscreteTopology G := by
  refine discreteTopology_of_isOpen_singleton_one ?_
  convert U.isOpen using 1
  exact Set.ext fun g ↦ ⟨fun hg ↦ hg ▸ U.one_mem,
    fun hg ↦ eq_one_of_forall_mem_isCompact_openSubgroup fun V hV ↦ h V hV hg⟩

end NonarchimedeanGroup

/-- In a weakly locally compact nonarchimedean group, a subgroup is open exactly when it contains
a compact open subgroup. -/
@[to_additive /-- In a weakly locally compact nonarchimedean additive group, an additive subgroup
is open exactly when it contains a compact open additive subgroup. -/]
theorem Subgroup.isOpen_iff_exists_isCompact_openSubgroup_le [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] (H : Subgroup G) :
    IsOpen (H : Set G) ↔ ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ (U : Subgroup G) ≤ H :=
  ⟨fun hH ↦ NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup.mem_iff.1
    (hH.mem_nhds H.one_mem), fun ⟨_, _, hUH⟩ ↦ H.isOpen_of_openSubgroup hUH⟩

namespace OpenSubgroup

/-- The trace of a compact open subgroup on a closed subgroup is compact. -/
@[to_additive /-- The trace of a compact open additive subgroup on a closed additive subgroup is
compact. -/]
theorem isCompact_comap_subtype {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsCompact (U.comap H.subtype continuous_subtypeVal : Set H) :=
  hH.isClosedEmbedding_subtypeVal.isCompact_preimage hU

/-- In a nonarchimedean group (in particular, in any locally profinite group), the compact open
subgroups contained in a given compact open subgroup `U₀` form a basis of `𝓝 (1 : G)`. -/
@[to_additive /-- In a nonarchimedean additive group (in particular, in any locally profinite
additive group), the compact open additive subgroups contained in a given compact open additive
subgroup `U₀` form a basis of `𝓝 (0 : G)`. -/]
theorem nhds_one_hasBasis_isCompact_and_le [NonarchimedeanGroup G] {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) :
    (𝓝 (1 : G)).HasBasis (fun V : OpenSubgroup G ↦ IsCompact (V : Set G) ∧ V ≤ U₀)
      fun V ↦ (V : Set G) :=
  (NonarchimedeanGroup.nhds_one_hasBasis_openSubgroup G).to_hasBasis'
    (fun W _ ↦ isCoinitial_isCompact_and_le hU₀ W) fun V _ ↦ V.mem_nhds_one

/-- **Profinite normal refinement inside a compact open subgroup.** Because a compact open subgroup
`U₀` of a totally disconnected topological group is profinite, every identity neighbourhood of `G`
contains a compact open subgroup `V ≤ U₀` whose trace `V.toSubgroup.subgroupOf U₀.toSubgroup` is
normal in `U₀`. -/
@[to_additive /-- **Profinite normal refinement inside a compact open additive subgroup.** Because
a compact open additive subgroup `U₀` of a totally disconnected topological additive group is
profinite, every neighbourhood of `0` in `G` contains a compact open additive subgroup `V ≤ U₀`
whose trace `V.toAddSubgroup.addSubgroupOf U₀.toAddSubgroup` is normal in `U₀`. -/]
theorem exists_isCompact_le_normal_of_mem_nhds_one [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) {s : Set G}
    (hs : s ∈ 𝓝 (1 : G)) :
    ∃ V : OpenSubgroup G,
      IsCompact (V : Set G) ∧ V ≤ U₀ ∧ (V.toSubgroup.subgroupOf U₀.toSubgroup).Normal ∧
        (V : Set G) ⊆ s := by
  -- Work in the underlying subgroup `U₀' = U₀.toSubgroup`, which is compact and open in `G` and
  -- therefore profinite in the subspace topology.
  let U₀' : Subgroup G := U₀.toSubgroup
  have hU₀'_compact : IsCompact (U₀' : Set G) := by simpa [U₀'] using hU₀
  have hU₀'_open : IsOpen (U₀' : Set G) := by simpa [U₀'] using U₀.isOpen
  have : CompactSpace U₀' := isCompact_iff_compactSpace.mp hU₀'_compact
  have hs_sub : (((↑) : U₀' → G) ⁻¹' s) ∈ 𝓝 (1 : U₀') :=
    continuous_subtypeVal.continuousAt hs
  obtain ⟨W, hWs, hW_open, h1W⟩ := mem_nhds_iff.mp hs_sub
  obtain ⟨N, hNW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := U₀') hW_open h1W
  -- Push `N` forward along the open subtype inclusion `U₀' →* G`.
  let H_sub : Subgroup G := N.toSubgroup.map U₀'.subtype
  have hH_open : IsOpen (H_sub : Set G) := by
    rw [Subgroup.coe_map, Subgroup.coe_subtype]
    exact hU₀'_open.isOpenMap_subtypeVal _ N.toOpenSubgroup.isOpen
  let V : OpenSubgroup G := ⟨H_sub, hH_open⟩
  have hVU₀ : V ≤ U₀ := by
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  have hsub : V.toSubgroup.subgroupOf U₀' = N.toSubgroup := by
    ext x
    simp [V, H_sub, Subgroup.mem_subgroupOf]
  refine ⟨V, hU₀.of_isClosed_subset V.isClosed hVU₀, hVU₀, ?_, ?_⟩
  · rw [hsub]
    exact N.isNormal'
  · rintro _ ⟨x, hxN, rfl⟩
    exact hWs (hNW hxN)

end OpenSubgroup

namespace TauCeti

/-- **Van Dantzig's theorem**, in instance form: a zero-dimensional, weakly locally compact
topological group is nonarchimedean. This covers Hausdorff, totally disconnected, weakly locally
compact groups, which are zero-dimensional, and in particular profinite groups. Every
neighbourhood of the identity contains in fact a compact open subgroup, by
`NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup`. -/
@[to_additive IsTopologicalAddGroup.nonarchimedeanAddGroup_of_weaklyLocallyCompactSpace
/-- **Van Dantzig's theorem**, in instance form: a zero-dimensional, weakly locally compact
topological additive group is nonarchimedean. This covers Hausdorff, totally disconnected, weakly
locally compact additive groups, and in particular compact totally disconnected ones. -/]
instance (priority := 100) IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
    [IsTopologicalGroup G] [ZeroDimensionalSpace G] [WeaklyLocallyCompactSpace G] :
    NonarchimedeanGroup G where
  is_nonarchimedean U hU := by
    obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
    obtain ⟨C, ⟨hCc, hC1⟩, hCUK⟩ := (nhds_basis_isClopen (1 : G)).mem_iff.1 (inter_mem hU hK1)
    obtain ⟨H, -, hHC⟩ := (hK.of_isClosed_subset hCc.isClosed (hCUK.trans inter_subset_right))
      |>.exists_openSubgroup_subset hCc.isOpen hC1
    exact ⟨H, hHC.trans (hCUK.trans inter_subset_left)⟩

/-- **Van Dantzig's theorem.** For a Hausdorff topological group `G` the following are
equivalent:
1. `G` is locally compact and totally disconnected;
2. `G` is locally compact and nonarchimedean;
3. every neighbourhood of the identity contains a compact open subgroup.

Such a group is called *locally profinite*. -/
@[to_additive IsTopologicalAddGroup.locallyCompact_totallyDisconnected_tfae
/-- **Van Dantzig's theorem.** For a Hausdorff topological additive group `G` the following are
equivalent:
1. `G` is locally compact and totally disconnected;
2. `G` is locally compact and nonarchimedean;
3. every neighbourhood of zero contains a compact open additive subgroup. -/]
theorem IsTopologicalGroup.locallyCompact_totallyDisconnected_tfae [IsTopologicalGroup G]
    [T2Space G] :
    List.TFAE [LocallyCompactSpace G ∧ TotallyDisconnectedSpace G,
      LocallyCompactSpace G ∧ NonarchimedeanGroup G,
      ∀ U ∈ 𝓝 (1 : G), ∃ H : OpenSubgroup G, IsCompact (H : Set G) ∧ (H : Set G) ⊆ U] := by
  tfae_have 1 → 2 := fun ⟨_, _⟩ ↦ ⟨inferInstance, inferInstance⟩
  tfae_have 2 → 3 := fun ⟨_, _⟩ U hU ↦
    (NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup.mem_iff.1 hU)
  tfae_have 3 → 1 := fun h ↦ by
    have : NonarchimedeanGroup G := ⟨fun U hU ↦
      let ⟨H, _, hHU⟩ := h U hU
      ⟨H, hHU⟩⟩
    obtain ⟨H, hH, -⟩ := h univ univ_mem
    exact ⟨hH.locallyCompactSpace_of_mem_nhds_of_group H.mem_nhds_one, inferInstance⟩
  tfae_finish

end TauCeti
