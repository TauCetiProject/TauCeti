/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Frattini
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Uniform
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.MaximalSubgroup

/-!
# Compact `p`-adic analytic groups

By Lazard's theorem, a profinite group carries the structure of a `p`-adic analytic group exactly
when it has an open subgroup that is a uniform pro-`p` group. This file takes the group-theoretic
side of that characterization as the definition: `TauCeti.IsCompactPAdicAnalytic p G` says that
`G` is compact and totally disconnected and has an open normal subgroup that is uniform at `p`
(`TauCeti.IsUniform`). Finite discrete groups and `ℤ_p ^ d` are examples. Their completed group
algebras are the Iwasawa algebras of noncommutative Iwasawa theory, whose ring-theoretic
properties are controlled through an open normal uniform subgroup.

The **dimension** `TauCeti.padicAnalyticDim p G` is the dimension of any open uniform subgroup. It
does not depend on the subgroup: two open uniform subgroups have the same dimension
(`TauCeti.IsUniform.topologicalGeneratorRankNat_eq_of_isOpen`).

Open subgroups and quotients by closed normal subgroups of compact `p`-adic analytic groups are
again compact `p`-adic analytic, and an open subgroup has the same dimension. The common input is
that in a profinite group `G`, every open subgroup that is a topologically finitely generated
powerful pro-`p` group contains open normal uniform subgroups of `G` inside every neighbourhood
of the identity (`TauCeti.IsPowerful.exists_openNormalSubgroup_isUniform_subset`). Normality comes
from passing to a deep characteristic subgroup of an open normal subgroup.

## Main definitions

* `TauCeti.IsCompactPAdicAnalytic p G`: `G` is compact, totally disconnected, and has an open
  normal uniform subgroup.
* `TauCeti.padicAnalyticDim p G`: the dimension of an open uniform subgroup of `G`.

## Main results

* `TauCeti.IsUniform.padicAnalyticDim_eq`: every open uniform subgroup has dimension
  `padicAnalyticDim p G`.
* `TauCeti.IsUniform.padicAnalyticDim_eq_of_le`: a compact totally disconnected subgroup `H` has
  the dimension of any open uniform subgroup of `G` contained in it.
* `TauCeti.IsCompactPAdicAnalytic.of_isOpen`,
  `TauCeti.IsCompactPAdicAnalytic.padicAnalyticDim_of_isOpen`: an open subgroup of a compact
  `p`-adic analytic group is compact `p`-adic analytic, of the same dimension.
* `TauCeti.IsCompactPAdicAnalytic.quotient`: the quotient by a closed normal subgroup is compact
  `p`-adic analytic.
* `TauCeti.IsCompactPAdicAnalytic.exists_isProP`: a compact `p`-adic analytic group has an open
  normal pro-`p` subgroup.
* `TauCeti.IsCompactPAdicAnalytic.isOpen_profiniteFrattini`: the Frattini subgroup is open,
  using `Subgroup.map_subtype_profiniteFrattini_le` and openness of the uniform subgroup's
  pro-`p` Frattini subgroup.
* `TauCeti.IsUniform.isCompactPAdicAnalytic`, `TauCeti.isCompactPAdicAnalytic_of_finite`,
  `TauCeti.isCompactPAdicAnalytic_multiplicative_pi_padicInt`: compact uniform groups, finite
  discrete groups and `ℤ_p ^ X` for finite `X` are compact `p`-adic analytic.
* `TauCeti.IsUniform.padicAnalyticDim_eq_topologicalGeneratorRankNat`,
  `TauCeti.padicAnalyticDim_of_finite`, `TauCeti.padicAnalyticDim_multiplicative_pi_padicInt`: a
  compact uniform group has its dimension as a uniform group, a finite discrete group has dimension
  `0`, and `ℤ_p ^ X` has dimension `#X`.

## References

* J. D. Dixon, M. P. F. du Sautoy, A. Mann and D. Segal, *Analytic pro-`p` groups*, second
  edition, Theorem 4.2 (the terms `λ_k` of a finitely generated powerful pro-`p` group are
  eventually uniform), Chapter 4 (the dimension) and Chapter 8 (Lazard's characterization).
* K. Ardakov and K. A. Brown, *Ring-theoretic properties of Iwasawa algebras: a survey*, §§2.1
  and 2.3.
-/

public section

namespace TauCeti

open Filter Topology

universe u

/-- A topological group is **compact `p`-adic analytic** when it is compact and totally
disconnected, hence profinite, and has an open normal subgroup that is uniform at `p`. This is the
group-theoretic side of Lazard's characterization of the profinite groups that carry a compatible
`p`-adic analytic structure; the analytic side is not formalized here. -/
structure IsCompactPAdicAnalytic (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop where
  /-- A compact `p`-adic analytic group is compact. -/
  compactSpace : CompactSpace G
  /-- A compact `p`-adic analytic group is totally disconnected. -/
  totallyDisconnectedSpace : TotallyDisconnectedSpace G
  /-- A compact `p`-adic analytic group has an open normal uniform subgroup. -/
  exists_isUniform : ∃ U : OpenNormalSubgroup G, IsUniform p U.toSubgroup

/-- The **dimension** of a compact `p`-adic analytic group: the dimension (topological generator
rank) of any of its open uniform subgroups, which does not depend on the subgroup by
`TauCeti.IsUniform.padicAnalyticDim_eq`. It is `0` for a group without open uniform subgroups. -/
noncomputable def padicAnalyticDim (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : ℕ :=
  sInf {d | ∃ U : Subgroup G, IsOpen (U : Set G) ∧
    ∃ hU : IsUniform p U, topologicalGeneratorRankNat U hU.isTopologicallyFinitelyGenerated = d}

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

section Compact

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Every open uniform subgroup has dimension `padicAnalyticDim p G`.** -/
theorem IsUniform.padicAnalyticDim_eq {U : Subgroup G} (hU : IsUniform p U)
    (hUo : IsOpen (U : Set G)) :
    padicAnalyticDim p G = topologicalGeneratorRankNat U hU.isTopologicallyFinitelyGenerated := by
  obtain ⟨V, hVo, hV, hVd⟩ := Nat.sInf_mem (⟨_, U, hUo, hU, rfl⟩ :
    {d | ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∃ hU : IsUniform p U,
      topologicalGeneratorRankNat U hU.isTopologicallyFinitelyGenerated = d}.Nonempty)
  rw [padicAnalyticDim, ← hVd]
  exact hV.topologicalGeneratorRankNat_eq_of_isOpen hVo hUo hU

-- First handle the case where the powerful subgroup is already normal.
private theorem IsPowerful.exists_openNormalSubgroup_isUniform_subset_of_normal
    {U : Subgroup G} [U.Normal]
    (hU : IsPowerful p U) (hUo : IsOpen (U : Set G)) (hP : IsProP p U)
    (hfg : IsTopologicallyFinitelyGenerated U) {S : Set G} (hS : S ∈ 𝓝 (1 : G)) :
    ∃ W : OpenNormalSubgroup G, IsUniform p W.toSubgroup ∧ (W : Set G) ⊆ S := by
  obtain ⟨k, hopen, hk, hkS⟩ :=
    hU.exists_isUniform_map_pLowerCentralSeries_subset hUo hP hfg hS
  -- The term `λ_k(U)` is characteristic in the normal subgroup `U`, hence normal in `G`.
  have : ((pLowerCentralSeries p U k).map U.subtype).Normal :=
    (isTopCharacteristic_pLowerCentralSeries (G := U) p k).map_subtype_normal
  exact ⟨⟨⟨_, hopen⟩, this⟩, hk, hkS⟩

/-- Let `G` be a compact totally disconnected group with an open subgroup `U` that is a
topologically finitely generated powerful pro-`p` group. Then every neighbourhood of the
identity contains an open normal uniform subgroup of `G`. The subgroup `U` need not be normal. -/
theorem IsPowerful.exists_openNormalSubgroup_isUniform_subset {U : Subgroup G}
    (hU : IsPowerful p U) (hUo : IsOpen (U : Set G)) (hP : IsProP p U)
    (hfg : IsTopologicallyFinitelyGenerated U) {S : Set G} (hS : S ∈ 𝓝 (1 : G)) :
    ∃ W : OpenNormalSubgroup G, IsUniform p W.toSubgroup ∧ (W : Set G) ⊆ S := by
  have : CompactSpace U :=
    isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hUo).isCompact
  obtain ⟨N, hNU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo U.one_mem
  have hle : N.toSubgroup ≤ U := hNU
  obtain ⟨k, hk⟩ := (hP.hasAntitoneBasis_nhds_one_pLowerCentralSeries hfg hp.out).mem_iff.mp
    ((U.subgroupOf_isOpen N.toSubgroup N.isOpen).mem_nhds (Subgroup.one_mem _))
  -- The normal subgroup N need not be powerful. Its k-th term W lies between
  -- λ_{2k}(U) and λ_k(U), since λ_k(U) lies in N.
  let W := (pLowerCentralSeries p N.toSubgroup k).map N.toSubgroup.subtype
  have : W.Normal :=
    (isTopCharacteristic_pLowerCentralSeries (G := N.toSubgroup) p k).map_subtype_normal
  have hWU : W ≤ U := (Subgroup.map_subtype_le _).trans hle
  have hlo : pLowerCentralSeries p U (k + k) ≤ W.subgroupOf U := by
    rw [← hU.map_subtype_pLowerCentralSeries_pLowerCentralSeries hp.out hP hfg]
    rintro _ ⟨x, hx, rfl⟩
    let g := (U.subtype.comp (pLowerCentralSeries p U k).subtype).codRestrict
      N.toSubgroup (fun y ↦ hk y.property)
    have hg : Continuous g := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    rw [Subgroup.mem_subgroupOf]
    exact ⟨g x, Subgroup.map_le_iff_le_comap.mp
      (g.map_pLowerCentralSeries_le hg k) hx, rfl⟩
  have hhi : W.subgroupOf U ≤ pLowerCentralSeries p U k := by
    intro x hx
    obtain ⟨y, hy, he⟩ := Subgroup.mem_subgroupOf.mp hx
    exact (Subgroup.inclusion hle).map_pLowerCentralSeries_le
      (Subgroup.continuous_inclusion hle) k ⟨y, hy, Subtype.ext he⟩
  have ho := Subgroup.isOpen_mono hlo (hfg.isOpen_pLowerCentralSeries hp.out _)
  have e := Subgroup.subgroupOfContinuousMulEquivOfLe hWU
  have hW := (isPowerful_congr e).mp (hU.of_pLowerCentralSeries_le_of_le hp.out hP hfg hlo hhi)
  have hWo : IsOpen (W : Set G) := by
    rw [← Subgroup.map_subgroupOf_eq_of_le hWU]
    exact Subgroup.isOpen_map_subtype hUo ho
  exact hW.exists_openNormalSubgroup_isUniform_subset_of_normal hWo (hP.mono hWU)
    ((isTopologicallyFinitelyGenerated_congr e).mp (hfg.of_openSubgroup ⟨_, ho⟩)) hS

end Compact

/-- **A uniform open subgroup inside a subgroup computes its dimension.** If `W ≤ H` is an open
uniform subgroup of `G` and `H` is compact and totally disconnected, then the dimension of `H` is
the dimension of `W`, since `W` is an open uniform subgroup of `H`. -/
theorem IsUniform.padicAnalyticDim_eq_of_le {H W : Subgroup G} [CompactSpace H]
    [TotallyDisconnectedSpace H] (hW : IsUniform p W) (hWo : IsOpen (W : Set G)) (hWH : W ≤ H) :
    padicAnalyticDim p H = topologicalGeneratorRankNat W hW.isTopologicallyFinitelyGenerated := by
  rw [((isUniform_subgroupOf_iff hWH).mpr hW).padicAnalyticDim_eq
    (Subgroup.subgroupOf_isOpen H W hWo)]
  exact topologicalGeneratorRankNat_congr (Subgroup.subgroupOfContinuousMulEquivOfLe hWH) _

namespace IsCompactPAdicAnalytic

omit hp in
/-- **A compact `p`-adic analytic group has an open normal pro-`p` subgroup.** -/
theorem exists_isProP (hG : IsCompactPAdicAnalytic p G) :
    ∃ U : OpenNormalSubgroup G, IsProP p U.toSubgroup :=
  hG.exists_isUniform.imp fun _ hU ↦ hU.isProP

/-- A compact `p`-adic analytic group has open Frattini subgroup. Thus its Frattini quotient is
finite and detects full closed subgroups. See Masser–Zannier (2020), proof of Lemma 5.1. -/
theorem isOpen_profiniteFrattini (hG : IsCompactPAdicAnalytic p G) :
    IsOpen (profiniteFrattini G : Set G) := by
  have := hG.compactSpace
  have := hG.totallyDisconnectedSpace
  obtain ⟨U, hU⟩ := hG.exists_isUniform
  have := U.isNormal'
  have hOpen : IsOpen (profiniteFrattini U.toSubgroup : Set U.toSubgroup) := by
    rw [← hU.isProP.proPFrattini_eq_profiniteFrattini]
    exact hU.isTopologicallyFinitelyGenerated.isOpen_proPFrattini p
  exact U.toSubgroup.isOpen_profiniteFrattini_of_isOpen U.isOpen hOpen

/-- **An open subgroup of a compact `p`-adic analytic group is compact `p`-adic analytic.** -/
theorem of_isOpen (hG : IsCompactPAdicAnalytic p G) {H : Subgroup G}
    (hH : IsOpen (H : Set G)) : IsCompactPAdicAnalytic p H := by
  have := hG.compactSpace
  have := hG.totallyDisconnectedSpace
  obtain ⟨U, hU⟩ := hG.exists_isUniform
  obtain ⟨W, hW, hWH⟩ := hU.isPowerful.exists_openNormalSubgroup_isUniform_subset U.isOpen
    hU.isProP hU.isTopologicallyFinitelyGenerated (hH.mem_nhds H.one_mem)
  exact ⟨isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen H hH).isCompact,
    inferInstance,
    ⟨⟨⟨_, Subgroup.subgroupOf_isOpen H W W.isOpen⟩, W.isNormal'.subgroupOf H⟩,
      (isUniform_subgroupOf_iff hWH).mpr hW⟩⟩

/-- **An open subgroup of a compact `p`-adic analytic group has the same dimension.** -/
theorem padicAnalyticDim_of_isOpen (hG : IsCompactPAdicAnalytic p G) {H : Subgroup G}
    (hH : IsOpen (H : Set G)) : padicAnalyticDim p H = padicAnalyticDim p G := by
  have := hG.compactSpace
  have := hG.totallyDisconnectedSpace
  have : CompactSpace H := isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_of_isOpen H hH).isCompact
  obtain ⟨U, hU⟩ := hG.exists_isUniform
  obtain ⟨W, hW, hWH⟩ := hU.isPowerful.exists_openNormalSubgroup_isUniform_subset U.isOpen
    hU.isProP hU.isTopologicallyFinitelyGenerated (hH.mem_nhds H.one_mem)
  rw [hW.padicAnalyticDim_eq_of_le W.isOpen hWH, hW.padicAnalyticDim_eq W.isOpen]

/-- **A quotient of a compact `p`-adic analytic group by a closed normal subgroup is compact
`p`-adic analytic.** -/
theorem quotient (hG : IsCompactPAdicAnalytic p G) (N : Subgroup G) [N.Normal]
    (hN : IsClosed (N : Set G)) : IsCompactPAdicAnalytic p (G ⧸ N) := by
  have := hG.compactSpace
  have := hG.totallyDisconnectedSpace
  have : IsClosed (N : Set G) := hN
  obtain ⟨U, hU⟩ := hG.exists_isUniform
  -- The image of `U` is an open normal powerful subgroup of the quotient. It need not be
  -- torsion-free, but it contains an open normal uniform subgroup.
  let f := (QuotientGroup.mk' N).subgroupMap U.toSubgroup
  have hf : Continuous f := continuous_induced_rng.mpr
    (QuotientGroup.continuous_mk.comp continuous_subtypeVal)
  have hfs : Function.Surjective f := MonoidHom.subgroupMap_surjective _ _
  have : (U.toSubgroup.map (QuotientGroup.mk' N)).Normal :=
    U.isNormal'.map _ (QuotientGroup.mk'_surjective N)
  have hUo : IsOpen (U.toSubgroup.map (QuotientGroup.mk' N) : Set (G ⧸ N)) := by
    rw [Subgroup.coe_map]
    exact QuotientGroup.isOpenMap_coe _ U.isOpen
  obtain ⟨W, hW, -⟩ :=
    (hU.isPowerful.of_surjective f hf hfs).exists_openNormalSubgroup_isUniform_subset hUo
      (hU.isProP.of_surjective f hf hfs)
    (hU.isTopologicallyFinitelyGenerated.of_surjective hf hfs) univ_mem
  exact ⟨inferInstance, inferInstance, W, hW⟩

end IsCompactPAdicAnalytic

section Examples

omit hp in
/-- **A compact uniform group is compact `p`-adic analytic**, with the whole group as open normal
uniform subgroup. -/
theorem IsUniform.isCompactPAdicAnalytic [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsUniform p G) : IsCompactPAdicAnalytic p G :=
  ⟨inferInstance, inferInstance, ⊤, isUniform_top_iff.mpr hG⟩

/-- **The dimension of a compact uniform group** as a compact `p`-adic analytic group is its
dimension as a uniform group. -/
theorem IsUniform.padicAnalyticDim_eq_topologicalGeneratorRankNat [CompactSpace G]
    [TotallyDisconnectedSpace G] (hG : IsUniform p G) :
    padicAnalyticDim p G = topologicalGeneratorRankNat G hG.isTopologicallyFinitelyGenerated := by
  have hT := isUniform_top_iff.mpr hG
  rw [hT.padicAnalyticDim_eq isOpen_univ, hG.topologicalGeneratorRankNat_subgroup_eq isOpen_univ hT]

omit hp in
variable (p G) in
/-- **A finite discrete group is compact `p`-adic analytic**, with the trivial subgroup as open
normal uniform subgroup. -/
theorem isCompactPAdicAnalytic_of_finite [Finite G] [DiscreteTopology G] :
    IsCompactPAdicAnalytic p G :=
  ⟨inferInstance, inferInstance, ⟨⟨⊥, isOpen_discrete _⟩, inferInstance⟩,
    isUniform_of_subsingleton p _⟩

variable (p G) in
/-- **A finite discrete group has dimension `0`.** -/
theorem padicAnalyticDim_of_finite [Finite G] [DiscreteTopology G] : padicAnalyticDim p G = 0 := by
  rw [(isUniform_of_subsingleton p (⊥ : Subgroup G)).padicAnalyticDim_eq (isOpen_discrete _)]
  exact topologicalGeneratorRankNat_of_subsingleton _

variable (p) in
/-- **`ℤ_p ^ X` is compact `p`-adic analytic** for finite `X`. -/
theorem isCompactPAdicAnalytic_multiplicative_pi_padicInt (X : Type*) [Finite X] :
    IsCompactPAdicAnalytic p (Multiplicative (X → ℤ_[p])) :=
  (isUniform_multiplicative_pi_padicInt p X).isCompactPAdicAnalytic

variable (p) in
/-- **`ℤ_p ^ X` has dimension `#X`** for finite `X`. -/
theorem padicAnalyticDim_multiplicative_pi_padicInt (X : Type*) [Finite X] :
    padicAnalyticDim p (Multiplicative (X → ℤ_[p])) = Nat.card X := by
  rw [(isUniform_multiplicative_pi_padicInt p X).padicAnalyticDim_eq_topologicalGeneratorRankNat,
    topologicalGeneratorRankNat_multiplicative_pi_padicInt]

end Examples

end TauCeti
