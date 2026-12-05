/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.PAdicAnalytic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Uniform power-subgroup levels below a compact `p`-adic analytic level

Let `G` be a topological group and `p` a prime. A compact open subgroup `K₀` of `G` which is a
compact `p`-adic analytic group contains an open uniform subgroup `U` normalized by `K₀`. The
levels `U_r = U^{p^r}` of the lower `p`-series of `U`
(`TauCeti.CompactOpenSubgroup.pLowerCentralSeries`) then form a descending basis of open normal
uniform pro-`p` subgroups with `[K₀ : U_r] = [K₀ : U_0] p ^ (d r)`, where `d` is the dimension of
`K₀`. The group `G` need not be assumed totally disconnected: it is, since `K₀` is.

## Main results

* `TauCeti.CompactOpenSubgroup.exists_isUniform_le_conj_smul_eq`: a compact open subgroup `K₀`
  which is compact `p`-adic analytic contains a uniform compact open subgroup normalized by `K₀`.
* `TauCeti.CompactOpenSubgroup.exists_hasAntitoneBasis_isUniform_conj_smul_eq`: a compact open
  subgroup `K₀` which is compact `p`-adic analytic contains a descending neighbourhood basis of the
  identity by uniform compact open subgroups normalized by `K₀`, with indices
  `[K₀ : U_r] = [K₀ : U_0] p ^ (d r)` for the dimension `d` of `K₀`.

## References

* M. Emerton, *On the interpolation of systems of eigenvalues attached to automorphic Hecke
  eigenforms*, author draft of 2 January 2006, §2.1 opening, p. 20: the tower of levels over a
  normal basis of a compact open subgroup.
* P. Schneider and J. Teitelbaum, *Banach space representations and Iwasawa theory*, Israel J.
  Math. 127 (2002), §3 opening, p. 13: compact `p`-adic analytic groups have open uniform pro-`p`
  subgroups.
* J. D. Dixon, M. P. F. du Sautoy, A. Mann and D. Segal, *Analytic pro-`p` groups*, second
  edition, Chapter 4: uniform groups, their power subgroups `G^{p^k}` and the indices
  `[G : G^{p^k}] = p ^ (d * k)`.
-/

public section

open Filter Topology

namespace TauCeti

namespace CompactOpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### A uniform normal basis below a compact `p`-adic analytic level -/

section Analytic

variable {p : ℕ} (K₀ : CompactOpenSubgroup G)

/-- **A uniform subgroup normalized by a compact `p`-adic analytic level.** A compact open
subgroup `K₀` which is a compact `p`-adic analytic group contains a uniform compact open subgroup
of `G` normalized by `K₀`: the image of an open normal uniform subgroup of `K₀`. -/
theorem exists_isUniform_le_conj_smul_eq (hK₀ : IsCompactPAdicAnalytic p K₀.toSubgroup) :
    ∃ U : CompactOpenSubgroup G, IsUniform p U.toSubgroup ∧ U ≤ K₀ ∧
      ∀ k ∈ K₀, ContinuousAut.conj k • U = U := by
  obtain ⟨W, hW⟩ := hK₀.exists_isUniform
  refine ⟨K₀.mapOpenSubgroup W.toOpenSubgroup, ?_, K₀.mapOpenSubgroup_le _, fun k hk ↦
    conj_smul_mapOpenSubgroup_eq_self W hk⟩
  rw [toSubgroup_mapOpenSubgroup]
  exact isUniform_map_subtype_iff.mpr hW

/-- **A uniform normal basis below a compact `p`-adic analytic level.** A compact open subgroup
`K₀` which is a compact `p`-adic analytic group of dimension `d` contains a descending sequence of
uniform compact open subgroups `U_r`, each normalized by `K₀`, which is a neighbourhood basis of
the identity of `G` and satisfies `[K₀ : U_r] = [K₀ : U_0] p ^ (d r)`. The subgroups are the
levels `U_r = U^{p^r}` of a uniform subgroup `U = U_0` normalized by `K₀`. -/
theorem exists_hasAntitoneBasis_isUniform_conj_smul_eq [Fact p.Prime]
    (hK₀ : IsCompactPAdicAnalytic p K₀.toSubgroup) :
    ∃ U : ℕ → CompactOpenSubgroup G, (𝓝 (1 : G)).HasAntitoneBasis (fun r ↦ (U r : Set G)) ∧
      (∀ r, IsUniform p (U r).toSubgroup) ∧ (∀ r, U r ≤ K₀) ∧
      (∀ r, ∀ k ∈ K₀, ContinuousAut.conj k • U r = U r) ∧
      ∀ r, (U r).toSubgroup.relIndex K₀.toSubgroup =
        (U 0).toSubgroup.relIndex K₀.toSubgroup * p ^ (padicAnalyticDim p K₀.toSubgroup * r) := by
  have : TotallyDisconnectedSpace K₀.toSubgroup := hK₀.totallyDisconnectedSpace
  -- `G` is totally disconnected, since its open subgroup `K₀` is.
  have : TotallyDisconnectedSpace G :=
    Subgroup.totallyDisconnectedSpace_of_isOpen (H := K₀.toSubgroup) K₀.isOpen
  obtain ⟨U, hU, hUK, hUc⟩ := K₀.exists_isUniform_le_conj_smul_eq hK₀
  have hfg := hU.isTopologicallyFinitelyGenerated
  have hUK' : U.toSubgroup ≤ K₀.toSubgroup := (toSubgroup_le U K₀).2 hUK
  -- The dimension of `K₀` is that of its open uniform subgroup `U`.
  have hdim : padicAnalyticDim p K₀.toSubgroup = topologicalGeneratorRankNat U.toSubgroup hfg := by
    have hWo : IsOpen (U.toSubgroup.subgroupOf K₀.toSubgroup : Set K₀.toSubgroup) := by
      rw [Subgroup.coe_subgroupOf]
      exact U.isOpen.preimage continuous_subtypeVal
    rw [((isUniform_subgroupOf_iff hUK').mpr hU).padicAnalyticDim_eq hWo]
    exact topologicalGeneratorRankNat_congr (Subgroup.subgroupOfContinuousMulEquivOfLe hUK') _
  refine ⟨U.pLowerCentralSeries hfg p, U.hasAntitoneBasis_nhds_one_pLowerCentralSeries hfg p
    hU.isProP, isUniform_pLowerCentralSeries hfg p hU, fun r ↦
    (U.pLowerCentralSeries_le hfg p r).trans hUK, fun r k hk ↦ ?_, fun r ↦ ?_⟩
  · -- `k` normalizes `U`, hence every level of `U`.
    have hkU : k ∈ Subgroup.normalizer (U.toSubgroup : Set G) :=
      Subgroup.mem_normalizer_iff''.mpr fun x ↦ by
        simp only [mem_toSubgroup]
        rw [← ContinuousAut.mem_conj_smul_compactOpenSubgroup_iff, hUc k hk]
    exact ContinuousAut.conj_smul_compactOpenSubgroup_eq_self_of_mem_normalizer
      (U.normalizer_le_normalizer_pLowerCentralSeries hfg p r hkU)
  · rw [pLowerCentralSeries_zero, ← Subgroup.relIndex_mul_relIndex _ _ _
      ((toSubgroup_le _ _).2 (U.pLowerCentralSeries_le hfg p r)) hUK',
      relIndex_pLowerCentralSeries hfg p hU, hdim, mul_comm]

end Analytic

end CompactOpenSubgroup

end TauCeti
