/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.GroupAction.Equiv
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Norm
public import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
public import TauCeti.Topology.Algebra.GroupAction.ForcedDiscrete

import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Descent
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Finite-quotient approximation of continuous 1-cochains

`ContinuousMap.exists_finiteQuotient_approx_d1` approximates a continuous `1`-cochain and its
differential for a jointly continuous action of a profinite group. After applying a dense-range
equivariant additive map, the approximation is uniform. The approximant takes values in the
subgroup invariants of the discrete source, whose action has open point stabilizers.

The main dependencies are
`TauCeti.dense_setOf_comp_quotientMk` for cylinder approximation,
`TauCeti.ContCohomology.exists_openNormalSubgroup_descendContinuous` for descent,
`TauCeti.ContCohomology.cochainsMap2_d1` for compatibility with the differential, and Mathlib’s
`generalized_tube_lemma` for uniform control of the action near zero.

See Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, §14.3, Lemma 14.3.1.
-/

public section

open TauCeti TauCeti.ContCohomology

namespace ContinuousMap

variable {G A E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  [AddCommGroup A] [DistribMulAction G A] [ContinuousSMul G (ForcedDiscrete A)]
  [SeminormedAddCommGroup E] [DistribMulAction G E] [ContinuousSMul G E]

/-- For a profinite group acting continuously on discrete coefficients and jointly continuously
on seminormed coefficients, a continuous `1`-cochain into the latter is approximated by a
finite-quotient cochain in the subgroup invariants of the former. After pullback along the
quotient map and application of the dense-range equivariant map `φ`, both cochain and
differential errors are strictly below the prescribed positive radius.

See Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, §14.3, Lemma 14.3.1. -/
theorem exists_finiteQuotient_approx_d1 (f : C(G, E)) (φ : A →+[G] E)
    (hφ : DenseRange φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : OpenNormalSubgroup G) (a : G ⧸ U.toSubgroup → FixedPoints.addSubgroup U.toSubgroup A),
      (∀ g : G, ‖f g - φ (a (QuotientGroup.mk g))‖ < ε) ∧
      ∀ g h : G, ‖d1 G E f (g, h) -
        φ (d1 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup A) a
          (QuotientGroup.mk g, QuotientGroup.mk h))‖ < ε := by
  have hthird : 0 < ε / 3 := by positivity
  have hopen : IsOpen {p : G × E | ‖p.1 • p.2‖ < ε / 3} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨s, t, -, ht, hs, h0, hst⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopen fun p hp ↦ by
      have hp0 : p.2 = (0 : E) := Set.mem_singleton_iff.mp hp.2
      simpa only [Set.mem_ofPred_eq, hp0, smul_zero, norm_zero] using hthird
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp (ht.mem_nhds (h0 (Set.mem_singleton 0)))
  let δ := min r (ε / 3)
  have hδ : 0 < δ := lt_min hr hthird
  have hsmul (g : G) (y : E) (hy : ‖y‖ < δ) : ‖g • y‖ < ε / 3 :=
    hst (a := (g, y)) ⟨hs (Set.mem_univ g), hrt (by
      simpa only [Metric.mem_ball, dist_zero_right] using hy.trans_le (min_le_left r (ε / 3)))⟩
  obtain ⟨b, ⟨V, c, hc⟩, hb⟩ :=
    (dense_setOf_comp_quotientMk (G := G) E).exists_dist_lt f (half_pos hδ)
  choose x hx using fun q ↦ hφ.exists_dist_lt (c q) (half_pos hδ)
  have : DiscreteTopology (G ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
  have hxdisc : Continuous (fun q : G ⧸ V.toSubgroup ↦ ForcedDiscrete.addEquiv A (x q)) :=
    continuous_of_discreteTopology
  obtain ⟨U, -, a', -, ha'⟩ :=
    exists_openNormalSubgroup_descendContinuous V _ (hxdisc.comp QuotientGroup.continuous_mk)
  let a (q : G ⧸ U.toSubgroup) : FixedPoints.addSubgroup U.toSubgroup A :=
    ⟨(ForcedDiscrete.addEquiv A).symm (a' q),
      (FixedPoints.mem_addSubgroup U.toSubgroup A _).2 fun u ↦ by
        apply (ForcedDiscrete.addEquiv A).injective
        rw [Subgroup.smul_def, ← ForcedDiscrete.smul_addEquiv, AddEquiv.apply_symm_apply]
        simpa only [Subgroup.smul_def] using
          (FixedPoints.mem_addSubgroup U.toSubgroup (ForcedDiscrete A) _).1 (a' q).property u⟩
  have ha (g : G) : ‖f g - φ (a (QuotientGroup.mk g))‖ < δ := by
    have hfg : dist (f g) (c (QuotientGroup.mk g)) < δ / 2 := by
      rw [← Function.comp_apply (f := c), hc]
      exact ContinuousMap.dist_lt_iff_of_nonempty.mp hb g
    simp only [a, ha', Function.comp_apply, AddEquiv.symm_apply_apply, ← dist_eq_norm]
    exact (dist_triangle _ (c (QuotientGroup.mk g)) _).trans_lt
      (add_halves δ ▸ add_lt_add hfg (hx (QuotientGroup.mk g)))
  have hδε : δ ≤ ε / 3 := min_le_right r _
  refine ⟨U, a, fun g ↦ by linarith only [ha g, hδε, hε], fun g h ↦ ?_⟩
  let q := QuotientGroup.mk' U.toSubgroup
  let ψ := (φ : A →+ E).comp (FixedPoints.addSubgroup U.toSubgroup A).subtype
  have hequiv k m : ψ (q k • m) = k • ψ m :=
    (congrArg φ (U.toSubgroup.fixedPoints_subtype_mk'_smul k m)).trans (map_smul φ k (m : A))
  have hpull : cochainsMap1 q ψ a = fun k ↦ φ (a (QuotientGroup.mk k)) := funext fun k ↦ by
    simp only [cochainsMap1_apply, q, QuotientGroup.mk'_apply, ψ, AddMonoidHom.comp_apply,
      AddSubgroup.subtype_apply, DistribMulActionHom.coe_fn_coe]
  have hmap := congrFun (cochainsMap2_d1 q ψ hequiv a) (g, h)
  simp only [hpull, cochainsMap2_apply, q, QuotientGroup.mk'_apply, ψ, AddMonoidHom.comp_apply,
    AddSubgroup.subtype_apply, DistribMulActionHom.coe_fn_coe] at hmap
  rw [hmap]
  refine (norm_d1_apply_sub_le _ _ g h).trans_lt ?_
  linarith only [hsmul g _ (ha h), (ha (g * h)).trans_le hδε, (ha g).trans_le hδε]

end ContinuousMap
