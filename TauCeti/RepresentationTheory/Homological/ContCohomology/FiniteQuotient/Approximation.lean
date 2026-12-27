/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.Topology.Algebra.GroupAction.ForcedDiscrete

import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Descent
import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Norm
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Compactness.Normed

/-!
# Finite-quotient approximation of continuous 1-cochains

`ContinuousMap.exists_finiteQuotient_approx` uniformly approximates a continuous map from a
profinite group into a pseudometric space by a map on a finite quotient. The approximant takes
values in the subgroup invariants of an additive group with an action continuous for the
discrete topology. The error is measured after applying a dense-range map from those
coefficients into the pseudometric space. The proof uses cylinder density
(`TauCeti.dense_setOf_comp_quotientMk`) and discrete descent
(`TauCeti.ContCohomology.exists_openNormalSubgroup_descendContinuous`).

`ContinuousMap.exists_finiteQuotient_approx_d1` also controls the degree-one differential
when the comparison map is a dense-range equivariant additive homomorphism and the action on
the seminormed target is jointly continuous. In particular, a continuous cocycle can be
replaced by a finite-quotient cochain whose cocycle defect is uniformly small in the target,
as needed for controlled trace homotopy. The differential comparison uses
`TauCeti.ContCohomology.cochainsMap2_d1` and `IsCompact.exists_pos_forall_norm_lt` controls
the translated error. The norm-preserving case for cocycles
`ContinuousMap.exists_norm_controlled_finiteQuotient_approx` preserves the norm bound of the
cochain and controls the cocycle defect in the original coefficients.

See Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, §14.3, Lemma 14.3.1.
-/

public section

open TauCeti TauCeti.ContCohomology

namespace ContinuousMap

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- A continuous map from a profinite group to a pseudometric space is uniformly approximated
through a dense-range map `φ` by a finite-quotient map valued in the subgroup invariants of a
coefficient group whose action is continuous for the discrete topology.

See Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, §14.3, Lemma 14.3.1. -/
theorem exists_finiteQuotient_approx {A : Type*} [AddGroup A] [DistribMulAction G A]
    [ContinuousSMul G (ForcedDiscrete A)] {X : Type*} [PseudoMetricSpace X]
    (f : C(G, X)) {φ : A → X} (hφ : DenseRange φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (U : OpenNormalSubgroup G) (a : G ⧸ U.toSubgroup → FixedPoints.addSubgroup U.toSubgroup A),
      ∀ g : G, dist (f g) (φ (a (QuotientGroup.mk g))) < δ := by
  obtain ⟨b, ⟨V, c, hc⟩, hb⟩ :=
    (dense_setOf_comp_quotientMk (G := G) X).exists_dist_lt f (half_pos hδ)
  choose x hx using fun q ↦ hφ.exists_dist_lt (c q) (half_pos hδ)
  have : DiscreteTopology (G ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
  have hxdisc : Continuous (fun q : G ⧸ V.toSubgroup ↦ ForcedDiscrete.addEquiv A (x q)) :=
    continuous_of_discreteTopology
  obtain ⟨U, -, a', -, ha'⟩ :=
    exists_openNormalSubgroup_descendContinuous V _ (hxdisc.comp QuotientGroup.continuous_mk)
  let e : ForcedDiscrete A →+[G] A := ForcedDiscrete.addEquivSymmHom A
  let a (q : G ⧸ U.toSubgroup) : FixedPoints.addSubgroup U.toSubgroup A :=
    e.fixedPointsMap U.toSubgroup (a' q)
  have ha (q : G ⧸ U.toSubgroup) : (a q : A) = (ForcedDiscrete.addEquiv A).symm (a' q) :=
    (e.coe_fixedPointsMap U.toSubgroup (a' q)).trans (ForcedDiscrete.addEquivSymmHom_apply A _)
  refine ⟨U, a, fun g ↦ ?_⟩
  have hfg : dist (f g) (c (QuotientGroup.mk g)) < δ / 2 := by
    rw [← Function.comp_apply (f := c), hc]
    exact ContinuousMap.dist_lt_iff_of_nonempty.mp hb g
  simp only [ha, ha', Function.comp_apply, AddEquiv.symm_apply_apply]
  exact (dist_triangle _ (c (QuotientGroup.mk g)) _).trans_lt
    (add_halves δ ▸ add_lt_add hfg (hx (QuotientGroup.mk g)))

section Differential

variable {A E : Type*} [AddCommGroup A] [DistribMulAction G A]
  [ContinuousSMul G (ForcedDiscrete A)] [SeminormedAddCommGroup E] [DistribMulAction G E]
  [ContinuousSMul G E]

/-- For a profinite group acting continuously on discrete coefficients and jointly continuously
on seminormed coefficients, a continuous `1`-cochain into the latter is approximated by a
finite-quotient cochain in the subgroup invariants of the former. After pullback along the
quotient map and application of the dense-range equivariant additive homomorphism `φ`,
both cochain and differential errors are strictly below the prescribed positive radius.

See Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, §14.3, Lemma 14.3.1. -/
theorem exists_finiteQuotient_approx_d1 (f : C(G, E)) (φ : A →+[G] E)
    (hφ : DenseRange φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : OpenNormalSubgroup G) (a : G ⧸ U.toSubgroup → FixedPoints.addSubgroup U.toSubgroup A),
      (∀ g : G, ‖f g - φ (a (QuotientGroup.mk g))‖ < ε) ∧
      ∀ g h : G, ‖d1 G E f (g, h) -
        φ (d1 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup A) a
          (QuotientGroup.mk g, QuotientGroup.mk h))‖ < ε := by
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨r, hr, hsmul⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set G)).exists_pos_forall_norm_lt
      (Q := fun (x : E) g ↦ ‖g • x‖ < ε / 3) fun g _ ↦ by
        have hcont : ContinuousAt (fun p : E × G ↦ ‖p.2 • p.1‖) (0, g) := by fun_prop
        exact hcont.eventually_lt_const (by simpa only [smul_zero, norm_zero] using hthird)
  let δ := min r (ε / 3)
  have hδ : 0 < δ := lt_min hr hthird
  obtain ⟨U, a, ha⟩ := f.exists_finiteQuotient_approx hφ hδ
  simp only [dist_eq_norm] at ha
  have hδε : δ ≤ ε / 3 := min_le_right r _
  refine ⟨U, a, fun g ↦ by linarith only [ha g, hδε, hε], fun g h ↦ ?_⟩
  let q := QuotientGroup.mk' U.toSubgroup
  have hq (k : G) : q k = QuotientGroup.mk k := QuotientGroup.mk'_apply _ _
  let ψ := (φ : A →+ E).comp (FixedPoints.addSubgroup U.toSubgroup A).subtype
  have hψ (m : FixedPoints.addSubgroup U.toSubgroup A) : ψ m = φ (m : A) := by
    simp only [ψ, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
      DistribMulActionHom.coe_fn_coe]
  have hequiv k m : ψ (q k • m) = k • ψ m := by
    rw [hψ, hψ]
    exact (congrArg φ (U.toSubgroup.fixedPoints_subtype_mk'_smul k m)).trans (map_smul φ k (m : A))
  have hpull : cochainsMap1 q ψ a = fun k ↦ φ (a (QuotientGroup.mk k)) := funext fun k ↦ by
    simp only [cochainsMap1_apply, hq, hψ]
  have hmap := congrFun (cochainsMap2_d1 q ψ hequiv a) (g, h)
  simp only [hpull, cochainsMap2_apply, hq, hψ] at hmap
  rw [hmap]
  refine (norm_d1_apply_sub_le _ _ g h).trans_lt ?_
  have htranslated := hsmul ((ha h).trans_le (min_le_left r _)) g (Set.mem_univ g)
  linarith only [htranslated, (ha (g * h)).trans_le hδε, (ha g).trans_le hδε]

end Differential

section NormControlled

variable {A E : Type*} [SeminormedAddCommGroup A] [DistribMulAction G A]
  [ContinuousSMul G (ForcedDiscrete A)] [SeminormedAddCommGroup E] [IsUltrametricDist E]
  [DistribMulAction G E] [ContinuousSMul G E]

/-- For a norm-preserving, dense-range equivariant coefficient homomorphism, a bounded continuous
cocycle admits a finite-quotient approximation with the same norm bound and small cocycle defect
in the original coefficients. -/
theorem exists_norm_controlled_finiteQuotient_approx (f : C(G, E)) (hc : (f : G → E) ∈ Z1 G E)
    (φ : A →+[G] E) (hdense : DenseRange φ) (hφ : ∀ a : A, ‖φ a‖ = ‖a‖)
    {R δ : ℝ} (hbound : ∀ g, ‖f g‖ ≤ R) (hδ : 0 < δ) :
    ∃ (U : OpenNormalSubgroup G)
      (a : G ⧸ U.toSubgroup → FixedPoints.addSubgroup U.toSubgroup A),
      (∀ g : G, ‖f g - φ (a (QuotientGroup.mk g))‖ < δ) ∧
      (∀ q, ‖(a q : A)‖ ≤ R) ∧
      ∀ q r, ‖(d1 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup A) a
        (q, r) : A)‖ ≤ δ := by
  have hR : 0 ≤ R := (norm_nonneg (f 1)).trans (hbound 1)
  by_cases hR0 : R = 0
  · subst R
    refine ⟨⊤, 0, ?_, ?_, ?_⟩
    · intro g
      simpa only [Pi.zero_apply, AddSubgroup.coe_zero, map_zero, sub_zero] using
        (hbound g).trans_lt hδ
    · intro q
      simp
    · intro q r
      simpa [d1_apply] using hδ.le
  have hε : 0 < min δ R := lt_min hδ (lt_of_le_of_ne hR (Ne.symm hR0))
  obtain ⟨U, a, ha, hda⟩ := f.exists_finiteQuotient_approx_d1 φ hdense hε
  refine ⟨U, a, fun g ↦ (ha g).trans_le (min_le_left _ _), ?_, ?_⟩
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← hφ]
    apply IsUltrametricDist.norm_le_of_norm_sub_le (hbound g)
    rw [norm_sub_rev]
    exact (ha g).le.trans (min_le_right _ _)
  · intro q r
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective r
    have hdc : d1 G E f = 0 := d1_apply_eq_zero_iff.mpr (mem_Z1_iff.mp hc).2
    have hh := hda g h
    rw [hdc, Pi.zero_apply, zero_sub, norm_neg, hφ] at hh
    exact hh.le.trans (min_le_left _ _)

end NormControlled

end ContinuousMap
