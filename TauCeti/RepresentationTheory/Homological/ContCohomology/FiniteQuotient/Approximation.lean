/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.Topology.Algebra.GroupAction.ForcedDiscrete

import Mathlib.Topology.ContinuousMap.Compact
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
the translated error.

For ultrametric ring coefficients, `ContinuousMap.exists_finiteQuotient_cocycle_approx_subring`
places the approximants in the fixed subring and preserves a prescribed norm bound when the
approximation radius is at most that bound. This permits multiplication by trace-one weights
and application of the finite trace homotopy.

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

section Ring

open groupCohomology

variable {A E : Type*} [AddCommGroup A] [DistribMulAction G A]
  [ContinuousSMul G (ForcedDiscrete A)] [NormedCommRing E] [IsUltrametricDist E]
  [MulSemiringAction G E] [ContinuousSMul G E]

/-- A continuous cocycle can be approximated by a finite-quotient cochain in the fixed
subring of the coefficient ring. Its norm bound is preserved and its differential is small.
These ring-valued approximants admit the finite trace homotopy. -/
theorem exists_finiteQuotient_cocycle_approx_subring (f : C(G, E))
    (hf : IsCocycle₁ f) {φ : A →+[G] E} (hφ : DenseRange φ) {B δ : ℝ}
    (hδ : 0 < δ) (hδB : δ ≤ B) (hfB : ∀ g, ‖f g‖ ≤ B) :
    ∃ (U : OpenNormalSubgroup G)
      (c : G ⧸ U.toSubgroup → FixedPoints.subring E U.toSubgroup),
      (∀ q, ‖c q‖ ≤ B) ∧ (∀ g, ‖f g - (c (QuotientGroup.mk g) : E)‖ < δ) ∧
      ∀ q r, ‖d1 (G ⧸ U.toSubgroup) (FixedPoints.subring E U.toSubgroup) c (q, r)‖ ≤ δ := by
  obtain ⟨U, a, ha, hda⟩ := f.exists_finiteQuotient_approx_d1 φ hφ hδ
  let Q := G ⧸ U.toSubgroup
  let S := FixedPoints.subring E U.toSubgroup
  let c : Q → S := fun q ↦ ⟨φ (a q), fun n ↦
    (map_smul φ (n : G) (a q : A)).symm.trans (congrArg φ ((a q).property n))⟩
  have hc (q : Q) : (c q : E) = φ (a q) := rfl
  have hn (x : S) : ‖x‖ = ‖(x : E)‖ := rfl
  have hsmul (g : G) (x : S) : ((QuotientGroup.mk g : Q) • x : S).val = g • (x : E) := rfl
  have hA (g : G) (x : FixedPoints.addSubgroup U.toSubgroup A) :
      ((QuotientGroup.mk g : Q) • x : FixedPoints.addSubgroup U.toSubgroup A).val =
        g • (x : A) := U.toSubgroup.fixedPoints_subtype_mk'_smul g x
  have hdef (g h : G) :
      (d1 Q S c (QuotientGroup.mk g, QuotientGroup.mk h) : E) =
        φ (d1 Q (FixedPoints.addSubgroup U.toSubgroup A) a
          (QuotientGroup.mk g, QuotientGroup.mk h)) := by
    simp only [d1_apply, Subring.coe_add, AddSubgroupClass.coe_sub, hsmul, hc,
      AddSubgroup.coe_add, hA, map_add, map_sub, map_smul]
  refine ⟨U, c, ?_, fun g ↦ by simpa only [hc] using ha g, ?_⟩
  · intro q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      have he : ‖φ (a (QuotientGroup.mk g)) - f g‖ ≤ B := by
        rw [norm_sub_rev]
        exact (ha g).le.trans hδB
      simpa only [hn, hc, sub_add_cancel] using
        (IsUltrametricDist.norm_add_le_max (φ (a (QuotientGroup.mk g)) - f g) (f g)).trans
          (max_le he (hfB g))
  · intro q r
    induction q using QuotientGroup.induction_on with
    | _ g =>
      induction r using QuotientGroup.induction_on with
      | _ h =>
        have hz : d1 G E f = 0 := d1_apply_eq_zero_iff.mpr hf
        rw [hn, hdef]
        simpa only [hz, Pi.zero_apply, zero_sub, norm_neg] using (hda g h).le

end Ring

end ContinuousMap
