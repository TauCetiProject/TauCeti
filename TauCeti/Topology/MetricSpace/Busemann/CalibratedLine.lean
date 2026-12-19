/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.Busemann.Basic
public import TauCeti.Topology.MetricSpace.Length.Ray
import TauCeti.Topology.MetricSpace.Length.CompactLimit
import Mathlib.Tactic.Linarith

/-!
# Rays and lines calibrated by Busemann functions

In a proper geodesic space, every point starts a ray on which the Busemann function of a
given ray increases at unit speed. If the two Busemann functions of a line sum to zero at
a point, the corresponding rays through that point form a line oriented by the original one.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §2.1.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Set Metric
open scoped NNReal

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

private theorem isClosed_busemann_eq_add_dist {γ : Ici (0 : ℝ) → X} (hγ : Isometry γ) (x : X) :
    IsClosed {y | busemann γ y = busemann γ x + dist x y} :=
  isClosed_eq (lipschitzWith_busemann hγ).continuous
    (continuous_const.add (continuous_const.dist continuous_id))

private theorem mapsTo_busemann_eq_add_dist {γ : Ici (0 : ℝ) → X} (hγ : Isometry γ)
    {x y : X} {c : ℝ → X} (hc : IsGeodesicSegment c x y)
    (hy : busemann γ y = busemann γ x + dist x y) :
    MapsTo c (Icc 0 1) {z | busemann γ z = busemann γ x + dist x z} := by
  intro t ht
  have hl := busemann_le_busemann_add_dist hγ y (c t)
  have hu := busemann_le_busemann_add_dist hγ (c t) x
  rw [dist_comm y (c t), hc.dist_apply_target ht, hy] at hl
  rw [dist_comm (c t) x, hc.dist_source_apply ht] at hu
  rw [mem_ofPred_eq, hc.dist_source_apply ht]
  linarith

/-- In a proper geodesic space, every point starts a minimizing ray along which the given
ray's Busemann function increases at unit speed. -/
theorem _root_.Isometry.exists_basedRay_busemann_eq_add [ProperSpace X] [IsGeodesicSpace X]
    {γ : Ici (0 : ℝ) → X} (hγ : Isometry γ) (x : X) :
    ∃ η : basedMinimizingRays x, ∀ t : ℝ≥0, busemann γ (η.val t) = busemann γ x + t := by
  let K : Set X := {y | busemann γ y = busemann γ x + dist x y}
  have hK : IsClosed K := isClosed_busemann_eq_add_dist hγ x
  have hnc : ¬ IsCompact K := by
    intro hc
    obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall x
    obtain ⟨y, hy, hcal⟩ := exists_dist_eq_and_busemann_eq_add hγ x
      (r := max r 0 + 1) (by positivity)
    have hyK : y ∈ K := hcal.trans (by rw [hy])
    have hbound := mem_closedBall'.mp (hr hyK)
    linarith [le_max_left r (0 : ℝ)]
  obtain ⟨η, hη, hrange⟩ := hK.exists_isometry_ray_of_not_isCompact hnc (p := x) (by
    intro y hy
    obtain ⟨c, hc⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
    exact ⟨c, hc, mapsTo_busemann_eq_add_dist hγ hc hy⟩)
  refine ⟨⟨η, hη⟩, fun t ↦ ?_⟩
  have ht : busemann γ (η t) = busemann γ x + dist x (η t) := hrange (mem_range_self t)
  rwa [dist_comm x, dist_apply_of_mem_basedMinimizingRays hη t] at ht

private noncomputable def joinRays {x : X} (α β : basedMinimizingRays x) (t : ℝ) : X :=
  if 0 ≤ t then α.val t.toNNReal else β.val (-t).toNNReal

private theorem joinRays_of_nonneg {x : X} (α β : basedMinimizingRays x) {t : ℝ}
    (ht : 0 ≤ t) : joinRays α β t = α.val t.toNNReal :=
  ite_eq_left ht

private theorem joinRays_of_neg {x : X} (α β : basedMinimizingRays x) {t : ℝ}
    (ht : t < 0) : joinRays α β t = β.val (-t).toNNReal :=
  ite_eq_right ht.not_ge

private theorem isometry_glue_of_busemann_eq_add {x : X} {f : X → ℝ} (hf : LipschitzWith 1 f)
    (α β : basedMinimizingRays x)
    (hα : ∀ t : ℝ≥0, f (α.val t) = f x + t)
    (hβ : ∀ t : ℝ≥0, f (β.val t) = f x - t) :
    Isometry (joinRays α β) := by
  have ha := (mem_basedMinimizingRays.mp α.property).2
  have hb := (mem_basedMinimizingRays.mp β.property).2
  have hcross (s t : ℝ≥0) : dist (α.val s) (β.val t) = (s : ℝ) + t := by
    have hlo := hf.le_add_mul (α.val s) (β.val t)
    rw [hα, hβ, NNReal.coe_one, one_mul] at hlo
    have hhi := dist_triangle (α.val s) x (β.val t)
    rw [dist_comm x, dist_apply_of_mem_basedMinimizingRays α.property,
      dist_apply_of_mem_basedMinimizingRays β.property] at hhi
    linarith
  apply Isometry.of_dist_eq
  intro s t
  obtain hs | hs := lt_or_ge s 0 <;> obtain ht | ht := lt_or_ge t 0
  · rw [joinRays_of_neg α β hs, joinRays_of_neg α β ht, hb.dist_eq, NNReal.dist_eq]
    rw [Real.coe_toNNReal _ (neg_nonneg.mpr hs.le), Real.coe_toNNReal _ (neg_nonneg.mpr ht.le)]
    calc
      |(-s) - (-t)| = |-(s - t)| := congrArg abs (by linarith)
      _ = dist s t := by rw [abs_neg, Real.dist_eq]
  · rw [joinRays_of_neg α β hs, joinRays_of_nonneg α β ht, dist_comm (β.val _), hcross]
    rw [Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (neg_nonneg.mpr hs.le)]
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hs.le.trans ht))]
    linarith
  · rw [joinRays_of_nonneg α β hs, joinRays_of_neg α β ht, hcross]
    rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (neg_nonneg.mpr ht.le)]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ht.le.trans hs))]
    linarith
  · rw [joinRays_of_nonneg α β hs, joinRays_of_nonneg α β ht, ha.dist_eq, NNReal.dist_eq]
    rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht, Real.dist_eq]

private theorem busemann_eq_sub_of_calibrated_of_add_le_zero {x : X}
    {γ δ : Ici (0 : ℝ) → X} (hδ : Isometry δ)
    (hsum : ∀ y, busemann γ y + busemann δ y ≤ 0)
    (hx : busemann γ x + busemann δ x = 0) (r : basedMinimizingRays x)
    (hr : ∀ t : ℝ≥0, busemann γ (r.val t) = busemann γ x + t) (t : ℝ≥0) :
    busemann δ (r.val t) = busemann δ x - t := by
  have hlo := busemann_le_busemann_add_dist hδ x (r.val t)
  rw [dist_comm x, dist_apply_of_mem_basedMinimizingRays r.property] at hlo
  have hhi := hsum (r.val t)
  rw [hr] at hhi
  linarith

/-- When the Busemann functions of opposite orientations of a line sum to zero at `x`,
there is a minimizing line through `x` along which they vary with slopes `1` and `-1`.
Only equality at the starting point is assumed. -/
theorem _root_.Isometry.exists_line_busemann_eq_add_of_add_reverse_eq_zero
    [ProperSpace X] [IsGeodesicSpace X]
    {ℓ : ℝ → X} (hℓ : Isometry ℓ) (x : X)
    (hx : busemann (fun t : Ici (0 : ℝ) ↦ ℓ t) x +
      busemann (fun t : Ici (0 : ℝ) ↦ ℓ (-t)) x = 0) :
    ∃ η : ℝ → X, Isometry η ∧ η 0 = x ∧ ∀ t : ℝ,
      busemann (fun s : Ici (0 : ℝ) ↦ ℓ s) (η t) =
        busemann (fun s : Ici (0 : ℝ) ↦ ℓ s) x + t ∧
      busemann (fun s : Ici (0 : ℝ) ↦ ℓ (-s)) (η t) =
        busemann (fun s : Ici (0 : ℝ) ↦ ℓ (-s)) x - t := by
  have hp : Isometry (fun s : Ici (0 : ℝ) ↦ ℓ s) := hℓ.comp isometry_subtypeVal
  have hm : Isometry (fun s : Ici (0 : ℝ) ↦ ℓ (-s)) :=
    (hℓ.comp (LinearIsometryEquiv.neg ℝ).isometry).comp isometry_subtypeVal
  obtain ⟨α, ha⟩ := hp.exists_basedRay_busemann_eq_add x
  obtain ⟨β, hb⟩ := hm.exists_basedRay_busemann_eq_add x
  have hsum := busemann_add_reverse_le_zero hℓ
  have ha' := busemann_eq_sub_of_calibrated_of_add_le_zero hm hsum hx α ha
  have hb' := busemann_eq_sub_of_calibrated_of_add_le_zero hp
    (fun y ↦ by simpa only [add_comm] using hsum y) (by simpa only [add_comm] using hx) β hb
  refine ⟨joinRays α β, isometry_glue_of_busemann_eq_add (lipschitzWith_busemann hp) α β ha hb',
    ?_, ?_⟩
  · simpa only [joinRays_of_nonneg α β le_rfl, Real.toNNReal_zero] using
      (mem_basedMinimizingRays.mp α.property).1
  · intro t
    obtain ht | ht := lt_or_ge t 0
    · rw [joinRays_of_neg α β ht, hb', hb, Real.coe_toNNReal _ (neg_nonneg.mpr ht.le)]
      constructor <;> linarith
    · rw [joinRays_of_nonneg α β ht, ha, ha', Real.coe_toNNReal _ ht]
      exact ⟨rfl, rfl⟩

end TauCeti
