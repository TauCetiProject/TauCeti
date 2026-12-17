/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.Length
public import TauCeti.Topology.MetricSpace.Length.Ray
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.MetricSpace.ProperSpace
import TauCeti.Topology.MetricSpace.Isometry.CompactLimit

/-!
# Compactness limits of geodesics

Compactness constructs a native minimizing segment from curves whose endpoints and
constant-speed distance formulas converge. The approximating curves need not be continuous.
In a proper space, arbitrarily long minimizing segments from a fixed point give a ray.

## References

* D. Burago, Y. Burago and S. Ivanov, *A Course in Metric Geometry*, §7.5.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Set Filter Metric
open scoped NNReal Topology

namespace TauCeti

variable {X : Type*} [MetricSpace X]

/-- A compact target contains a geodesic segment when curves with convergent endpoints have
the limiting constant-speed distance formula. Continuity of the approximating curves is
unnecessary. -/
theorem exists_isGeodesicSegment_of_tendsto_dist [CompactSpace X]
    {ι : Type*} {l : Filter ι} [l.NeBot] {x y : X} (f : ι → ℝ → X)
    (hzero : Tendsto (fun i ↦ f i 0) l (𝓝 x))
    (hone : Tendsto (fun i ↦ f i 1) l (𝓝 y))
    (hdist : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun i ↦ dist (f i s) (f i t)) l (𝓝 (|s - t| * dist x y))) :
    ∃ γ : ℝ → X, IsGeodesicSegment γ x y := by
  by_cases hxy : x = y
  · subst y
    exact ⟨fun _ ↦ x, isGeodesicSegment_const x⟩
  have hd : 0 < dist x y := dist_pos.mpr hxy
  let A := Icc (0 : ℝ) (dist x y)
  have hmem (s : A) : (s : ℝ) / dist x y ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg s.property.left hd.le, (div_le_one hd).mpr s.property.right⟩
  have hlim (s t : A) :
      Tendsto (fun i ↦ dist (f i ((s : ℝ) / dist x y)) (f i ((t : ℝ) / dist x y)))
        l (𝓝 (dist s t)) := by
    convert hdist _ (hmem s) _ (hmem t) using 1
    rw [Subtype.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hd,
      div_mul_cancel₀ _ hd.ne']
  obtain ⟨U, hU, e, he, hpoint⟩ :=
    exists_isometric_ultrafilter_limit (fun i (s : A) ↦ f i ((s : ℝ) / dist x y)) hlim
  have hezero : e ⟨0, by simp [A, hd.le]⟩ = x := by
    apply tendsto_nhds_unique (hpoint ⟨0, by simp [A, hd.le]⟩)
    simpa only [zero_div] using hzero.mono_left hU
  have heone : e ⟨dist x y, by simp [A, hd.le]⟩ = y := by
    apply tendsto_nhds_unique (hpoint ⟨dist x y, by simp [A, hd.le]⟩)
    simpa only [div_self hd.ne'] using hone.mono_left hU
  refine ⟨fun t ↦ IccExtend hd.le e (dist x y * t), ⟨?_, ?_, ?_⟩⟩
  · simpa only [mul_zero, IccExtend_left] using hezero
  · simpa only [mul_one, IccExtend_right] using heone
  · intro s hs t ht
    have hds : dist x y * s ∈ A :=
      ⟨mul_nonneg hd.le hs.left, mul_le_of_le_one_right hd.le hs.right⟩
    have hdt : dist x y * t ∈ A :=
      ⟨mul_nonneg hd.le ht.left, mul_le_of_le_one_right hd.le ht.right⟩
    rw [IccExtend_of_mem _ _ hds, IccExtend_of_mem _ _ hdt, he.dist_eq,
      Subtype.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hd, mul_comm]


/-- A closed noncompact subset of a proper space that contains a minimizing segment
from a fixed point to each of its points contains a based minimizing ray. -/
theorem _root_.IsClosed.exists_isometry_ray_of_not_isCompact {Y : Type*}
    [PseudoMetricSpace Y] [ProperSpace Y] {K : Set Y}
    (hK : IsClosed K) (hnc : ¬ IsCompact K) {p : Y}
    (hsegments : ∀ q ∈ K, ∃ c : ℝ → Y, IsGeodesicSegment c p q ∧ MapsTo c (Icc 0 1) K) :
    ∃ γ : ℝ≥0 → Y, γ ∈ basedMinimizingRays p ∧ range γ ⊆ K := by
  choose q hqK hq using fun k : ℕ ↦ hK.exists_le_dist_of_not_isCompact hnc p (k + 1)
  choose c hc hmem using fun k ↦ hsegments (q k) (hqK k)
  let d (k : ℕ) := dist p (q k)
  have hd (k : ℕ) : 0 < d k :=
    (show (0 : ℝ) < (k : ℝ) + 1 by positivity).trans_le (hq k)
  -- Extend each segment at unit speed up to its endpoint and hold it there afterwards.
  let f (k : ℕ) (t : ℝ≥0) := c k (min (t : ℝ) (d k) / d k)
  have hclamp (k : ℕ) (t : ℝ≥0) : min (t : ℝ) (d k) ∈ Icc 0 (d k) :=
    ⟨le_min t.coe_nonneg (hd k).le, min_le_right _ _⟩
  have hdist (k : ℕ) (s t : ℝ≥0) :
      dist (f k s) (f k t) = |min (s : ℝ) (d k) - min (t : ℝ) (d k)| :=
    (hc k).dist_apply_div (hclamp k s) (hclamp k t)
  have hf (k : ℕ) : LipschitzWith 1 (f k) := by
    apply LipschitzWith.mk_one
    intro s t
    rw [hdist, NNReal.dist_eq]
    simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg ((s : ℝ) - (t : ℝ)))] using
      abs_min_sub_min_le_max (s : ℝ) (d k) (t : ℝ) (d k)
  have hzero (k : ℕ) : f k 0 = p := by
    simp [f, min_eq_left (hd k).le, (hc k).source]
  obtain ⟨φ, hφ, γ, hγ0, hγ⟩ := exists_strictMono_tendsto_of_lipschitzWith_one hf hzero
  -- At each fixed time the segments eventually reach that time without clamping.
  have hlong (t : ℝ≥0) : ∀ᶠ n in atTop, (t : ℝ) ≤ d (φ n) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hindex : (N : ℝ) ≤ φ n := by exact_mod_cast hn.trans (hφ.id_le n)
    have hdist := hq (φ n)
    linarith
  refine ⟨γ, mem_basedMinimizingRays.2 ⟨hγ0, Isometry.of_dist_eq fun s t ↦ ?_⟩, ?_⟩
  · apply tendsto_nhds_unique ((hγ s).dist (hγ t))
    apply tendsto_const_nhds.congr'
    filter_upwards [hlong s, hlong t] with n hs ht
    rw [hdist, min_eq_left hs, min_eq_left ht, NNReal.dist_eq]
  · rintro _ ⟨t, rfl⟩
    refine hK.mem_of_tendsto (hγ t) (Eventually.of_forall fun n ↦ hmem (φ n) ?_)
    exact ⟨div_nonneg (hclamp (φ n) t).1 (hd _).le,
      (div_le_one (hd _)).2 (hclamp (φ n) t).2⟩

end TauCeti
