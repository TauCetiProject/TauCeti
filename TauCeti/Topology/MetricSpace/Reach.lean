/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Tactic.Module
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Nearest points and the reach of a set

For a subset `K` of a pseudometric space and a point `x`, the nearest points of `K` to `x` are the
points of `K` at distance `Metric.infDist x K` from `x`. The reach of `K` is the supremum, in
`ℝ≥0∞`, of the radii `r` such that every point `x` with `Metric.infDist x K < r` has exactly one
nearest point (H. Federer, *Curvature measures*, Trans. Amer. Math. Soc. 93, 1959, Definition 4.1;
S. Y. Oudot, *Persistence Theory: From Quiver Representations to Data Analysis*, AMS Mathematical
Surveys and Monographs 209, 2015, Chapter 4, p. 72).

## Main definitions

* `TauCeti.nearestPoints K x`: the set of nearest points of `K` to `x`.
* `TauCeti.reach K`: the reach of `K`, in `ℝ≥0∞`.

## Main results

* `TauCeti.mem_nearestPoints_iff_forall_dist_le`: a point of `K` is nearest to `x` if and only if
  no point of `K` is closer to `x`.
* `IsCompact.nearestPoints_nonempty`: a nonempty compact set has a nearest point to every point.
* `TauCeti.existsUnique_mem_nearestPoints_of_lt_reach`: a point at distance less than the reach
  has exactly one nearest point.
* `Set.Nontrivial.reach_le_ofReal_infDist`: a point with two distinct nearest points lies
  at distance at least the reach.
* `TauCeti.reach_empty`, `TauCeti.reach_singleton`: the reach of the empty set of a nonempty space
  is `0`, and the reach of a singleton is `⊤`.
* `TauCeti.isClosed_of_reach_pos`: in a metric space a set of positive reach is closed.
* `TauCeti.continuousOn_of_mem_nearestPoints`: in a proper pseudometric space the nearest-point map
  is continuous on the points at distance less than the reach.
* `TauCeti.infDist_add_smul_sub_le_of_mem_nearestPoints`: in a real normed space the distance to
  `K` decreases at least linearly along the segment from `x` to a nearest point.

The definition of the reach is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Geometry/Reach.lean`.
-/

public section

noncomputable section

open Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*} [PseudoMetricSpace E] {K : Set E} {x y : E}

/-- The nearest points of `K` to `x`: the points of `K` at distance `Metric.infDist x K` from
`x`. -/
def nearestPoints (K : Set E) (x : E) : Set E :=
  {y | y ∈ K ∧ dist x y = infDist x K}

/-- Unfolding `nearestPoints`. -/
theorem nearestPoints_def (K : Set E) (x : E) :
    nearestPoints K x = {y | y ∈ K ∧ dist x y = infDist x K} :=
  (rfl)

/-- A point is nearest to `x` in `K` if and only if it lies in `K` at distance
`Metric.infDist x K` from `x`. -/
@[simp]
theorem mem_nearestPoints_iff : y ∈ nearestPoints K x ↔ y ∈ K ∧ dist x y = infDist x K := by
  rw [nearestPoints_def, mem_ofPred_eq]

/-- The nearest points of `K` lie in `K`. -/
theorem nearestPoints_subset (K : Set E) (x : E) : nearestPoints K x ⊆ K :=
  fun _ hy ↦ (mem_nearestPoints_iff.1 hy).1

/-- A nearest point realizes the extended distance from `x` to `K`. -/
theorem infEDist_eq_ofReal_dist_of_mem_nearestPoints (hy : y ∈ nearestPoints K x) :
    infEDist x K = ENNReal.ofReal (dist x y) := by
  obtain ⟨hyK, hdist⟩ := mem_nearestPoints_iff.1 hy
  exact (infEDist_eq_ofReal_iff ⟨y, hyK⟩ dist_nonneg).2 hdist.symm

/-- A point of `K` is nearest to `x` if and only if no point of `K` is closer to `x`. -/
theorem mem_nearestPoints_iff_forall_dist_le :
    y ∈ nearestPoints K x ↔ y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z := by
  rw [mem_nearestPoints_iff]
  refine and_congr_right fun hy ↦ ⟨fun h z hz ↦ h ▸ infDist_le_dist_of_mem hz, fun h ↦ ?_⟩
  exact le_antisymm (infDist_le_dist_of_mem hy) ((le_infDist ⟨y, hy⟩).2 h) |>.symm

/-- A point of `K` is a nearest point of `K` to itself. -/
theorem self_mem_nearestPoints (hx : x ∈ K) : x ∈ nearestPoints K x :=
  mem_nearestPoints_iff.2 ⟨hx, by rw [dist_self, infDist_zero_of_mem hx]⟩

/-- In a metric space, the only nearest point to a point of `K` is itself. -/
@[simp]
theorem nearestPoints_of_mem {E : Type*} [MetricSpace E] {K : Set E} {x : E} (hx : x ∈ K) :
    nearestPoints K x = {x} := by
  ext y
  simp only [mem_nearestPoints_iff, infDist_zero_of_mem hx, dist_eq_zero, mem_singleton_iff]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ hx, h.symm⟩⟩

/-- The empty set has no nearest points. -/
@[simp]
theorem nearestPoints_empty (x : E) : nearestPoints (∅ : Set E) x = ∅ :=
  subset_empty_iff.1 (nearestPoints_subset ∅ x)

/-- The only nearest point of a singleton is its element. -/
@[simp]
theorem nearestPoints_singleton (a x : E) : nearestPoints {a} x = {a} :=
  Subset.antisymm (nearestPoints_subset {a} x) <| singleton_subset_iff.2 <|
    mem_nearestPoints_iff.2 ⟨mem_singleton a, infDist_singleton.symm⟩

/-- A nonempty compact set has a nearest point to every point. -/
theorem _root_.IsCompact.nearestPoints_nonempty (hK : IsCompact K) (hne : K.Nonempty) (x : E) :
    (nearestPoints K x).Nonempty :=
  let ⟨y, hy, hxy⟩ := hK.exists_infDist_eq_dist hne x
  ⟨y, mem_nearestPoints_iff.2 ⟨hy, hxy.symm⟩⟩

/-- The reach of `K`: the supremum, in `ℝ≥0∞`, of the radii `r` such that every point `x` with
`Metric.infDist x K < r` has exactly one nearest point in `K`. -/
def reach (K : Set E) : ℝ≥0∞ :=
  ⨆ (r : ℝ≥0) (_ : ∀ x, infDist x K < r → ∃! y, y ∈ nearestPoints K x), (r : ℝ≥0∞)

/-- Unfolding `reach`. -/
theorem reach_def (K : Set E) :
    reach K = ⨆ (r : ℝ≥0) (_ : ∀ x, infDist x K < r → ∃! y, y ∈ nearestPoints K x), (r : ℝ≥0∞) :=
  (rfl)

/-- A radius below which nearest points are unique is at most the reach. -/
theorem le_reach {r : ℝ≥0} (h : ∀ x, infDist x K < r → ∃! y, y ∈ nearestPoints K x) :
    (r : ℝ≥0∞) ≤ reach K := by
  rw [reach_def]
  exact le_iSup₂ (f := fun (r : ℝ≥0) _ ↦ (r : ℝ≥0∞)) r h

/-- The reach is at most `c` if and only if every radius below which nearest points are unique is
at most `c`. -/
theorem reach_le_iff {c : ℝ≥0∞} :
    reach K ≤ c ↔
      ∀ r : ℝ≥0, (∀ x, infDist x K < r → ∃! y, y ∈ nearestPoints K x) → (r : ℝ≥0∞) ≤ c := by
  rw [reach_def, iSup₂_le_iff]

/-- A point at distance less than the reach of `K` has exactly one nearest point in `K`. -/
theorem existsUnique_mem_nearestPoints_of_lt_reach (h : ENNReal.ofReal (infDist x K) < reach K) :
    ∃! y, y ∈ nearestPoints K x := by
  rw [reach_def, lt_iSup_iff] at h
  obtain ⟨r, hr⟩ := h
  obtain ⟨hr, hxr⟩ := lt_iSup_iff.1 hr
  exact hr x ((ENNReal.ofReal_lt_coe_iff infDist_nonneg).1 hxr)

/-- A point with two distinct nearest points in `K` lies at distance at least the reach of `K`. -/
theorem _root_.Set.Nontrivial.reach_le_ofReal_infDist (h : (nearestPoints K x).Nontrivial) :
    reach K ≤ ENNReal.ofReal (infDist x K) := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨y, hy, z, hz, hyz⟩ := h
  exact hyz ((existsUnique_mem_nearestPoints_of_lt_reach hlt).unique hy hz)

/-- The reach of the empty subset of a nonempty space is `0`: no point has a nearest point. -/
@[simp]
theorem reach_empty [Nonempty E] : reach (∅ : Set E) = 0 := by
  refine nonpos_iff_eq_zero.1 (reach_le_iff.2 fun r hr ↦ ?_)
  obtain ⟨x⟩ := ‹Nonempty E›
  refine le_of_not_gt fun hpos ↦ ?_
  obtain ⟨y, hy, -⟩ := hr x (by rw [infDist_empty]; exact_mod_cast hpos)
  rw [nearestPoints_empty] at hy
  exact hy

/-- The reach of a singleton is `⊤`. -/
@[simp]
theorem reach_singleton (a : E) : reach ({a} : Set E) = ⊤ :=
  ENNReal.eq_top_of_forall_nnreal_le fun _ ↦ le_reach fun x _ ↦
    ⟨a, by rw [nearestPoints_singleton]; exact mem_singleton a,
      fun y hy ↦ by rwa [nearestPoints_singleton] at hy⟩

/-- **Continuity of the nearest-point map below the reach.** In a proper pseudometric space, a map
`f` sending every point `x` at distance less than the reach of `K` to a nearest point of `K` (which
is then unique) is continuous on the set of these points. -/
theorem continuousOn_of_mem_nearestPoints [ProperSpace E] {f : E → E}
    (hf : ∀ x, ENNReal.ofReal (infDist x K) < reach K → f x ∈ nearestPoints K x) :
    ContinuousOn f {x | ENNReal.ofReal (infDist x K) < reach K} := by
  intro x₀ hx₀
  obtain ⟨_, -, huniq⟩ := existsUnique_mem_nearestPoints_of_lt_reach hx₀
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun g hg ↦ ?_
  have hgr : ∀ᶠ x in (g : Filter E), ENNReal.ofReal (infDist x K) < reach K :=
    hg self_mem_nhdsWithin
  have hgx {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in (g : Filter E), dist x x₀ < ε :=
    hg (nhdsWithin_le_nhds (ball_mem_nhds x₀ hε))
  -- along `g`, the values of `f` stay in the compact set `closedBall x₀ (infDist x₀ K + 2)`
  have hmem : ∀ᶠ x in (g : Filter E), f x ∈ closedBall x₀ (infDist x₀ K + 2) := by
    filter_upwards [hgr, hgx one_pos] with x hx hx1
    obtain ⟨-, hdist⟩ := mem_nearestPoints_iff.1 (hf x hx)
    rw [mem_closedBall]
    have := infDist_le_infDist_add_dist (x := x) (y := x₀) (s := K)
    linarith [dist_triangle (f x) x x₀, dist_comm (f x) x]
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall x₀ _).ultrafilter_le_nhds (g.map f)
    (Filter.le_principal_iff.2 hmem)
  -- the limit `y` of `f` along `g` realizes the distance from `x₀` to `K`
  have hxy : dist x₀ y ≤ infDist x₀ K := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hfy : ∀ᶠ x in (g : Filter E), dist (f x) y < ε / 3 :=
      hy (ball_mem_nhds y (by positivity))
    obtain ⟨x, ⟨hx, hxd⟩, hxy⟩ :=
      ((hgr.and (hgx (by positivity : 0 < ε / 3))).and hfy).exists
    obtain ⟨-, hdist⟩ := mem_nearestPoints_iff.1 (hf x hx)
    have := infDist_le_infDist_add_dist (x := x) (y := x₀) (s := K)
    linarith [dist_triangle x₀ x y, dist_triangle x (f x) y, dist_comm x x₀]
  -- `y` is in the closure of `K`, so it is at distance `0` from a point of `K`, which is `f x₀`
  have hyK : y ∈ closure K := mem_closure_of_tendsto hy
    (hgr.mono fun x hx ↦ nearestPoints_subset K x (hf x hx))
  have h0 : infDist y K = 0 :=
    (mem_closure_iff_infDist_zero (closure_nonempty_iff.1 ⟨y, hyK⟩)).1 hyK
  obtain ⟨z, hz, -⟩ := existsUnique_mem_nearestPoints_of_lt_reach (x := y)
    (by rw [h0, ENNReal.ofReal_zero]; exact bot_le.trans_lt hx₀)
  obtain ⟨hzK, hyz⟩ := mem_nearestPoints_iff.1 hz
  rw [h0] at hyz
  have hz' : z = f x₀ := (huniq z (mem_nearestPoints_iff.2 ⟨hzK, le_antisymm
    (by linarith [dist_triangle x₀ y z]) (infDist_le_dist_of_mem hzK)⟩)).trans
      (huniq _ (hf x₀ hx₀)).symm
  rwa [(Metric.inseparable_iff.2 hyz).nhds_eq, hz'] at hy

section MetricSpace

variable {E : Type*} [MetricSpace E] {K : Set E}

/-- In a metric space a set of positive reach is closed. -/
theorem isClosed_of_reach_pos (h : 0 < reach K) : IsClosed K := by
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  have h0 : infDist z K = 0 := (mem_closure_iff_infDist_zero (closure_nonempty_iff.1 ⟨z, hz⟩)).1 hz
  obtain ⟨y, hy, -⟩ := existsUnique_mem_nearestPoints_of_lt_reach (x := z)
    (by rwa [h0, ENNReal.ofReal_zero])
  obtain ⟨hyK, hzy⟩ := mem_nearestPoints_iff.1 hy
  rw [h0, dist_eq_zero] at hzy
  exact hzy ▸ hyK

end MetricSpace

section NormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {x y : E}

/-- In a real normed space, for `t ≤ 1`, moving from `x` by `t • (y - x)` towards a nearest point
`y` of `K` multiplies the distance to `K` by at most `1 - t`. -/
theorem infDist_add_smul_sub_le_of_mem_nearestPoints (hy : y ∈ nearestPoints K x) {t : ℝ}
    (ht : t ≤ 1) : infDist (x + t • (y - x)) K ≤ (1 - t) * infDist x K := by
  obtain ⟨hyK, hxy⟩ := mem_nearestPoints_iff.1 hy
  calc infDist (x + t • (y - x)) K ≤ dist (x + t • (y - x)) y := infDist_le_dist_of_mem hyK
    _ = (1 - t) * infDist x K := by
      rw [dist_eq_norm, show x + t • (y - x) - y = (1 - t) • (x - y) by module, norm_smul,
        Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hxy]

end NormedSpace

end TauCeti
