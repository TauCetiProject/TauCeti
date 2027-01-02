/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Otis Chodosh
-/
module

public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Length spaces and geodesic spaces

A metric space is a *length space* when the distance between two points is the infimum of the
lengths of the continuous curves joining them, and a *geodesic space* when that infimum is
realised by a curve on `[0, 1]` whose distance function is the affine one, `dist (γ s) (γ t) =
|s - t| * dist x y`. This file sets up both notions, together with the length of a curve that
they are phrased in terms of, and proves that a geodesic space is a length space.

## The length of a curve

The length of a curve `γ : ℝ → X` over a parameter interval `[a, b]` is the supremum of the sums
`∑ i, edist (γ (u (i + 1))) (γ (u i))` over finite increasing families `u` in `[a, b]`. This is
exactly Mathlib's total variation `eVariationOn γ (Set.Icc a b)`, which this file uses directly.
Two conventions are inherited deliberately:

* curves are functions on all of `ℝ`, read on a parameter interval, rather than functions on a
  subtype. This is the convention of `Manifold.pathELength I γ a b`, the Riemannian length to be
  compared against, and it avoids subtype juggling in the API;
* the value is an extended nonnegative real, since a continuous curve can have infinite length.

Mathlib's bundled `Path x y` is bridged to this convention in both directions, by
`TauCeti.IsCurveJoining.joined` and `TauCeti.isCurveJoining_extend`.

## Continuity is load-bearing

The infimum defining a length space must range over *continuous* curves. Dropping continuity makes
every metric space a length space: the two-valued curve which is `x` on `[0, 1)` and `y` at `1`
already has length `edist x y`, by `eVariationOn.edist_le`.

## Main definitions

* `TauCeti.IsCurveJoining γ x y` — `γ` is continuous on `[0, 1]` and runs from `x` to `y` there.
* `TauCeti.IsGeodesicSegment γ x y` — `γ` parametrises a shortest curve from `x` to `y`
  proportionally to arclength on `[0, 1]`.
* `TauCeti.IsLengthSpace X` — the distance is the infimum of the lengths of the joining curves.
* `TauCeti.IsGeodesicSpace X` — any two points are joined by a geodesic segment.

## Main results

* `TauCeti.exists_isCurveJoining_of_continuousOn` shows that the parameter interval `[0, 1]` is no
  loss of generality.
* `TauCeti.IsGeodesicSegment.eVariationOn_eq_edist` — a geodesic segment realises the distance
  between any two of its points, and in particular between its endpoints.
* `TauCeti.IsGeodesicSpace.toIsLengthSpace` — a geodesic space is a length space; there the
  infimum is attained, by `TauCeti.IsGeodesicSpace.exists_eVariationOn_eq`.
* `TauCeti.IsLengthSpace.pathConnectedSpace` — a nonempty length space with finite distances is
  path connected.
* `TauCeti.IsLengthSpace.isPathConnected_eball` and `TauCeti.IsLengthSpace.isPathConnected_ball`
  give path connectedness of balls of positive radius in a length space.
* `TauCeti.IsLengthSpace.locallyPathConnectedSpace` — a length space is locally path connected.
* `TauCeti.IsLengthSpace.isPreconnected_eball` — open balls in an extended-metric length space
  are preconnected; `TauCeti.IsLengthSpace.isPreconnected_ball` is the metric version.
* `TauCeti.instIsGeodesicSpace` — a real seminormed space is a geodesic space: the affine segment
  between two points is a geodesic segment joining them (`TauCeti.isGeodesicSegment_lineMap`).
* `TauCeti.IsGeodesicSegment.eq_lineMap` — in a strictly convex real normed torsor the affine
  segment is the only geodesic segment, so geodesic segments are unique in every metric space that
  embeds isometrically in one (`TauCeti.IsGeodesicSegment.eqOn_of_isometry`).
-/

public section

namespace TauCeti

open Set

open scoped ENNReal

/-! ### Curves joining two points -/

section IsCurveJoining

variable {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {x y : X}

/-- `IsCurveJoining γ x y` says that the curve `γ`, read on the parameter interval `[0, 1]`, is
continuous and runs from `x` to `y`. -/
structure IsCurveJoining (γ : ℝ → X) (x y : X) : Prop where
  /-- A joining curve is continuous on its parameter interval. -/
  continuousOn : ContinuousOn γ (Icc 0 1)
  /-- A joining curve starts at `x`. -/
  source : γ 0 = x
  /-- A joining curve ends at `y`. -/
  target : γ 1 = y

/-- The extension to `ℝ` of a bundled path is a joining curve. -/
theorem isCurveJoining_extend (γ : Path x y) : IsCurveJoining γ.extend x y where
  continuousOn := γ.continuous_extend.continuousOn
  source := γ.extend_zero
  target := γ.extend_one

/-- A joining curve restricts to a bundled path, so it witnesses `Joined`. -/
theorem IsCurveJoining.joined (h : IsCurveJoining γ x y) : Joined x y :=
  ⟨{ toFun := (Icc (0 : ℝ) 1).domRestrict γ
     continuous_toFun := h.continuousOn.domRestrict
     source' := h.source
     target' := h.target }⟩

variable [WeakPseudoEMetricSpace X]

/-- A joining curve is at least as long as the distance between the points it joins. -/
theorem IsCurveJoining.edist_le (h : IsCurveJoining γ x y) :
    edist x y ≤ eVariationOn γ (Icc 0 1) := by
  simpa only [h.source, h.target] using
    eVariationOn.edist_le γ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-- One half of the length-space condition holds in any space: no curve joining `x` to `y` is
shorter than `edist x y`. -/
theorem edist_le_iInf_eVariationOn (x y : X) :
    edist x y ≤ ⨅ (γ : ℝ → X) (_ : IsCurveJoining γ x y), eVariationOn γ (Icc 0 1) :=
  le_iInf₂ fun _ h => h.edist_le

/-- A continuous curve joining `x` to `y` on an arbitrary parameter interval can be renormalised
to `[0, 1]` without changing its length. This is how curves produced on other parameter intervals
enter the length-space condition below. The affine reparametrisation by
`AffineMap.lineMap a b` follows Mathlib's proof of `Manifold.riemannianEDist_le_pathELength`. -/
theorem exists_isCurveJoining_of_continuousOn {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (ha : γ a = x) (hb : γ b = y) :
    ∃ γ' : ℝ → X, IsCurveJoining γ' x y ∧
      eVariationOn γ' (Icc 0 1) = eVariationOn γ (Icc a b) := by
  -- The affine parametrisation of `[a, b]` by `[0, 1]` maps `[0, 1]` onto `[a, b]`.
  have himage : AffineMap.lineMap a b '' Icc (0 : ℝ) 1 = Icc a b := by
    rw [← segment_eq_image_lineMap, segment_eq_Icc hab]
  refine ⟨γ ∘ AffineMap.lineMap a b, ⟨hγ.comp AffineMap.lineMap_continuous.continuousOn
    (mapsTo_iff_image_subset.2 himage.subset), by simpa using ha, by simpa using hb⟩, ?_⟩
  rw [eVariationOn.comp_eq_of_monotoneOn γ _
    ((AffineMap.lineMap_mono (k := ℝ) hab).monotoneOn (Icc 0 1)), himage]

end IsCurveJoining

/-! ### Length spaces -/

section IsLengthSpace

variable {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {x y : X}

/-- A *length space* is a space in which the distance between two points is the infimum of the
lengths of the continuous curves joining them. -/
class IsLengthSpace (X : Type*) [PseudoEMetricSpace X] : Prop where
  /-- The distance between two points is the infimum of the lengths of the curves joining them. -/
  edist_eq_iInf (x y : X) :
    edist x y = ⨅ (γ : ℝ → X) (_ : IsCurveJoining γ x y), eVariationOn γ (Icc 0 1)

/-- To check that a space is a length space it suffices to produce, for every pair of points and
every bound strictly above their distance, a joining curve shorter than that bound. -/
theorem IsLengthSpace.of_exists_eVariationOn_lt
    (h : ∀ (x y : X) (c : ℝ≥0∞), edist x y < c →
      ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ eVariationOn γ (Icc 0 1) < c) :
    IsLengthSpace X where
  edist_eq_iInf x y := (edist_le_iInf_eVariationOn x y).antisymm <| le_of_forall_gt fun c hc => by
    obtain ⟨γ, hγ, hlt⟩ := h x y c hc
    exact (iInf₂_le γ hγ).trans_lt hlt

/-- In a length space, joining curves of length arbitrarily close to the distance exist. -/
theorem IsLengthSpace.exists_eVariationOn_lt [IsLengthSpace X] {c : ℝ≥0∞}
    (hc : edist x y < c) :
    ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ eVariationOn γ (Icc 0 1) < c := by
  simpa only [IsLengthSpace.edist_eq_iInf x y, iInf_lt_iff, exists_prop] using hc

/-- Any two points at finite distance in a length space are joined by a continuous curve. -/
theorem IsLengthSpace.joined_of_edist_ne_top [IsLengthSpace X] (h : edist x y ≠ ⊤) :
    Joined x y := by
  obtain ⟨γ, hγ, -⟩ := IsLengthSpace.exists_eVariationOn_lt h.lt_top
  exact hγ.joined

/-- A nonempty length space with finite distances is path connected. This is not an instance:
`PathConnectedSpace` is a goal about a bare topological space, and searching a metric structure
and a length-space structure on every such goal is not worth it. -/
theorem IsLengthSpace.pathConnectedSpace {X : Type*} [PseudoMetricSpace X] [IsLengthSpace X]
    [Nonempty X] : PathConnectedSpace X :=
  ⟨‹Nonempty X›, fun x y => IsLengthSpace.joined_of_edist_ne_top (edist_ne_top x y)⟩

/-- The metric form of `TauCeti.IsLengthSpace.exists_eVariationOn_lt`. -/
theorem IsLengthSpace.exists_eVariationOn_lt_ofReal {X : Type*} [PseudoMetricSpace X]
    [IsLengthSpace X] {x y : X} {r : ℝ} (hr : dist x y < r) :
    ∃ γ : ℝ → X, IsCurveJoining γ x y ∧
      eVariationOn γ (Icc 0 1) < ENNReal.ofReal r := by
  refine IsLengthSpace.exists_eVariationOn_lt ?_
  rw [edist_dist]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.2 hr

/-- In a length space, points of the open ball of radius `r + ε` have distance less than
`ε` from some point of the closed ball of radius `r`. -/
theorem IsLengthSpace.exists_mem_closedBall_dist_lt {X : Type*} [PseudoMetricSpace X]
    [IsLengthSpace X] {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) {x y : X}
    (hy : dist y x < r + ε) : ∃ z ∈ Metric.closedBall x r, dist z y < ε := by
  by_cases h : dist y x ≤ r
  · exact ⟨y, Metric.mem_closedBall.mpr h, (dist_self y).trans_lt hε⟩
  obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt_ofReal
    (x := x) (y := y) ((dist_comm x y).trans_lt hy)
  have hcont : ContinuousOn (fun t ↦ dist (γ t) x) (Icc 0 1) :=
    continuous_dist.comp_continuousOn (hγ.continuousOn.prodMk continuousOn_const)
  have hmem : r ∈ Icc (dist (γ 0) x) (dist (γ 1) x) := by
    rw [hγ.source, hγ.target, dist_self]
    exact ⟨hr, le_of_not_ge h⟩
  obtain ⟨t, ht, htx⟩ : ∃ t ∈ Icc (0 : ℝ) 1, dist (γ t) x = r :=
    intermediate_value_Icc zero_le_one hcont hmem
  refine ⟨γ t, Metric.mem_closedBall.mpr htx.le, ?_⟩
  have hleft := eVariationOn.edist_le γ (right_mem_Icc.mpr ht.1) (left_mem_Icc.mpr ht.1)
  rw [hγ.source, edist_dist, htx] at hleft
  have hright := eVariationOn.edist_le γ (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2)
  rw [hγ.target, edist_dist] at hright
  have hsum := (add_le_add hleft hright).trans (eVariationOn.add_le_union γ
    (fun _ ha _ hb ↦ (mem_Icc.mp ha).2.trans (mem_Icc.mp hb).1))
  rw [Icc_union_Icc_eq_Icc ht.1 ht.2, ← ENNReal.ofReal_add hr dist_nonneg] at hsum
  exact (add_lt_add_iff_left r).mp <|
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg hr dist_nonneg)).mp (hsum.trans_lt hlen)

/-- In a length space, every open extended-metric ball of positive radius is path connected. -/
theorem IsLengthSpace.isPathConnected_eball [IsLengthSpace X] (p : X) {r : ℝ≥0∞}
    (hr : 0 < r) : IsPathConnected (Metric.eball p r) := by
  refine ⟨p, Metric.mem_eball_self hr, fun {y} hy => ?_⟩
  obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt
    (x := p) (y := y) (by simpa only [Metric.mem_eball, edist_comm] using hy)
  refine JoinedIn.ofLine hγ.continuousOn hγ.source hγ.target ?_
  rintro _ ⟨t, ht, rfl⟩
  have hdist := (eVariationOn.edist_le γ ht (left_mem_Icc.2 zero_le_one)).trans_lt hlen
  rwa [hγ.source] at hdist

/-- Every open ball of positive radius in a length space is path connected. -/
theorem IsLengthSpace.isPathConnected_ball {X : Type*} [PseudoMetricSpace X] [IsLengthSpace X]
    (p : X) {r : ℝ} (hr : 0 < r) : IsPathConnected (Metric.ball p r) := by
  simpa only [Metric.eball_ofReal] using
    IsLengthSpace.isPathConnected_eball p (ENNReal.ofReal_pos.mpr hr)

/-- A length space is locally path connected. -/
theorem IsLengthSpace.locallyPathConnectedSpace [IsLengthSpace X] :
    LocallyPathConnectedSpace X :=
  LocallyPathConnectedSpace.of_bases (fun _ => Metric.nhds_basis_eball) fun p _ hr =>
    IsLengthSpace.isPathConnected_eball p hr

/-- Every open extended-metric ball in a length space is preconnected, including empty balls. -/
theorem IsLengthSpace.isPreconnected_eball [IsLengthSpace X] (p : X) (r : ℝ≥0∞) :
    IsPreconnected (Metric.eball p r) := by
  rcases eq_zero_or_pos r with rfl | hr
  · rw [Metric.eball_zero]
    exact isPreconnected_empty
  exact (IsLengthSpace.isPathConnected_eball p hr).isConnected.isPreconnected

/-- Every open ball in a length space is preconnected, including empty balls. -/
theorem IsLengthSpace.isPreconnected_ball {X : Type*} [PseudoMetricSpace X] [IsLengthSpace X]
    (p : X) (r : ℝ) : IsPreconnected (Metric.ball p r) := by
  simpa only [Metric.eball_ofReal] using IsLengthSpace.isPreconnected_eball p (ENNReal.ofReal r)

end IsLengthSpace

/-! ### Geodesic segments and geodesic spaces -/

section Geodesic

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {x y : X}

/-- `IsGeodesicSegment γ x y` says that the curve `γ`, read on the parameter interval `[0, 1]`,
runs from `x` to `y` with `dist (γ s) (γ t) = |s - t| * dist x y`: it is a shortest curve from `x`
to `y`, parametrised proportionally to arclength. -/
structure IsGeodesicSegment (γ : ℝ → X) (x y : X) : Prop where
  /-- A geodesic segment starts at `x`. -/
  source : γ 0 = x
  /-- A geodesic segment ends at `y`. -/
  target : γ 1 = y
  /-- A geodesic segment is affinely parametrised by arclength. -/
  dist_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y

/-- A geodesic segment is Lipschitz on its parameter interval, with constant `dist x y`. -/
theorem IsGeodesicSegment.lipschitzOnWith (h : IsGeodesicSegment γ x y) :
    LipschitzOnWith (dist x y).toNNReal γ (Icc 0 1) :=
  LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
    rw [h.dist_eq s hs t ht, Real.coe_toNNReal _ dist_nonneg, Real.dist_eq, mul_comm]

/-- The point at time `t` of a geodesic segment from `x` to `y` is at distance `t * dist x y`
from `x`. -/
theorem IsGeodesicSegment.dist_source_apply (h : IsGeodesicSegment γ x y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist x (γ t) = t * dist x y := by
  have := h.dist_eq 0 (left_mem_Icc.2 zero_le_one) t ht
  rwa [h.source, zero_sub, abs_neg, abs_of_nonneg ht.1] at this

/-- Dividing the parameters of a geodesic segment by the positive distance between its
endpoints parametrizes it by unit speed on the interval from zero to that distance. When
the endpoint distance is zero, the interval consists only of zero. -/
theorem IsGeodesicSegment.dist_apply_div (h : IsGeodesicSegment γ x y)
    {s t : ℝ} (hs : s ∈ Icc 0 (dist x y)) (ht : t ∈ Icc 0 (dist x y)) :
    dist (γ (s / dist x y)) (γ (t / dist x y)) = |s - t| := by
  have hd : 0 ≤ dist x y := dist_nonneg
  rcases hd.eq_or_lt with hd | hd
  · have hs₀ : s = 0 := le_antisymm (hs.2.trans hd.ge) hs.1
    have ht₀ : t = 0 := le_antisymm (ht.2.trans hd.ge) ht.1
    simp [hs₀, ht₀]
  · have hmem (u : ℝ) (hu : u ∈ Icc 0 (dist x y)) : u / dist x y ∈ Icc 0 1 :=
      ⟨div_nonneg hu.1 hd.le, (div_le_one hd).2 hu.2⟩
    rw [h.dist_eq _ (hmem s hs) _ (hmem t ht)]
    simp [← sub_div, abs_div, abs_of_pos hd, hd.ne']

/-- The extended distance from the source along a geodesic segment. -/
theorem IsGeodesicSegment.edist_source_apply (h : IsGeodesicSegment γ x y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : edist x (γ t) = ENNReal.ofReal (t * dist x y) := by
  rw [edist_dist, h.dist_source_apply ht]

/-- The point at time `t` of a geodesic segment from `x` to `y` is at distance
`(1 - t) * dist x y` from `y`. -/
theorem IsGeodesicSegment.dist_apply_target (h : IsGeodesicSegment γ x y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (γ t) y = (1 - t) * dist x y := by
  have := h.dist_eq t ht 1 (right_mem_Icc.2 zero_le_one)
  rwa [h.target, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at this

/-- The points of a geodesic segment from `x` to `y` lie between `x` and `y`. -/
theorem IsGeodesicSegment.dist_add_dist_eq (h : IsGeodesicSegment γ x y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist x (γ t) + dist (γ t) y = dist x y := by
  rw [h.dist_source_apply ht, h.dist_apply_target ht]
  ring

open Filter Topology in
/-- A geodesic segment between two points at positive distance leaves its source immediately: as
`t → 0⁺`, its point at time `t` tends to `x` without being `x`. -/
theorem IsGeodesicSegment.tendsto_nhdsGT_zero (h : IsGeodesicSegment γ x y)
    (hxy : 0 < dist x y) : Tendsto γ (𝓝[>] 0) (𝓝[≠] x) := by
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_dist_tendsto_zero.2 ?_, ?_⟩
  · have h0 : Tendsto (fun t : ℝ ↦ t * dist x y) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [hmem] with t ht
    rw [dist_comm (γ t) x, h.dist_source_apply ⟨ht.1.le, ht.2.le⟩]
  · filter_upwards [hmem] with t ht (hγt : γ t = x)
    have := h.dist_source_apply ⟨ht.1.le, ht.2.le⟩
    rw [hγt, dist_self] at this
    exact (mul_pos ht.1 hxy).ne' this.symm

/-- A geodesic segment is continuous on its parameter interval. -/
theorem IsGeodesicSegment.continuousOn (h : IsGeodesicSegment γ x y) :
    ContinuousOn γ (Icc 0 1) :=
  h.lipschitzOnWith.continuousOn

/-- A geodesic segment is a joining curve. -/
theorem IsGeodesicSegment.isCurveJoining (h : IsGeodesicSegment γ x y) : IsCurveJoining γ x y where
  continuousOn := h.continuousOn
  source := h.source
  target := h.target

/-- The constant curve is a geodesic segment from a point to itself. -/
theorem isGeodesicSegment_const (x : X) : IsGeodesicSegment (fun _ : ℝ => x) x x where
  source := rfl
  target := rfl
  dist_eq _ _ _ _ := by simp

/-- Running a geodesic segment backwards gives a geodesic segment between the same points. -/
theorem IsGeodesicSegment.reverse (h : IsGeodesicSegment γ x y) :
    IsGeodesicSegment (fun t => γ (1 - t)) y x where
  source := by simpa using h.target
  target := by simpa using h.source
  dist_eq s hs t ht := by
    rw [h.dist_eq _ (Icc.one_sub_mem hs) _ (Icc.one_sub_mem ht), dist_comm y x,
      sub_sub_sub_cancel_left, abs_sub_comm]

/-- The piece of a geodesic segment between the times `a` and `b`, reparametrised over `[0, 1]`, is
a geodesic segment from `γ a` to `γ b`. -/
theorem IsGeodesicSegment.comp_lineMap (h : IsGeodesicSegment γ x y) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IsGeodesicSegment (fun t => γ (AffineMap.lineMap a b t)) (γ a) (γ b) where
  source := by rw [AffineMap.lineMap_apply_zero]
  target := by rw [AffineMap.lineMap_apply_one]
  dist_eq s hs t ht := by
    have hmem := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).mapsTo_lineMap ha hb
    rw [h.dist_eq _ (hmem hs) _ (hmem ht), h.dist_eq a ha b hb, ← Real.dist_eq,
      dist_lineMap_lineMap, Real.dist_eq, Real.dist_eq, mul_assoc]

/-- The point of a geodesic segment at the midpoint of two times `s` and `t` is at distance
`dist (γ s) (γ t) / 2` from `γ s`. -/
theorem IsGeodesicSegment.dist_apply_apply_midpoint (h : IsGeodesicSegment γ x y) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ s) (γ (midpoint ℝ s t)) = dist (γ s) (γ t) / 2 := by
  rw [h.dist_eq s hs _ ((convex_Icc 0 1).midpoint_mem hs ht), h.dist_eq s hs t ht,
    ← Real.dist_eq, dist_left_midpoint, Real.norm_two, Real.dist_eq]
  ring

/-- The point of a geodesic segment at the midpoint of two times `s` and `t` is at distance
`dist (γ s) (γ t) / 2` from `γ t`. -/
theorem IsGeodesicSegment.dist_apply_midpoint_apply (h : IsGeodesicSegment γ x y) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ (midpoint ℝ s t)) (γ t) = dist (γ s) (γ t) / 2 := by
  rw [dist_comm, midpoint_comm, h.dist_apply_apply_midpoint ht hs, dist_comm]

/-- An isometry maps a geodesic segment from `x` to `y` to a geodesic segment from `f x` to
`f y`. -/
theorem IsGeodesicSegment.comp_isometry {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (h : IsGeodesicSegment γ x y) (hf : Isometry f) : IsGeodesicSegment (f ∘ γ) (f x) (f y) where
  source := by rw [Function.comp_apply, h.source]
  target := by rw [Function.comp_apply, h.target]
  dist_eq s hs t ht := by
    simp only [Function.comp_apply, hf.dist_eq]
    exact h.dist_eq s hs t ht

/-- Being a geodesic segment depends only on the values of the curve on `[0, 1]`. -/
theorem IsGeodesicSegment.congr {γ' : ℝ → X} (h : IsGeodesicSegment γ x y)
    (h' : EqOn γ' γ (Icc 0 1)) : IsGeodesicSegment γ' x y where
  source := by rw [h' (left_mem_Icc.2 zero_le_one), h.source]
  target := by rw [h' (right_mem_Icc.2 zero_le_one), h.target]
  dist_eq s hs t ht := by rw [h' hs, h' ht, h.dist_eq s hs t ht]

/-- A curve from `x` to `y` whose pieces obey the affine bound
`dist (γ s) (γ t) ≤ (t - s) * dist x y` for `0 ≤ s ≤ t ≤ 1` is a geodesic segment: the triangle
inequality along `0 ≤ s ≤ t ≤ 1` turns each bound into an equality. -/
theorem isGeodesicSegment_of_dist_le (h0 : γ 0 = x) (h1 : γ 1 = y)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      dist (γ s) (γ t) ≤ (t - s) * dist x y) :
    IsGeodesicSegment γ x y where
  source := h0
  target := h1
  dist_eq s hs t ht := by
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]
      exact this t ht s hs (le_of_not_ge hst)
    have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have htri : dist x y ≤ dist (γ 0) (γ s) + dist (γ s) (γ t) + dist (γ t) (γ 1) := by
      rw [← h0, ← h1]
      exact dist_triangle4 _ _ _ _
    have h0s := h 0 h0I s hs hs.1
    have ht1 := h t ht 1 h1I ht.2
    have hst' := h s hs t ht hst
    rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub]
    linarith

/-- No piece of a geodesic segment is longer than the affine bound its parametrisation predicts.
The reverse inequality is `eVariationOn.edist_le`, so the two together identify the length of
every piece. -/
theorem IsGeodesicSegment.eVariationOn_le (h : IsGeodesicSegment γ x y) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    eVariationOn γ (Icc a b) ≤ ENNReal.ofReal ((b - a) * dist x y) := by
  have hmaps : MapsTo id (Icc a b) (Icc (0 : ℝ) 1) := fun _ ht => Icc_subset_Icc ha.1 hb.2 ht
  have h' := h.lipschitzOnWith.comp_eVariationOn_le hmaps
  rw [eVariationOn_id_Icc, ENNReal.ofNNReal_toNNReal] at h'
  rw [ENNReal.ofReal_mul' dist_nonneg, mul_comm]
  simpa using h'

/-- A geodesic segment realises the distance between any two of its points. -/
theorem IsGeodesicSegment.eVariationOn_eq_edist (h : IsGeodesicSegment γ x y) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    eVariationOn γ (Icc a b) = edist (γ a) (γ b) := by
  refine le_antisymm ?_
    (eVariationOn.edist_le γ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab))
  rw [edist_dist, h.dist_eq a ha b hb, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
  exact h.eVariationOn_le ha hb

/-- A geodesic segment from `x` to `y` has length `edist x y`. -/
theorem IsGeodesicSegment.eVariationOn_eq (h : IsGeodesicSegment γ x y) :
    eVariationOn γ (Icc 0 1) = edist x y := by
  rw [h.eVariationOn_eq_edist (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_le_one, h.source, h.target]

/-- A *geodesic space* is a space in which any two points are joined by a geodesic segment. -/
class IsGeodesicSpace (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Any two points are joined by a geodesic segment. -/
  exists_isGeodesicSegment (x y : X) : ∃ γ : ℝ → X, IsGeodesicSegment γ x y

/-- A geodesic space has an intermediate point at any prescribed distance between
zero and the distance between the endpoints. -/
theorem IsGeodesicSpace.exists_dist_eq_dist_sub [IsGeodesicSpace X] {r : ℝ}
    (hr : 0 ≤ r) (hd : r ≤ dist x y) :
    ∃ z : X, dist x z = r ∧ dist z y = dist x y - r := by
  rcases hr.eq_or_lt with rfl | hr
  · exact ⟨x, dist_self x, (sub_zero _).symm⟩
  obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  have hpos : 0 < dist x y := hr.trans_le hd
  let t := r / dist x y
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr.le hpos.le, (div_le_one hpos).2 hd⟩
  exact ⟨σ t, by rw [hσ.dist_source_apply ht, div_mul_cancel₀ _ hpos.ne'],
    by rw [hσ.dist_apply_target ht, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']⟩

/-- In a geodesic space the infimum defining the length-space condition is attained. -/
theorem IsGeodesicSpace.exists_eVariationOn_eq [IsGeodesicSpace X] (x y : X) :
    ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ eVariationOn γ (Icc 0 1) = edist x y := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  exact ⟨γ, hγ.isCurveJoining, hγ.eVariationOn_eq⟩

/-- A space isometric to a geodesic space is a geodesic space. -/
theorem IsGeodesicSpace.of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y] [IsGeodesicSpace X]
    (e : X ≃ᵢ Y) : IsGeodesicSpace Y where
  exists_isGeodesicSegment x y := by
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (e.symm x) (e.symm y)
    exact ⟨e ∘ γ, by simpa using hγ.comp_isometry e.isometry⟩

/-- **A geodesic space is a length space.** -/
instance IsGeodesicSpace.toIsLengthSpace [IsGeodesicSpace X] : IsLengthSpace X where
  edist_eq_iInf x y := by
    obtain ⟨γ, hγ, hlen⟩ := IsGeodesicSpace.exists_eVariationOn_eq x y
    exact le_antisymm (edist_le_iInf_eVariationOn x y) (hlen ▸ iInf₂_le γ hγ)

/-- In a geodesic space any two points `x` and `y` are joined by a chain of at most
`dist x y + 1` steps of length at most `1`. -/
theorem IsGeodesicSpace.exists_chain_dist_le_one [IsGeodesicSpace X] (x y : X) :
    ∃ (n : ℕ) (c : ℕ → X), (n : ℝ) ≤ dist x y + 1 ∧ c 0 = x ∧ c n = y ∧
      ∀ i < n, dist (c i) (c (i + 1)) ≤ 1 := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = max 1 ⌈dist x y⌉₊ := ⟨_, rfl⟩
  have hd : 0 ≤ dist x y := dist_nonneg
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast le_max_left _ _
  have hn0 : (0 : ℝ) < n := by linarith
  have hnd : dist x y ≤ n := (Nat.le_ceil _).trans (by rw [hn]; exact_mod_cast le_max_right _ _)
  refine ⟨n, fun i ↦ γ (i / n), ?_, by simp [hγ.source], by simp [div_self hn0.ne', hγ.target],
    fun i hi ↦ ?_⟩
  · rw [hn, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hd).le
  · have hi' : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    have hi0 : (i : ℝ) ≤ n := by push_cast at hi'; linarith
    dsimp only
    rw [hγ.dist_eq ((i : ℝ) / n) ⟨by positivity, (div_le_one hn0).mpr hi0⟩
      (((i + 1 : ℕ) : ℝ) / n) ⟨by positivity, (div_le_one hn0).mpr hi'⟩]
    have hdiff : (i : ℝ) / n - ((i + 1 : ℕ) : ℝ) / n = -(1 / n) := by push_cast; ring
    rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hn0), one_div_mul_eq_div]
    exact (div_le_one hn0).mpr hnd

end Geodesic

/-! ### Seminormed spaces -/

section Normed

/-- In a real normed torsor the affine segment from `x` to `y` is a geodesic segment. -/
theorem isGeodesicSegment_lineMap {V P : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [PseudoMetricSpace P] [NormedAddTorsor V P] (x y : P) :
    IsGeodesicSegment (AffineMap.lineMap x y) x y where
  source := AffineMap.lineMap_apply_zero x y
  target := AffineMap.lineMap_apply_one x y
  dist_eq s _ t _ := by
    rw [dist_lineMap_lineMap, Real.dist_eq]

/-- A real normed torsor is a geodesic space. This is stated as a theorem rather than an instance
because the acting space `V` would have to be guessed before the torsor structure is found; the
instance below covers the case of a seminormed space acting on itself. -/
theorem IsGeodesicSpace.of_normedAddTorsor {V P : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [PseudoMetricSpace P] [NormedAddTorsor V P] : IsGeodesicSpace P :=
  ⟨fun x y => ⟨AffineMap.lineMap x y, isGeodesicSegment_lineMap x y⟩⟩

/-- A real seminormed space is a geodesic space: the affine segment between two points is a
geodesic segment joining them. -/
instance instIsGeodesicSpace {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsGeodesicSpace E :=
  IsGeodesicSpace.of_normedAddTorsor (V := E)

/-- **Geodesic segments of a strictly convex space are affine.** In a strictly convex real normed
torsor, the point at time `t ∈ [0, 1]` of a geodesic segment from `x` to `y` is
`AffineMap.lineMap x y t`. Without strict convexity this fails: in `ℝ²` with the sup norm, the
curve running first diagonally and then vertically is a geodesic segment from `(0, 0)` to
`(1, 2)`. -/
theorem IsGeodesicSegment.eq_lineMap {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [StrictConvexSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {γ : ℝ → P} {x y : P}
    (h : IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t = AffineMap.lineMap x y t :=
  eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (h.dist_source_apply ht) (h.dist_apply_target ht)

/-- **Uniqueness of geodesic segments.** In a metric space that embeds isometrically in a strictly
convex real normed torsor, two geodesic segments with the same endpoints agree on `[0, 1]`: their
images are both the affine segment between the images of the endpoints. -/
theorem IsGeodesicSegment.eqOn_of_isometry {X V P : Type*} [MetricSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [StrictConvexSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {f : X → P}
    (hf : Isometry f) {γ γ' : ℝ → X} {x y : X} (h : IsGeodesicSegment γ x y)
    (h' : IsGeodesicSegment γ' x y) : EqOn γ γ' (Icc 0 1) := fun _ ht ↦
  hf.injective <|
    ((h.comp_isometry hf).eq_lineMap ht).trans ((h'.comp_isometry hf).eq_lineMap ht).symm

end Normed

end TauCeti
