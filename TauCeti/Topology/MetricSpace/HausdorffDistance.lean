/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Closure
import TauCeti.Topology.Sets.OuterInnerLimit

/-!
# Distances to sets

For a nonempty set in a pseudometric space, the extended distance `Metric.infEDist x S` equals
`ENNReal.ofReal t` for some `t ≥ 0` exactly when the real distance `Metric.infDist x S` equals `t`
(`Metric.infEDist_eq_ofReal_iff`), and the first is less than `ENNReal.ofReal r` exactly when the
second is less than `r` (`Metric.infEDist_lt_ofReal_iff`). For any two sets `S` and `T` in a
pseudometric space, the real infimum `sInf ((fun z ↦ infDist z T) '' S)` agrees with
`(⨅ z ∈ S, ⨅ ζ ∈ T, edist z ζ).toReal`
(`Metric.sInf_image_infDist_eq_toReal_biInf`), including when `S` or `T` is empty.
If `x` is at positive distance from every `f i`, the supremum of the `(dist x (f i))⁻¹` is
`(infDist x (range f))⁻¹` (`Metric.iSup_inv_dist_eq_inv_infDist_range`).
In a seminormed group, `Metric.infDist x s` is the infimum of the norms `‖x - y‖` over `y ∈ s`
(`Metric.infDist_eq_iInf_norm_sub`); for a set containing `0`, such as a pointed cone, it is at
most the norm, `infDist x s ≤ ‖x‖` (`Metric.infDist_le_norm_of_zero_mem`). A bound
`r ≤ C * dist x y` at every point `y` of a nonempty set passes to `r ≤ C * infDist x s`
(`Metric.le_mul_infDist`, and `Metric.le_mul_infDist_add_mul_infDist` for a bound involving two
sets); this is how quasi-optimality estimates against every element of a
subspace become estimates against the distance to it. If the points of two nonempty sets are at
mutual distance at least `δ`, the distances from any point to the two sets add up to at least `δ`
(`Metric.le_infDist_add_infDist`). On a bounded set the distance to the
complement is bounded (`Bornology.IsBounded.exists_forall_infDist_compl_le`), and at a point of an
open set with nonempty complement it is positive (`IsOpen.infDist_compl_pos`), uniformly on any
compact subset (`IsCompact.exists_pos_forall_le_infDist_compl`).
The distance from the center to a nonempty sphere is its radius
(`Metric.infDist_center_sphere`). For an increasing family of sets `s i`, the distances from a point
of the closure of `⋃ i, s i` to the sets `s i` tend to `0`
(`Metric.tendsto_infDist_of_mem_closure_iUnion`).

Hausdorff convergence to zero passes along chains of sets: if `A i` approaches `B i` and `B i`
approaches `Z` in the Hausdorff extended distance, then `A i` approaches `Z`
(`Metric.tendsto_hausdorffEDist_of_tendsto_of_tendsto`). If the distance to `A i` tends to zero at
each point of a totally bounded set, it does so uniformly on that set
(`TotallyBounded.eventually_forall_infEDist_lt`). Hausdorff convergence also passes from sets `B i`
approaching a totally bounded set `Z` to subsets `A i ⊆ B i` that approach each point of `Z`
(`TotallyBounded.tendsto_hausdorffEDist_of_tendsto_infEDist`). If sets `A i` approach a closed set
`Z`, every limit of points `y i ∈ A i` lies in `Z` (`Metric.mem_of_tendsto_hausdorffEDist`). If they
approach a compact set `Z`, points `y i ∈ A i` have a cluster point in `Z`
(`Metric.exists_mem_mapClusterPt_of_tendsto_hausdorffEDist`), so a closed condition holding at the
points `y i` holds at some point of `Z`. If the `A i` eventually lie in a closed set `F`, then so
does `Z` (`Metric.subset_of_tendsto_hausdorffEDist`).
Convergence to zero of the real and of the extended Hausdorff distances is the same when the latter
are finite (`Metric.tendsto_hausdorffDist_zero_iff`).
The Hausdorff extended distance between `range T` and `range S` is
`max (⨆ x, ⨅ y, edist (T x) (S y)) (⨆ y, ⨅ x, edist (T x) (S y))`
(`Metric.hausdorffEDist_range_eq_max`). For continuous `T` and `S`, it does not change when they are
restricted to the points of dense ranges (`DenseRange.hausdorffEDist_range_comp`).

The distance functions to two sets with finite Hausdorff extended distance differ pointwise by at
most their Hausdorff distance (`Metric.abs_infDist_sub_infDist_le_hausdorffDist`). For nonempty
sets `A` and `B`, `⨆ x, |infDist x A - infDist x B| = hausdorffDist A B`
(`Metric.iSup_abs_infDist_sub_eq_hausdorffDist`). When `hausdorffEDist A B` is finite, the bound
is therefore sharp and the Hausdorff distance is the uniform distance between the distance
functions. When it is infinite, the difference is unbounded and both sides are `0`, by the
conventions for `hausdorffDist` and for the real supremum of an unbounded family.

A `K`-Lipschitz map with `K ≠ 0` multiplies the extended distance from a point to a set, and the
Hausdorff extended distance between two sets, by at most `K`
(`LipschitzWith.infEDist_image_le`, `LipschitzWith.hausdorffEDist_image_le`). This is what makes
the union-of-images operator of an iterated function system a contraction. For nonempty sets the
bound on the Hausdorff extended distance holds for every `K`, also `K = 0`
(`LipschitzWith.hausdorffEDist_image_le_of_nonempty`). Between pseudometric
spaces, a `K`-Lipschitz map sending a nonempty set `s` into `t` satisfies
`infDist (f x) t ≤ K * infDist x s` (`LipschitzWith.infDist_le_mul_infDist_of_mapsTo`).

For a map `f` of two variables that is Lipschitz in each of them, with constants `K₁` and `K₂`, the
extended distance from `f x y` to `Set.image2 f s t` is at most
`K₁ * infEDist x s + K₂ * infEDist y t` (`Metric.infEDist_image2_le`), and the Hausdorff extended
distance between two such images is at most the sum of those of the factors with the same weights
(`Metric.hausdorffEDist_image2_le`). The sets may be empty unless the constant of their variable
is `0`. The real distance satisfies the bound without exception (`Metric.infDist_image2_le`), so the
distance to a set `C` closed under a binary operation `f` satisfies
`infDist (f x y) C ≤ K₁ * infDist x C + K₂ * infDist y C` (`Metric.infDist_le_of_image2_subset`).

Let `K v` be compact sets and `C v` nonempty closed sets, for finitely many indices `v`. If the
distance from each point `x ∈ K v` to `C v` is at most `r * infDist y (C w)` for some `w`, some
`y ∈ K w` and some `r < 1`, then `K v ⊆ C v` for every `v`
(`Metric.subset_of_forall_exists_infDist_le_mul`).

A continuous map from a nonempty compact space into a pseudometric space has a nearest point to
every point: some value of the map minimises the distance to it
(`Continuous.exists_isMinOn_dist`).

Membership in an open set at the zeros of a map `d` is uniform on a compact set: if `A x` lies in
an open set `O` wherever `d x = 0` on a compact `K`, with `d` and `A` continuous on `K`, then every
point close to `A x` at a point `x ∈ K` where `d x` is small lies in `O`
(`IsCompact.exists_pos_forall_mem_of_norm_le`). The proof bounds `‖d x‖ + infDist (A x) Oᶜ` below
on `K`.

On a compact set disjoint from a closed set `s`, the inverse extended distance
`(infEDist x s)⁻¹` is bounded (`IsCompact.exists_forall_inv_infEDist_le`).

A function continuous on a compact set `K` takes the value `y` on `K` exactly when its values at the
points of a dense family in `K` come arbitrarily close to `y`
(`IsCompact.iInf_edist_eq_zero_iff`). For a countable family this expresses attaining a value
through countably many evaluations.

For an isometry `ι : Z → E` and a dense set `D ⊆ Z`, every point `y : E` has a point `z ∈ D`
whose distance to each `s : Z` is at most `2 * dist (ι s) y` plus any prescribed positive slack
(`Isometry.exists_mem_dist_le_two_mul_dist_add`). This brings an approximation made in the ambient
space `E` back to `D`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Metric

/-- Distance to a preimage under a surjective isometry equals distance to the original set
from the image point. -/
theorem infDist_preimage {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (hs : Function.Surjective f) {z : X} {s : Set Y} :
    infDist z (f ⁻¹' s) = infDist (f z) s := by
  rw [← infDist_image (x := z) (t := f ⁻¹' s) hf, Set.image_preimage_eq _ hs]

/-- The distance from the center to a nonempty sphere is its radius. -/
@[simp]
theorem infDist_center_sphere {X : Type*} [PseudoMetricSpace X] {c : X} {r : ℝ}
    (h : (sphere c r).Nonempty) : infDist c (sphere c r) = r := by
  refine le_antisymm ?_
    ((le_infDist h).mpr fun _ hz ↦ (mem_sphere'.mp hz).ge)
  obtain ⟨y, hy⟩ := h
  exact (infDist_le_dist_of_mem hy).trans_eq (mem_sphere'.mp hy)

/-- For a nonempty set in a pseudometric space, the extended distance to it equals a nonnegative
real number exactly when the real distance does. -/
theorem infEDist_eq_ofReal_iff {X : Type*} [PseudoMetricSpace X] {x : X} {S : Set X}
    {t : ℝ} (hS : S.Nonempty) (ht : 0 ≤ t) :
    infEDist x S = ENNReal.ofReal t ↔ infDist x S = t := by
  constructor
  · intro h
    rw [infDist, h, ENNReal.toReal_ofReal ht]
  · intro h
    rw [← h, infDist, ENNReal.ofReal_toReal (infEDist_ne_top hS)]

/-- For a nonempty set in a pseudometric space, the extended distance to it is less than the real
number `r` exactly when the real distance is. -/
theorem infEDist_lt_ofReal_iff {X : Type*} [PseudoMetricSpace X] {x : X} {S : Set X} {r : ℝ}
    (hS : S.Nonempty) : infEDist x S < ENNReal.ofReal r ↔ infDist x S < r :=
  ENNReal.lt_ofReal_iff_toReal_lt (infEDist_ne_top hS)

/-- For any subsets `S` and `T` of a pseudometric space, the infimum over `z ∈ S` of the ordinary
distance `infDist z T` equals `(⨅ z ∈ S, ⨅ ζ ∈ T, edist z ζ).toReal` (evaluating to `0` on both
sides when `S` or `T` is empty). -/
theorem sInf_image_infDist_eq_toReal_biInf {X : Type*} [PseudoMetricSpace X] (S T : Set X) :
    sInf ((fun z ↦ infDist z T) '' S) = (⨅ z ∈ S, ⨅ ζ ∈ T, edist z ζ).toReal := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [hS.image_const]
  · simp_rw [sInf_image', infDist, iInf_subtype',
      ← ENNReal.toReal_iInf (fun _ : S ↦ infEDist_ne_top hT), infEDist, iInf_subtype']

/-- `Metric.infDist x s` as an infimum of norms: the norm form of `Metric.infDist_eq_iInf`. -/
theorem infDist_eq_iInf_norm_sub {E : Type*} [SeminormedAddCommGroup E] {s : Set E} {x : E} :
    infDist x s = ⨅ y : s, ‖x - y‖ := by
  simp [infDist_eq_iInf, dist_eq_norm]

/-- If `x` is at positive distance from every point `f i`, the supremum of the inverse distances
`(dist x (f i))⁻¹` is the inverse of the distance from `x` to the range of `f`. When `ι` is empty
both sides are `0`; when the distances accumulate at `0`, the family is unbounded and both sides
are again `0`, by the conventions for the real supremum and for `0⁻¹`. -/
theorem iSup_inv_dist_eq_inv_infDist_range {X ι : Type*} [PseudoMetricSpace X] {x : X}
    {f : ι → X} (h : ∀ i, dist x (f i) ≠ 0) :
    ⨆ i, (dist x (f i))⁻¹ = (infDist x (range f))⁻¹ := by
  rw [infDist, infEDist, iInf_range, ← ENNReal.toReal_inv, ENNReal.inv_iInf,
    ENNReal.toReal_iSup fun i ↦ ENNReal.inv_ne_top.2 (by
      rw [edist_dist]; exact (ENNReal.ofReal_pos.2 (dist_nonneg.lt_of_ne' (h i))).ne')]
  simp only [ENNReal.toReal_inv, ← dist_edist]

/-- **The distance to a set containing `0` is at most the norm**: `dist(x, s) ≤ ‖x‖`. This applies
to pointed cones. -/
theorem infDist_le_norm_of_zero_mem {E : Type*} [SeminormedAddCommGroup E] {s : Set E}
    (hs : (0 : E) ∈ s) (x : E) : infDist x s ≤ ‖x‖ := by
  simpa using infDist_le_dist_of_mem hs (x := x)

/-- A bound `r ≤ C * dist x y` holding for every point `y` of a nonempty set `s`
passes to the distance from `x` to `s`: `r ≤ C * infDist x s`. For `C = 1` this is one direction
of Mathlib's `Metric.le_infDist`. -/
theorem le_mul_infDist {X : Type*} [PseudoMetricSpace X] {x : X} {s : Set X} {r C : ℝ}
    (hs : s.Nonempty) (h : ∀ y ∈ s, r ≤ C * dist x y) : r ≤ C * infDist x s := by
  rcases le_or_gt 0 C with hC | hC
  · have : Nonempty s := hs.to_subtype
    rw [infDist_eq_iInf, Real.mul_iInf_of_nonneg hC]
    exact le_ciInf fun y ↦ h y y.property
  · obtain ⟨y, hy⟩ := hs
    exact (h y hy).trans (mul_le_mul_of_nonpos_left (infDist_le_dist_of_mem hy) hC.le)

/-- The two-set form of `Metric.le_mul_infDist`: a bound `r ≤ C * dist x y + D * dist x' y'`
holding for all points `y ∈ s` and `y' ∈ t` of nonempty sets passes to
`r ≤ C * infDist x s + D * infDist x' t`. -/
theorem le_mul_infDist_add_mul_infDist {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {x : X} {x' : Y} {s : Set X} {t : Set Y} {r C D : ℝ} (hs : s.Nonempty)
    (ht : t.Nonempty) (h : ∀ y ∈ s, ∀ y' ∈ t, r ≤ C * dist x y + D * dist x' y') :
    r ≤ C * infDist x s + D * infDist x' t := by
  have h' : ∀ y' ∈ t, r - C * infDist x s ≤ D * dist x' y' := fun y' hy' ↦ by
    have := le_mul_infDist hs fun y hy ↦ sub_le_iff_le_add.2 (h y hy y' hy')
    linarith
  linarith [le_mul_infDist ht h']

/-- For an increasing family of sets `s i`, the distances from a point of the closure of the union
to the sets `s i` tend to `0`. -/
theorem tendsto_infDist_of_mem_closure_iUnion {X ι : Type*} [PseudoMetricSpace X] [Preorder ι]
    {s : ι → Set X} (hs : Monotone s) {x : X} (hx : x ∈ closure (⋃ i, s i)) :
    Tendsto (fun i ↦ infDist x (s i)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun i ↦ ha.trans_le infDist_nonneg, fun ε hε ↦ ?_⟩
  filter_upwards [hs.isKuratowskiLimit_closure_iUnion.eventually_inter_nonempty x hx _
    (ball_mem_nhds x hε)] with i ⟨y, hy, hxy⟩
  exact (infDist_le_dist_of_mem hy).trans_lt (mem_ball'.1 hxy)

/-- If every point of a nonempty set `s` is at distance at least `δ` from every point of a nonempty
set `t`, then every point `x` is at total distance at least `δ` from the two sets:
`δ ≤ infDist x s + infDist x t`. -/
theorem le_infDist_add_infDist {X : Type*} [PseudoMetricSpace X] {x : X} {s t : Set X} {δ : ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : ∀ y ∈ s, ∀ y' ∈ t, δ ≤ dist y y') :
    δ ≤ infDist x s + infDist x t := by
  simpa using le_mul_infDist_add_mul_infDist (x' := x) (C := 1) (D := 1) hs ht
    fun y hy y' hy' ↦ by simpa using (h y hy y' hy').trans (dist_triangle_left y y' x)

/-- On a bounded set the distance to the complement is bounded. If the complement is empty the
distance is `0`; otherwise it is at most the distance to any point of the complement. -/
theorem _root_.Bornology.IsBounded.exists_forall_infDist_compl_le {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs : Bornology.IsBounded s) : ∃ D : ℝ, ∀ x ∈ s, infDist x sᶜ ≤ D := by
  rcases sᶜ.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · exact ⟨0, fun x _ => by simp [h]⟩
  obtain ⟨r, hr⟩ := hs.subset_closedBall y
  exact ⟨r, fun x hx => (infDist_le_dist_of_mem hy).trans (mem_closedBall.1 (hr hx))⟩

/-- A point of an open set is at positive distance from its complement, when that is nonempty. -/
theorem _root_.IsOpen.infDist_compl_pos {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (hs : IsOpen s) (hne : sᶜ.Nonempty) {x : X} (hx : x ∈ s) : 0 < infDist x sᶜ :=
  (hs.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hx

/-- A compact subset of an open set with nonempty complement is uniformly separated from the
complement. -/
theorem _root_.IsCompact.exists_pos_forall_le_infDist_compl {X : Type*} [PseudoMetricSpace X]
    {K s : Set X} (hK : IsCompact K) (hs : IsOpen s) (hne : sᶜ.Nonempty) (hKs : K ⊆ s) :
    ∃ δ > 0, ∀ x ∈ K, δ ≤ infDist x sᶜ :=
  hK.exists_forall_le' (f := fun x ↦ infDist x sᶜ) (a := 0)
    (lipschitz_infDist_pt (s := sᶜ)).continuous.continuousOn
    (fun _ hx ↦ hs.infDist_compl_pos hne (hKs hx))

/-- Let `K v` be compact sets and `C v` nonempty closed sets, for finitely many indices `v`. Suppose
that for each point `x ∈ K v` there are an index `w`, a point `y ∈ K w` and a number `r < 1` with
`infDist x (C v) ≤ r * infDist y (C w)`. Then `K v ⊆ C v` for every `v`. -/
theorem subset_of_forall_exists_infDist_le_mul {V X : Type*} [Finite V] [PseudoMetricSpace X]
    {K C : V → Set X} (hK : ∀ v, IsCompact (K v)) (hC : ∀ v, IsClosed (C v))
    (hne : ∀ v, (C v).Nonempty)
    (h : ∀ v, ∀ x ∈ K v, ∃ w, ∃ y ∈ K w, ∃ r < (1 : ℝ), infDist x (C v) ≤ r * infDist y (C w))
    (v : V) : K v ⊆ C v := by
  intro z hz
  by_contra hzC
  -- Take a point `x u` whose distance to `C u` is the largest over all the sets `K w`.
  have : Nonempty {w // (K w).Nonempty} := ⟨v, z, hz⟩
  choose x hx hmax using fun w : {w // (K w).Nonempty} ↦
    (hK w).exists_isMaxOn w.property (continuous_infDist_pt (C w)).continuousOn
  obtain ⟨u, hu⟩ := Finite.exists_max fun w ↦ infDist (x w) (C w)
  have hle (w : V) (y : X) (hy : y ∈ K w) : infDist y (C w) ≤ infDist (x u) (C u) :=
    (hmax ⟨w, y, hy⟩ hy).trans (hu _)
  have hpos := (((hC v).notMem_iff_infDist_pos (hne v)).1 hzC).trans_le (hle v z hz)
  obtain ⟨w, y, hy, r, hr, hxy⟩ := h u (x u) (hx u)
  rcases (infDist_nonneg (x := y) (s := C w)).eq_or_lt with h₀ | h₀
  · rw [← h₀, mul_zero] at hxy
    exact hxy.not_gt hpos
  · exact ((hxy.trans_lt (mul_lt_of_lt_one_left h₀ hr)).trans_le (hle w y hy)).false

variable {X ι : Type*} [PseudoEMetricSpace X] {l : Filter ι}

/-- If sets `A i` approach `B i` and `B i` approach `Z` in the Hausdorff extended distance, then
`A i` approach `Z`. -/
theorem tendsto_hausdorffEDist_of_tendsto_of_tendsto {A B : ι → Set X} {Z : Set X}
    (hAB : Tendsto (fun i ↦ hausdorffEDist (A i) (B i)) l (𝓝 0))
    (hBZ : Tendsto (fun i ↦ hausdorffEDist (B i) Z) l (𝓝 0)) :
    Tendsto (fun i ↦ hausdorffEDist (A i) Z) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hAB.add hBZ)
    (fun _ ↦ zero_le) fun _ ↦ hausdorffEDist_triangle

/-- If the extended distance from each single point of a totally bounded set `Z` to the sets `A i`
tends to `0`, then it tends to `0` uniformly on `Z`. -/
theorem _root_.TotallyBounded.eventually_forall_infEDist_lt {A : ι → Set X} {Z : Set X}
    (hZ : TotallyBounded Z) (hA : ∀ z ∈ Z, Tendsto (fun i ↦ infEDist z (A i)) l (𝓝 0)) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∀ᶠ i in l, ∀ z ∈ Z, infEDist z (A i) < ε := by
  have hε2 := ENNReal.half_pos hε.ne'
  -- `Z` is covered by finitely many balls about points of `Z`, which `A i` eventually approaches.
  obtain ⟨t, htZ, ht, hZt⟩ := EMetric.totallyBounded_iff'.1 hZ _ hε2
  filter_upwards [(eventually_all_finite ht).2 fun z hz ↦
    (hA z (htZ hz)).eventually (gt_mem_nhds hε2)] with i hA z hz
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hZt hz)
  calc infEDist z (A i) ≤ infEDist y (A i) + edist z y := infEDist_le_infEDist_add_edist
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hA y hy) (mem_eball.1 hzy)
    _ = ε := ENNReal.add_halves ε

/-- If sets `B i` approach a totally bounded set `Z` in the Hausdorff extended distance, then so do
subsets `A i ⊆ B i` whose extended distance from each single point of `Z` tends to `0`. -/
theorem _root_.TotallyBounded.tendsto_hausdorffEDist_of_tendsto_infEDist {A B : ι → Set X}
    {Z : Set X} (hZ : TotallyBounded Z) (hAB : ∀ᶠ i in l, A i ⊆ B i)
    (hBZ : Tendsto (fun i ↦ hausdorffEDist (B i) Z) l (𝓝 0))
    (hA : ∀ z ∈ Z, Tendsto (fun i ↦ infEDist z (A i)) l (𝓝 0)) :
    Tendsto (fun i ↦ hausdorffEDist (A i) Z) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  filter_upwards [hAB, hBZ.eventually (ge_mem_nhds hε), hZ.eventually_forall_infEDist_lt hA hε]
    with i hAB hBZ hA
  exact hausdorffEDist_le_of_infEDist
    (fun x hx ↦ (infEDist_le_hausdorffEDist_of_mem (hAB hx)).trans hBZ) fun z hz ↦ (hA z hz).le

/-- If sets `A i` approach a closed set `Z` in the Hausdorff extended distance, then every limit
of points `y i ∈ A i` lies in `Z`. -/
theorem mem_of_tendsto_hausdorffEDist [l.NeBot] {A : ι → Set X} {Z : Set X} (hZ : IsClosed Z)
    (hA : Tendsto (fun i ↦ hausdorffEDist (A i) Z) l (𝓝 0)) {y : ι → X}
    (hy : ∀ᶠ i in l, y i ∈ A i) {y₀ : X} (hy₀ : Tendsto y l (𝓝 y₀)) : y₀ ∈ Z := by
  -- `infEDist y₀ Z ≤ edist y₀ (y i) + hausdorffEDist (A i) Z`, and both terms tend to zero.
  have hlim : Tendsto (fun i ↦ edist y₀ (y i) + hausdorffEDist (A i) Z) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := y₀)).edist hy₀).add hA
  rw [mem_iff_infEDist_zero_of_closed hZ, ← nonpos_iff_eq_zero]
  refine ge_of_tendsto hlim ?_
  filter_upwards [hy] with i hi
  exact infEDist_le_edist_add_infEDist.trans
    (add_le_add le_rfl (infEDist_le_hausdorffEDist_of_mem hi))

/-- If sets `A i` approach a compact set `Z` in the Hausdorff extended distance, then points
`y i ∈ A i` have a cluster point in `Z`. -/
theorem exists_mem_mapClusterPt_of_tendsto_hausdorffEDist [l.NeBot] {A : ι → Set X} {Z : Set X}
    (hZ : IsCompact Z) (hA : Tendsto (fun i ↦ hausdorffEDist (A i) Z) l (𝓝 0)) {y : ι → X}
    (hy : ∀ᶠ i in l, y i ∈ A i) : ∃ z ∈ Z, MapClusterPt z l y := by
  -- `Z` is nonempty: the Hausdorff distance from a nonempty set to the empty set is `∞`.
  have hne : Z.Nonempty := by
    obtain ⟨i, hi, hAi⟩ := (hy.and (hA.eventually (gt_mem_nhds ENNReal.zero_lt_top))).exists
    exact ne_empty_iff_nonempty.1 fun h ↦ by simp [h, hausdorffEDist_empty ⟨y i, hi⟩] at hAi
  -- Nearest points `z i ∈ Z` have a cluster point `z₀ ∈ Z`, and `edist (y i) (z i) → 0`.
  choose z hzZ hz using fun i ↦ hZ.exists_infEDist_eq_edist hne (y i)
  obtain ⟨z₀, hz₀Z, hz₀⟩ := hZ.exists_mapClusterPt (f := l) (le_principal_iff.2 (mem_map.2
    (Eventually.of_forall hzZ)))
  refine ⟨z₀, hz₀Z, nhds_basis_eball.mapClusterPt_iff_frequently.2 fun ε hε ↦ ?_⟩
  have hdist : ∀ᶠ i in l, edist (y i) (z i) < ε / 2 := by
    filter_upwards [hy, hA.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))] with i hi hAi
    exact (hz i ▸ infEDist_le_hausdorffEDist_of_mem hi).trans_lt hAi
  refine ((nhds_basis_eball.mapClusterPt_iff_frequently.1 hz₀) (ε / 2)
    (ENNReal.half_pos hε.ne')).mp (hdist.mono fun i hi hzi ↦ ?_)
  calc edist (y i) z₀ ≤ edist (y i) (z i) + edist (z i) z₀ := edist_triangle _ _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hi hzi
    _ = ε := ENNReal.add_halves ε

/-- If sets `A i` approach `Z` in the Hausdorff extended distance and eventually lie in a closed
set `F`, then `Z ⊆ F`. -/
theorem subset_of_tendsto_hausdorffEDist [l.NeBot] {A : ι → Set X} {Z F : Set X}
    (hF : IsClosed F) (hA : Tendsto (fun i ↦ hausdorffEDist (A i) Z) l (𝓝 0))
    (hAF : ∀ᶠ i in l, A i ⊆ F) : Z ⊆ F := by
  intro z hz
  -- `infEDist z F ≤ infEDist z (A i) ≤ hausdorffEDist (A i) Z`, which tends to zero.
  rw [mem_iff_infEDist_zero_of_closed hF, ← nonpos_iff_eq_zero]
  refine ge_of_tendsto hA ?_
  filter_upwards [hAF] with i hi
  exact (infEDist_anti hi).trans (hausdorffEDist_comm (s := A i) ▸
    infEDist_le_hausdorffEDist_of_mem hz)

omit [PseudoEMetricSpace X] in
/-- The Hausdorff edistance between two ranges, expressed using their cross distances. -/
theorem hausdorffEDist_range_eq_max {Y Z : Type*} [PseudoEMetricSpace Z] (T : X → Z) (S : Y → Z) :
    hausdorffEDist (range T) (range S) =
      max (⨆ x, ⨅ y, edist (T x) (S y)) (⨆ y, ⨅ x, edist (T x) (S y)) := by
  simp only [hausdorffEDist_def, iSup_range, infEDist, iInf_range]
  simp_rw [edist_comm (S _) (T _)]

/-- For sets at finite Hausdorff extended distance, the real Hausdorff distances tend to `0` exactly
when the extended ones do. Finiteness is needed because an infinite extended distance has real
value `0`. -/
theorem tendsto_hausdorffDist_zero_iff {X ι : Type*} [PseudoMetricSpace X] {l : Filter ι}
    {A B : ι → Set X} (h : ∀ i, hausdorffEDist (A i) (B i) ≠ ∞) :
    Tendsto (fun i ↦ hausdorffDist (A i) (B i)) l (𝓝 0) ↔
      Tendsto (fun i ↦ hausdorffEDist (A i) (B i)) l (𝓝 0) := by
  simp only [hausdorffDist, ENNReal.tendsto_toReal_zero_iff h]

/-- The distance functions to two sets differ by at most their Hausdorff distance, when their
Hausdorff extended distance is finite. -/
theorem abs_infDist_sub_infDist_le_hausdorffDist {X : Type*} [PseudoMetricSpace X] {s t : Set X}
    (fin : hausdorffEDist s t ≠ ⊤) (x : X) :
    |infDist x s - infDist x t| ≤ hausdorffDist s t := by
  have h₁ := infDist_le_infDist_add_hausdorffDist (x := x) fin
  have h₂ := infDist_le_infDist_add_hausdorffDist (x := x) (by rwa [hausdorffEDist_comm])
  rw [hausdorffDist_comm] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **Distance functions and the Hausdorff distance.** For nonempty sets `A` and `B` in a
pseudometric space, the supremum over all points `x` of `|infDist x A - infDist x B|` is the
Hausdorff distance between `A` and `B`. If the Hausdorff extended distance is infinite, both sides
are `0`: the real supremum of an unbounded family is `0` by convention. -/
theorem iSup_abs_infDist_sub_eq_hausdorffDist {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ⨆ x, |infDist x A - infDist x B| = hausdorffDist A B := by
  -- At a point of `A` (resp. `B`) the difference is the distance to the other set.
  have hA' : ∀ x ∈ A, |infDist x A - infDist x B| = infDist x B := fun x hx ↦ by
    simp [infDist_zero_of_mem hx, abs_of_nonneg infDist_nonneg]
  have hB' : ∀ x ∈ B, |infDist x A - infDist x B| = infDist x A := fun x hx ↦ by
    simp [infDist_zero_of_mem hx, abs_of_nonneg infDist_nonneg]
  have : Nonempty X := hA.to_subtype.map (↑)
  by_cases fin : hausdorffEDist A B = ⊤
  · -- The family is unbounded: a bound `C` would bound the Hausdorff extended distance.
    rw [hausdorffDist, fin, ENNReal.toReal_top]
    refine Real.iSup_of_not_bddAbove fun ⟨C, hC⟩ ↦ absurd fin <|
      ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) <|
        hausdorffEDist_le_of_infEDist (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [(infEDist_eq_ofReal_iff hB infDist_nonneg).2 rfl, ← hA' x hx]
      exact ENNReal.ofReal_le_ofReal (hC ⟨x, rfl⟩)
    · rw [(infEDist_eq_ofReal_iff hA infDist_nonneg).2 rfl, ← hB' x hx]
      exact ENNReal.ofReal_le_ofReal (hC ⟨x, rfl⟩)
  have hbdd : BddAbove (range fun x ↦ |infDist x A - infDist x B|) :=
    ⟨_, forall_mem_range.2 (abs_infDist_sub_infDist_le_hausdorffDist fin)⟩
  refine le_antisymm (ciSup_le (abs_infDist_sub_infDist_le_hausdorffDist fin)) <|
    hausdorffDist_le_of_infDist (Real.iSup_nonneg fun _ ↦ abs_nonneg _) (fun x hx ↦ ?_)
      fun x hx ↦ ?_
  · exact hA' x hx ▸ le_ciSup hbdd x
  · exact hB' x hx ▸ le_ciSup hbdd x

end Metric

open Metric in
/-- The Hausdorff edistance between the ranges of two continuous maps does not change when each map
is restricted to the points of a dense range. -/
theorem DenseRange.hausdorffEDist_range_comp {A B X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PseudoEMetricSpace Z] {g : A → X} {h : B → Y} (hg : DenseRange g)
    (hh : DenseRange h) {T : X → Z} {S : Y → Z} (hT : Continuous T) (hS : Continuous S) :
    hausdorffEDist (range (T ∘ g)) (range (S ∘ h)) = hausdorffEDist (range T) (range S) := by
  rw [← hausdorffEDist_closure, range_comp, range_comp, hT.closure_image_of_dense hg,
    hS.closure_image_of_dense hh, hausdorffEDist_closure]

namespace LipschitzWith

open Metric

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {K : ℝ≥0} {f : X → Y}

/-- A `K`-Lipschitz map with `K ≠ 0` multiplies the extended distance from a point to a set by at
most `K`. (For `K = 0` and the empty set the right side would be `0 * ∞ = 0`.) -/
theorem infEDist_image_le (hf : LipschitzWith K f) (hK : K ≠ 0) (x : X) (s : Set X) :
    infEDist (f x) (f '' s) ≤ K * infEDist x s := by
  have hK' : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK
  simp only [infEDist, iInf_image]
  rw [ENNReal.mul_iInf_of_ne hK' ENNReal.coe_ne_top]
  refine iInf_mono fun y ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hK' ENNReal.coe_ne_top]
  exact iInf_mono fun _ ↦ hf x y

/-- A `K`-Lipschitz map with `K ≠ 0` multiplies the Hausdorff extended distance between two sets
by at most `K`. -/
theorem hausdorffEDist_image_le (hf : LipschitzWith K f) (hK : K ≠ 0) (s t : Set X) :
    hausdorffEDist (f '' s) (f '' t) ≤ K * hausdorffEDist s t := by
  refine hausdorffEDist_le_of_infEDist ?_ ?_ <;> rintro _ ⟨x, hx, rfl⟩
  · exact (hf.infEDist_image_le hK x t).trans
      (mul_le_mul_right (infEDist_le_hausdorffEDist_of_mem hx) _)
  · rw [hausdorffEDist_comm]
    exact (hf.infEDist_image_le hK x s).trans
      (mul_le_mul_right (infEDist_le_hausdorffEDist_of_mem hx) _)

/-- A `K`-Lipschitz map multiplies the Hausdorff extended distance between two nonempty sets by at
most `K`, for every `K`, including `K = 0`, where the points of the image of each set are within
distance `0` of every point of the image of the other. -/
theorem hausdorffEDist_image_le_of_nonempty (hf : LipschitzWith K f) {s t : Set X}
    (hs : s.Nonempty) (ht : t.Nonempty) :
    hausdorffEDist (f '' s) (f '' t) ≤ K * hausdorffEDist s t := by
  rcases eq_or_ne K 0 with rfl | hK
  · rw [ENNReal.coe_zero, zero_mul]
    refine (hausdorffEDist_le_ediam (hs.image f) (ht.image f)).trans ?_
    simpa only [Set.image_union, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] using
      hf.ediam_image_le (s ∪ t)
  · exact hf.hausdorffEDist_image_le hK s t

end LipschitzWith

namespace LipschitzWith

open Metric

/-- A `K`-Lipschitz map sending a nonempty set `s` into `t` multiplies the distance to the set by
at most `K`: `infDist (f x) t ≤ K * infDist x s`. Nonemptiness of `s` is needed, since
`infDist x ∅ = 0`. -/
theorem infDist_le_mul_infDist_of_mapsTo {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) {s : Set X} {t : Set Y}
    (hst : MapsTo f s t) (hs : s.Nonempty) (x : X) : infDist (f x) t ≤ K * infDist x s :=
  le_mul_infDist hs fun _ hy ↦ (infDist_le_dist_of_mem (hst hy)).trans (hf.dist_le_mul _ _)

end LipschitzWith

namespace Metric

section Image2

variable {X Y Z : Type*} {K₁ K₂ : ℝ≥0}

section PseudoEMetricSpace

variable [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] {f : X → Y → Z}

/-- If `f · y` is `K₁`-Lipschitz on `insert x s` and `f a` is `K₂`-Lipschitz on `insert y t` for
every `a ∈ s`, the extended distance from `f x y` to the image of `s × t` under `f` is at most
`K₁ * infEDist x s + K₂ * infEDist y t`. If `K₁ = 0` the set `s` must be nonempty, and if `K₂ = 0`
the set `t`, since the distance to the empty set is `∞` and `0 * ∞ = 0`. -/
theorem infEDist_image2_le {x : X} {y : Y} {s : Set X} {t : Set Y}
    (hf₁ : LipschitzOnWith K₁ (f · y) (insert x s))
    (hf₂ : ∀ a ∈ s, LipschitzOnWith K₂ (f a) (insert y t))
    (hK₁ : K₁ = 0 → s.Nonempty) (hK₂ : K₂ = 0 → t.Nonempty) :
    infEDist (f x y) (image2 f s t) ≤ K₁ * infEDist x s + K₂ * infEDist y t := by
  have h₁ : K₁ * infEDist x s = ⨅ a : s, K₁ * edist x a := by
    rw [infEDist, iInf_subtype', ENNReal.mul_iInf' (fun h ↦ absurd h ENNReal.coe_ne_top)
      fun h ↦ (hK₁ (ENNReal.coe_eq_zero.1 h)).to_subtype]
  have h₂ : K₂ * infEDist y t = ⨅ b : t, K₂ * edist y b := by
    rw [infEDist, iInf_subtype', ENNReal.mul_iInf' (fun h ↦ absurd h ENNReal.coe_ne_top)
      fun h ↦ (hK₂ (ENNReal.coe_eq_zero.1 h)).to_subtype]
  rw [h₁, h₂]
  refine ENNReal.le_iInf_add_iInf fun a b ↦ ?_
  exact (infEDist_le_edist_of_mem (mem_image2_of_mem a.property b.property)).trans
    ((edist_triangle _ (f a y) _).trans (add_le_add
      (hf₁ (mem_insert _ _) (mem_insert_of_mem _ a.property))
      (hf₂ a a.property (mem_insert _ _) (mem_insert_of_mem _ b.property))))

/-- If `f` is Lipschitz in each variable on the unions `s₁ ∪ t₁` and `s₂ ∪ t₂`, with constants `K₁`
and `K₂`, the Hausdorff extended distance between the images of `s₁ × s₂` and `t₁ × t₂` under `f` is
at most `K₁ * hausdorffEDist s₁ t₁ + K₂ * hausdorffEDist s₂ t₂`. If a constant is `0`, both sets of
its variable must be nonempty, as for `Metric.infEDist_image2_le`. -/
theorem hausdorffEDist_image2_le {s₁ t₁ : Set X} {s₂ t₂ : Set Y}
    (hf₁ : ∀ b ∈ s₂ ∪ t₂, LipschitzOnWith K₁ (f · b) (s₁ ∪ t₁))
    (hf₂ : ∀ a ∈ s₁ ∪ t₁, LipschitzOnWith K₂ (f a) (s₂ ∪ t₂))
    (hK₁ : K₁ = 0 → s₁.Nonempty ∧ t₁.Nonempty) (hK₂ : K₂ = 0 → s₂.Nonempty ∧ t₂.Nonempty) :
    hausdorffEDist (image2 f s₁ s₂) (image2 f t₁ t₂) ≤
      K₁ * hausdorffEDist s₁ t₁ + K₂ * hausdorffEDist s₂ t₂ := by
  refine hausdorffEDist_le_of_infEDist ?_ ?_ <;> refine forall_mem_image2.2 fun x hx y hy ↦ ?_
  · refine (infEDist_image2_le ((hf₁ y (.inl hy)).mono ?_)
      (fun a ha ↦ (hf₂ a (.inr ha)).mono ?_) (hK₁ · |>.2) (hK₂ · |>.2)).trans ?_
    · exact insert_subset (.inl hx) subset_union_right
    · exact insert_subset (.inl hy) subset_union_right
    · gcongr <;> exact infEDist_le_hausdorffEDist_of_mem ‹_›
  · rw [hausdorffEDist_comm (s := s₁), hausdorffEDist_comm (s := s₂)]
    refine (infEDist_image2_le ((hf₁ y (.inr hy)).mono ?_)
      (fun a ha ↦ (hf₂ a (.inl ha)).mono ?_) (hK₁ · |>.1) (hK₂ · |>.1)).trans ?_
    · exact insert_subset (.inr hx) subset_union_left
    · exact insert_subset (.inr hy) subset_union_left
    · gcongr <;> exact infEDist_le_hausdorffEDist_of_mem ‹_›

end PseudoEMetricSpace

section PseudoMetricSpace

variable [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- The real form of `Metric.infEDist_image2_le`. It holds for all constants and all sets, also
empty ones, since `infDist x ∅ = 0`. -/
theorem infDist_image2_le {f : X → Y → Z} {x : X} {y : Y} {s : Set X} {t : Set Y}
    (hf₁ : LipschitzOnWith K₁ (f · y) (insert x s))
    (hf₂ : ∀ a ∈ s, LipschitzOnWith K₂ (f a) (insert y t)) :
    infDist (f x y) (image2 f s t) ≤ K₁ * infDist x s + K₂ * infDist y t := by
  have h₀ : 0 ≤ K₁ * infDist x s + K₂ * infDist y t :=
    add_nonneg (mul_nonneg K₁.coe_nonneg infDist_nonneg) (mul_nonneg K₂.coe_nonneg infDist_nonneg)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rwa [image2_empty_left, infDist_empty]
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rwa [image2_empty_right, infDist_empty]
  have h₁ : K₁ * infEDist x s ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (infEDist_ne_top hs)
  have h₂ : K₂ * infEDist y t ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (infEDist_ne_top ht)
  simpa only [infDist, ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩)
      (infEDist_image2_le hf₁ hf₂ (fun _ ↦ hs) fun _ ↦ ht)

/-- **The distance to a set closed under a binary operation.** If `f a b ∈ C` for `a, b ∈ C`, and
`f` is Lipschitz in each variable as in `Metric.infDist_image2_le`, then
`infDist (f x y) C ≤ K₁ * infDist x C + K₂ * infDist y C`. The set `C` may be empty. -/
theorem infDist_le_of_image2_subset {f : X → X → X} {C : Set X} (hC : image2 f C C ⊆ C) {x y : X}
    (hf₁ : LipschitzOnWith K₁ (f · y) (insert x C))
    (hf₂ : ∀ a ∈ C, LipschitzOnWith K₂ (f a) (insert y C)) :
    infDist (f x y) C ≤ K₁ * infDist x C + K₂ * infDist y C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp only [infDist_empty, mul_zero, add_zero, le_refl]
  · exact (infDist_le_infDist_of_subset hC (hne.image2 hne)).trans (infDist_image2_le hf₁ hf₂)

end PseudoMetricSpace

end Image2

end Metric

/-- A continuous map `g` from a nonempty compact space into a pseudometric space has a nearest point
to every `y`: some value `g x` minimises the distance from `y` to the values of `g`. -/
theorem Continuous.exists_isMinOn_dist {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [PseudoMetricSpace Y] {g : X → Y} (hg : Continuous g) (y : Y) :
    ∃ x, IsMinOn (fun z => dist y (g z)) univ x := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    ((continuous_const (y := y)).dist hg).continuousOn
  exact ⟨x, hx⟩

open Metric in
/-- **Membership in an open set near the zeros of a map is uniform on a compact set.**

Let `d` and `A` be continuous on a compact set `K`, where `A` takes values in a pseudometric space,
and let `A x` lie in an open set `O` at every zero `x ∈ K` of `d`. Then there is `δ > 0` such that,
at every point `x ∈ K` with `‖d x‖ ≤ δ`, every point within `δ` of `A x` lies in `O`. -/
theorem IsCompact.exists_pos_forall_mem_of_norm_le {X F Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [PseudoMetricSpace Y] {K : Set X} (hK : IsCompact K) {d : X → F}
    {A : X → Y} (hd : ContinuousOn d K) (hA : ContinuousOn A K) {O : Set Y} (hO : IsOpen O)
    (h : ∀ x ∈ K, d x = 0 → A x ∈ O) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, ‖d x‖ ≤ δ → dist y (A x) ≤ δ → y ∈ O := by
  -- The complement `S` of `O` is closed; if it is empty there is nothing to prove.
  set S : Set Y := Oᶜ
  have hS : IsClosed S := hO.isClosed_compl
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · exact ⟨1, one_pos, fun x _ y _ _ ↦ by simp [compl_empty_iff.1 hSe]⟩
  -- `φ x` is positive on `K`: at a zero of `d` the point `A x` lies outside `S`.
  set φ : X → ℝ := fun x ↦ ‖d x‖ + infDist (A x) S
  have hφ : ContinuousOn φ K := hd.norm.add ((continuous_infDist_pt S).comp_continuousOn hA)
  have hpos (x : X) (hx : x ∈ K) : 0 < φ x := by
    by_cases h₀ : d x = 0
    · have hx' := (hS.notMem_iff_infDist_pos hSne).1 fun hxS ↦ hxS (h x hx h₀)
      simpa [φ, h₀] using hx'
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.2 h₀) infDist_nonneg
  -- By compactness, `φ` has a positive lower bound `m` on `K`.
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' hφ hpos
  -- If `‖d x‖ ≤ m / 3`, then `A x` is at distance at least `2m / 3` from `S`, so a point of `S`
  -- cannot lie within `m / 3` of it.
  refine ⟨m / 3, by positivity, fun x hx y hdx hy ↦ ?_⟩
  by_contra hyS
  have hinf : infDist (A x) S ≤ dist y (A x) :=
    (infDist_le_dist_of_mem (hyS : y ∈ S)).trans_eq (dist_comm _ _)
  linarith [hmK x hx]

open Metric in
/-- The inverse distance to a closed set is bounded on a compact set disjoint from it. -/
theorem IsCompact.exists_forall_inv_infEDist_le {X : Type*} [PseudoEMetricSpace X] {L s : Set X}
    (hL : IsCompact L) (hs : IsClosed s) (hLs : Disjoint L s) :
    ∃ C : ℝ≥0, ∀ x ∈ L, (infEDist x s)⁻¹ ≤ C := by
  obtain ⟨r, hr, hrL⟩ := exists_pos_forall_lt_edist hL hs hLs
  refine ⟨r⁻¹, fun x hx ↦ ?_⟩
  have hle : (r : ℝ≥0∞) ≤ infEDist x s := le_infEDist.2 fun y hy ↦ (hrL x hx y hy).le
  rw [ENNReal.coe_inv hr.ne']
  exact ENNReal.inv_le_inv.2 hle

/-- A function that is continuous on a compact set `K` takes the value `y` on `K` if and only if its
values at the points of a dense family in `K` come arbitrarily close to `y`. -/
theorem IsCompact.iInf_edist_eq_zero_iff {X Y ι : Type*} [TopologicalSpace X] [EMetricSpace Y]
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) {d : ι → K}
    (hd : DenseRange d) (y : Y) : ⨅ i, edist y (f (d i)) = 0 ↔ ∃ x ∈ K, f x = y := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hg : Continuous (K.domRestrict f) := hf.domRestrict
  have hcl : closure (range fun i ↦ f (d i)) = range (K.domRestrict f) := by
    have h := image_closure_of_isCompact (s := range d) (hd.closure_range ▸ isCompact_univ)
      hg.continuousOn
    rw [hd.closure_range, image_univ, ← range_comp] at h
    exact h.symm
  have hinf : ⨅ i, edist y (f (d i)) = Metric.infEDist y (range fun i ↦ f (d i)) := by
    rw [Metric.infEDist, iInf_range]
  rw [hinf, ← Metric.mem_closure_iff_infEDist_zero, hcl, range_domRestrict, mem_image]

/-- For an isometry `ι : Z → E` of a nonempty space, a dense set `D ⊆ Z`, every `y : E` and every
`r > 0`, there is `z ∈ D` with `dist s z ≤ 2 * dist (ι s) y + r` for every `s : Z`. -/
theorem Isometry.exists_mem_dist_le_two_mul_dist_add {Z E : Type*} [PseudoMetricSpace Z]
    [PseudoMetricSpace E] [Nonempty Z] {ι : Z → E} (hι : Isometry ι) {D : Set Z} (hD : Dense D)
    (y : E) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ D, ∀ s, dist s z ≤ 2 * dist (ι s) y + r := by
  obtain ⟨_, ⟨s₀, rfl⟩, hs₀⟩ := (Metric.infDist_lt_iff (range_nonempty ι)).1
    (lt_add_of_pos_right (Metric.infDist y (range ι)) (half_pos hr))
  obtain ⟨z, hzD, hz⟩ := hD.exists_dist_lt s₀ (half_pos hr)
  refine ⟨z, hzD, fun s ↦ ?_⟩
  have h₁ := dist_triangle s s₀ z
  have h₂ := hι.dist_eq s s₀
  have h₃ := dist_triangle (ι s) y (ι s₀)
  have h₄ : Metric.infDist y (range ι) ≤ dist (ι s) y := by
    rw [dist_comm]
    exact Metric.infDist_le_dist_of_mem (mem_range_self s)
  linarith

open Metric Set in
/-- The extended distance of a real point from a lower half-line is its positive excess
above the endpoint. -/
@[simp] theorem Real.infEDist_Iic (c x : ℝ) :
    infEDist x (Iic c) = ENNReal.ofReal (x - c) := by
  by_cases h : x ≤ c
  · rw [infEDist_zero_of_mem h, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h)]
  refine le_antisymm ?_ (le_infEDist.mpr fun y hy ↦ ?_)
  · simpa [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      using infEDist_le_edist_of_mem (x := x) (mem_Iic.mpr (le_refl c))
  · rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal ((sub_le_sub_left hy x).trans (le_abs_self _))
