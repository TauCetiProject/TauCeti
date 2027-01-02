/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Metric regularity, the Aubin property and linear openness

A set-valued map `F : X → Set Y` is *metrically regular* at `x₀` for `y₀ ∈ F x₀` with modulus
`κ` when, for `(x, y)` near `(x₀, y₀)`, the distance from `x` to the solution set
`F⁻¹ y = {x' | y ∈ F x'}` is at most `κ` times the residual `d(y, F x)`. A set-valued map
`S : Y → Set X` has the *Aubin property* at `y₀` for `x₀ ∈ S y₀` with modulus `κ` when there are
neighbourhoods `U` of `x₀` and `V` of `y₀` such that every point of `S y' ∩ U` lies within
`κ d(y', y)` of `S y`, for all `y, y' ∈ V`. The map `F` is *linearly open* at `x₀` for `y₀` with
modulus `κ` when, around every point `(x, y)` of its graph near `(x₀, y₀)`, the image under `F` of
the ball of radius `κ ε` about `x` contains the points near `y₀` of the ball of radius `ε` about
`y`, for every `ε > 0`. For a positive modulus the three properties are equivalent: metric
regularity of `F` is a distance estimate for the solutions of `y ∈ F x`, the Aubin property is a
Lipschitz property of the solution map, and linear openness is the covering form, in which
openness theorems such as the Robinson–Ursescu theorem produce it.

Distances to sets are the extended distances `Metric.infEDist`, so that the distance to the empty
set is `⊤`, and the moduli are in `ℝ≥0`. Since `0 * ⊤ = 0` in `ℝ≥0∞`, the modulus `0` is
degenerate: for `F 0 = ℝ` and `F x = ∅` otherwise, the inverse `F⁻¹ y = {0}` has the Aubin
property with modulus `0`, but `F` is not metrically regular with modulus `0`.

## Main definitions

* `TauCeti.MetricallyRegularAt F x₀ y₀ κ`: metric regularity of `F` at `x₀` for `y₀` with
  modulus `κ`.
* `TauCeti.HasAubinPropertyAt S y₀ x₀ κ`: the Aubin property of `S` at `y₀` for `x₀` with
  modulus `κ`.
* `TauCeti.LinearlyOpenAt F x₀ y₀ κ`: linear openness of `F` at `x₀` for `y₀` with modulus `κ`.

## Main results

* `TauCeti.MetricallyRegularAt.hasAubinPropertyAt`: metric regularity of `F` gives the Aubin
  property of its inverse with the same modulus.
* `TauCeti.HasAubinPropertyAt.metricallyRegularAt`: conversely, for a positive modulus, the Aubin
  property of the inverse gives metric regularity with the same modulus.
* `TauCeti.metricallyRegularAt_iff_hasAubinPropertyAt`: for `0 < κ`, metric regularity of `F` is
  equivalent to the Aubin property of its inverse, with the same modulus.
* `TauCeti.MetricallyRegularAt.mem_interior_iUnion`: the reference value of a metrically regular
  map is an interior point of its range.
* `TauCeti.LinearlyOpenAt.pos`: the modulus of linear openness is positive.
* `TauCeti.LinearlyOpenAt.metricallyRegularAt`: linear openness gives metric regularity with the
  same modulus.
* `TauCeti.linearlyOpenAt_iff_metricallyRegularAt`,
  `TauCeti.linearlyOpenAt_iff_hasAubinPropertyAt`: for `0 < κ`, linear openness of `F` is
  equivalent to its metric regularity and to the Aubin property of its inverse, with the same
  modulus.
* `TauCeti.linearlyOpenAt_iff_exists_forall_lt`: linear openness only needs to be checked for
  radii below some positive bound.
* `TauCeti.MetricallyRegularAt.exists_dist_lt`: on pseudometric spaces, metric regularity as
  removal of residuals by moving the point less than `k` times the residual, for any `k > κ`.
* `TauCeti.exists_forall_mul_dist_lt_of_not_metricallyRegularAt`: on pseudometric spaces, failure of
  metric regularity with a positive modulus gives nearby points whose solutions are all far away.

The results hold on pseudo-extended-metric spaces, except the last two, which are stated with real
distances.

## References

* A. L. Dontchev and R. T. Rockafellar, *Implicit Functions and Solution Mappings: A View from
  Variational Analysis*, Springer, 2009, §3E, pp. 159 and 164, Theorem 3E.6, p. 165, and
  Theorem 5A.3, p. 255.
* A. D. Ioffe, *Variational Analysis of Regular Mappings: Theory and Applications*, Springer,
  2017, Proposition 2.10, p. 43.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998, Definition 9.36,
  pp. 376–377, and Theorem 9.43(c), p. 386.
-/

public section

open Filter Set Topology Metric
open scoped NNReal ENNReal

namespace TauCeti

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Metric regularity of `F` at `x₀` for `y₀ ∈ F x₀` with modulus `κ`: for `(x, y)` near
`(x₀, y₀)`, the extended distance from `x` to the solution set `{x' | y ∈ F x'}` is at most `κ`
times the extended residual `infEDist y (F x)`. -/
def MetricallyRegularAt (F : X → Set Y) (x₀ : X) (y₀ : Y) (κ : ℝ≥0) : Prop :=
  y₀ ∈ F x₀ ∧ ∀ᶠ p in 𝓝 (x₀, y₀),
    infEDist p.1 {x | p.2 ∈ F x} ≤ κ * infEDist p.2 (F p.1)

/-- The Aubin property of `S` at `y₀` for `x₀ ∈ S y₀` with modulus `κ`: there are neighbourhoods
`U` of `x₀` and `V` of `y₀` such that, for `y, y' ∈ V`, every point of `S y' ∩ U` lies within
extended distance `κ * edist y' y` of `S y`. -/
def HasAubinPropertyAt (S : Y → Set X) (y₀ : Y) (x₀ : X) (κ : ℝ≥0) : Prop :=
  x₀ ∈ S y₀ ∧ ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 y₀, ∀ y ∈ V, ∀ y' ∈ V, ∀ x ∈ S y' ∩ U,
    infEDist x (S y) ≤ κ * edist y' y

variable {F : X → Set Y} {S : Y → Set X} {x₀ : X} {y₀ : Y} {κ κ' : ℝ≥0}

/-- Unfolding lemma for `MetricallyRegularAt`. -/
theorem metricallyRegularAt_def :
    MetricallyRegularAt F x₀ y₀ κ ↔ y₀ ∈ F x₀ ∧ ∀ᶠ p in 𝓝 (x₀, y₀),
      infEDist p.1 {x | p.2 ∈ F x} ≤ κ * infEDist p.2 (F p.1) :=
  Iff.rfl

/-- Unfolding lemma for `HasAubinPropertyAt`. -/
theorem hasAubinPropertyAt_def :
    HasAubinPropertyAt S y₀ x₀ κ ↔ x₀ ∈ S y₀ ∧ ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 y₀, ∀ y ∈ V, ∀ y' ∈ V,
      ∀ x ∈ S y' ∩ U, infEDist x (S y) ≤ κ * edist y' y :=
  Iff.rfl

/-- The reference point of a metrically regular map lies on its graph. -/
theorem MetricallyRegularAt.mem (h : MetricallyRegularAt F x₀ y₀ κ) : y₀ ∈ F x₀ :=
  h.1

/-- The estimate of metric regularity holds near the reference point. -/
theorem MetricallyRegularAt.eventually_infEDist_le (h : MetricallyRegularAt F x₀ y₀ κ) :
    ∀ᶠ p in 𝓝 (x₀, y₀), infEDist p.1 {x | p.2 ∈ F x} ≤ κ * infEDist p.2 (F p.1) :=
  h.2

/-- If `F` is metrically regular at `x₀` for `y₀`, then `y₀` is an interior point of the range
`⋃ x, F x`: near `y₀`, the distance from `x₀` to `{x | y ∈ F x}` is finite. -/
theorem MetricallyRegularAt.mem_interior_iUnion (h : MetricallyRegularAt F x₀ y₀ κ) :
    y₀ ∈ interior (⋃ x, F x) := by
  rw [mem_interior_iff_mem_nhds]
  have hy : Tendsto (fun y => (x₀, y)) (𝓝 y₀) (𝓝 (x₀, y₀)) :=
    (continuous_const.prodMk continuous_id).tendsto' y₀ _ rfl
  filter_upwards [hy.eventually h.eventually_infEDist_le, eball_mem_nhds y₀ one_pos]
    with y hreg hy1
  have hfin : infEDist x₀ {x | y ∈ F x} ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top
    ENNReal.coe_ne_top ((infEDist_le_edist_of_mem h.mem).trans_lt
      ((mem_eball.1 hy1).trans ENNReal.one_lt_top)).ne) hreg
  obtain ⟨x, hx⟩ : {x | y ∈ F x}.Nonempty :=
    ne_empty_iff_nonempty.1 fun he => hfin (by rw [he, infEDist_empty])
  exact mem_iUnion.2 ⟨x, hx⟩

/-- The reference point of a map with the Aubin property lies on its graph. -/
theorem HasAubinPropertyAt.mem (h : HasAubinPropertyAt S y₀ x₀ κ) : x₀ ∈ S y₀ :=
  h.1

/-- Metric regularity with modulus `κ` implies metric regularity with every larger modulus. -/
theorem MetricallyRegularAt.mono (h : MetricallyRegularAt F x₀ y₀ κ) (hκ : κ ≤ κ') :
    MetricallyRegularAt F x₀ y₀ κ' :=
  ⟨h.1, h.2.mono fun _ hp => hp.trans (by gcongr)⟩

/-- The Aubin property with modulus `κ` implies the Aubin property with every larger modulus. -/
theorem HasAubinPropertyAt.mono (h : HasAubinPropertyAt S y₀ x₀ κ) (hκ : κ ≤ κ') :
    HasAubinPropertyAt S y₀ x₀ κ' := by
  obtain ⟨hx₀, U, hU, V, hV, hUV⟩ := h
  exact ⟨hx₀, U, hU, V, hV, fun y hy y' hy' x hx => (hUV y hy y' hy' x hx).trans (by gcongr)⟩

/-- Metric regularity of `F` at `x₀` for `y₀` with modulus `κ` gives the Aubin property of the
inverse `y ↦ {x | y ∈ F x}` at `y₀` for `x₀` with the same modulus. -/
theorem MetricallyRegularAt.hasAubinPropertyAt (h : MetricallyRegularAt F x₀ y₀ κ) :
    HasAubinPropertyAt (fun y => {x | y ∈ F x}) y₀ x₀ κ := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h.2
  refine ⟨h.1, U, hU, V, hV, fun y hy y' _ x hx => ?_⟩
  calc infEDist x {x | y ∈ F x} ≤ κ * infEDist y (F x) := hUV (mk_mem_prod hx.2 hy)
    _ ≤ κ * edist y' y := by
      rw [edist_comm]
      gcongr
      exact infEDist_le_edist_of_mem hx.1

/-- For a positive modulus `κ`, the Aubin property of the inverse `y ↦ {x | y ∈ F x}` at `y₀`
for `x₀` with modulus `κ` gives metric regularity of `F` at `x₀` for `y₀` with the same
modulus. -/
theorem HasAubinPropertyAt.metricallyRegularAt
    (h : HasAubinPropertyAt (fun y => {x | y ∈ F x}) y₀ x₀ κ) (hκ : 0 < κ) :
    MetricallyRegularAt F x₀ y₀ κ := by
  obtain ⟨hx₀, U, hU, V, hV, hUV⟩ := h
  obtain ⟨ρ, hρ, hρU⟩ := EMetric.mem_nhds_iff.1 hU
  obtain ⟨ε, hε, hεV⟩ := EMetric.mem_nhds_iff.1 hV
  have hκ0 : (κ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hκ.ne'
  have hδ : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  refine ⟨hx₀, eventually_of_mem (prod_mem_nhds
    (eball_mem_nhds x₀ (lt_min hρ (ENNReal.mul_pos hκ0 hδ.ne'))) (eball_mem_nhds y₀ hδ)) ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_eball, lt_min_iff] at hx hy
  have hyV : y ∈ V := hεV (hy.trans_le (le_add_self.trans_eq (ENNReal.add_thirds ε)))
  -- Through `x₀ ∈ F⁻¹ y₀`, the distance from `x` to `F⁻¹ y` is at most `2 κ ε / 3`.
  have hfar : infEDist x {x | y ∈ F x} ≤ κ * (ε / 3) + κ * (ε / 3) :=
    calc infEDist x {x | y ∈ F x} ≤ infEDist x₀ {x | y ∈ F x} + edist x x₀ :=
          infEDist_le_infEDist_add_edist
      _ ≤ κ * edist y₀ y + κ * (ε / 3) :=
          add_le_add (hUV y hyV y₀ (mem_of_mem_nhds hV) x₀ ⟨hx₀, mem_of_mem_nhds hU⟩) hx.2.le
      _ ≤ κ * (ε / 3) + κ * (ε / 3) := by
          rw [edist_comm]
          gcongr
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hκ0) (Or.inl ENNReal.coe_ne_top)]
  refine le_infEDist.2 fun y' hy' => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hκ0) (Or.inl ENNReal.coe_ne_top), mul_comm, edist_comm]
  by_cases hy'V : y' ∈ V
  · exact hUV y hyV y' hy'V x ⟨hy', hρU hx.1⟩
  -- If `y' ∉ V`, then `edist y' y ≥ 2 ε / 3`, and the bound through `x₀` applies.
  refine hfar.trans ?_
  rw [← mul_add]
  gcongr
  by_contra hlt
  refine hy'V (hεV ?_)
  rw [mem_eball]
  exact ((edist_triangle y' y y₀).trans_lt (ENNReal.add_lt_add (not_le.1 hlt) hy)).trans_eq
    (ENNReal.add_thirds ε)

/-- For a positive modulus `κ`, `F` is metrically regular at `x₀` for `y₀` with modulus `κ` if
and only if its inverse `y ↦ {x | y ∈ F x}` has the Aubin property at `y₀` for `x₀` with
modulus `κ`. -/
theorem metricallyRegularAt_iff_hasAubinPropertyAt (hκ : 0 < κ) :
    MetricallyRegularAt F x₀ y₀ κ ↔ HasAubinPropertyAt (fun y => {x | y ∈ F x}) y₀ x₀ κ :=
  ⟨MetricallyRegularAt.hasAubinPropertyAt, fun h => h.metricallyRegularAt hκ⟩

/-! ### Linear openness -/

/-- Linear openness of `F` at `x₀` for `y₀ ∈ F x₀` with modulus `κ`: there are neighbourhoods
`U` of `x₀` and `V` of `y₀` such that, for every `x ∈ U`, every `y ∈ F x ∩ V` and every
`ε > 0`, each point of `V` within extended distance `ε` of `y` lies in `F x'` for some `x'`
within extended distance `κ * ε` of `x`. In other words, the image under `F` of the ball of
radius `κ * ε` about `x` contains the part in `V` of the ball of radius `ε` about `y`. -/
def LinearlyOpenAt (F : X → Set Y) (x₀ : X) (y₀ : Y) (κ : ℝ≥0) : Prop :=
  y₀ ∈ F x₀ ∧ ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 y₀, ∀ x ∈ U, ∀ y ∈ F x ∩ V, ∀ ε : ℝ≥0∞, 0 < ε →
    eball y ε ∩ V ⊆ ⋃ x' ∈ eball x (κ * ε), F x'

/-- Unfolding lemma for `LinearlyOpenAt`. -/
theorem linearlyOpenAt_def :
    LinearlyOpenAt F x₀ y₀ κ ↔ y₀ ∈ F x₀ ∧ ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 y₀, ∀ x ∈ U, ∀ y ∈ F x ∩ V,
      ∀ ε : ℝ≥0∞, 0 < ε → eball y ε ∩ V ⊆ ⋃ x' ∈ eball x (κ * ε), F x' :=
  Iff.rfl

/-- The reference point of a linearly open map lies on its graph. -/
theorem LinearlyOpenAt.mem (h : LinearlyOpenAt F x₀ y₀ κ) : y₀ ∈ F x₀ :=
  h.1

/-- Linear openness with modulus `κ` implies linear openness with every larger modulus. -/
theorem LinearlyOpenAt.mono (h : LinearlyOpenAt F x₀ y₀ κ) (hκ : κ ≤ κ') :
    LinearlyOpenAt F x₀ y₀ κ' := by
  obtain ⟨hy₀, U, hU, V, hV, hUV⟩ := h
  refine ⟨hy₀, U, hU, V, hV, fun x hx y hy ε hε => (hUV x hx y hy ε hε).trans ?_⟩
  exact biUnion_subset_biUnion_left (eball_subset_eball (by gcongr))

/-- The modulus of linear openness is positive: with modulus `0` the ball about `x₀` that should
cover a neighbourhood of `y₀` in the graph is empty. -/
theorem LinearlyOpenAt.pos (h : LinearlyOpenAt F x₀ y₀ κ) : 0 < κ := by
  obtain ⟨hy₀, U, hU, V, hV, hUV⟩ := h
  rw [pos_iff_ne_zero]
  rintro rfl
  simpa using hUV x₀ (mem_of_mem_nhds hU) y₀ ⟨hy₀, mem_of_mem_nhds hV⟩ 1 one_pos
    ⟨mem_eball_self one_pos, mem_of_mem_nhds hV⟩

/-- Linear openness of `F` at `x₀` for `y₀` with modulus `κ` gives the Aubin property of the
inverse `y ↦ {x | y ∈ F x}` at `y₀` for `x₀` with the same modulus. -/
theorem LinearlyOpenAt.hasAubinPropertyAt (h : LinearlyOpenAt F x₀ y₀ κ) :
    HasAubinPropertyAt (fun y => {x | y ∈ F x}) y₀ x₀ κ := by
  have hκ0 : (κ : ℝ≥0∞) ≠ 0 := by exact_mod_cast h.pos.ne'
  obtain ⟨hy₀, U, hU, V, hV, hUV⟩ := h
  refine ⟨hy₀, U, hU, V, hV, fun y hy y' hy' x hx => le_of_forall_gt_imp_ge_of_dense fun c hc => ?_⟩
  -- The radius `ε = c / κ` exceeds `edist y' y`, so `y` is reached from within `κ ε ≤ c` of `x`.
  have hε : edist y' y < c / κ := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hκ0) (Or.inl ENNReal.coe_ne_top), mul_comm]
  obtain ⟨x', hx', hyx'⟩ := mem_iUnion₂.1
    (hUV x hx.2 y' ⟨hx.1, hy'⟩ (c / κ) hε.pos ⟨mem_eball'.2 hε, hy⟩)
  exact (infEDist_le_edist_of_mem (s := {x | y ∈ F x}) hyx').trans
    ((mem_eball'.1 hx').le.trans ENNReal.mul_div_le)

/-- A linearly open map is metrically regular with the same modulus. -/
theorem LinearlyOpenAt.metricallyRegularAt (h : LinearlyOpenAt F x₀ y₀ κ) :
    MetricallyRegularAt F x₀ y₀ κ :=
  h.hasAubinPropertyAt.metricallyRegularAt h.pos

/-- For a positive modulus `κ`, a map metrically regular with modulus `κ` is linearly open with
the same modulus. -/
theorem MetricallyRegularAt.linearlyOpenAt (h : MetricallyRegularAt F x₀ y₀ κ) (hκ : 0 < κ) :
    LinearlyOpenAt F x₀ y₀ κ := by
  have hκ0 : (κ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hκ.ne'
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h.2
  refine ⟨h.1, U, hU, V, hV, fun x hx y hy ε _ y' hy' => mem_iUnion₂.2 ?_⟩
  have hlt : infEDist x {x | y' ∈ F x} < κ * ε := calc
    _ ≤ κ * infEDist y' (F x) := hUV (mk_mem_prod hx hy'.2)
    _ ≤ κ * edist y' y := by gcongr; exact infEDist_le_edist_of_mem hy.1
    _ < κ * ε := ENNReal.mul_lt_mul_right hκ0 ENNReal.coe_ne_top (mem_eball.1 hy'.1)
  obtain ⟨x', hx', hxx'⟩ := infEDist_lt_iff.1 hlt
  exact ⟨x', mem_eball'.2 hxx', hx'⟩

/-- For a positive modulus `κ`, `F` is linearly open at `x₀` for `y₀` with modulus `κ` if and
only if it is metrically regular there with modulus `κ`. -/
theorem linearlyOpenAt_iff_metricallyRegularAt (hκ : 0 < κ) :
    LinearlyOpenAt F x₀ y₀ κ ↔ MetricallyRegularAt F x₀ y₀ κ :=
  ⟨LinearlyOpenAt.metricallyRegularAt, fun h => h.linearlyOpenAt hκ⟩

/-- For a positive modulus `κ`, `F` is linearly open at `x₀` for `y₀` with modulus `κ` if and
only if its inverse `y ↦ {x | y ∈ F x}` has the Aubin property at `y₀` for `x₀` with
modulus `κ`. -/
theorem linearlyOpenAt_iff_hasAubinPropertyAt (hκ : 0 < κ) :
    LinearlyOpenAt F x₀ y₀ κ ↔ HasAubinPropertyAt (fun y => {x | y ∈ F x}) y₀ x₀ κ := by
  rw [linearlyOpenAt_iff_metricallyRegularAt hκ, metricallyRegularAt_iff_hasAubinPropertyAt hκ]

/-- Linear openness only needs to be checked for small radii: it holds as soon as the covering
property of `LinearlyOpenAt` holds for all radii `ε` below some `δ > 0`. -/
theorem linearlyOpenAt_iff_exists_forall_lt :
    LinearlyOpenAt F x₀ y₀ κ ↔ y₀ ∈ F x₀ ∧ ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 y₀, ∃ δ > 0, ∀ x ∈ U,
      ∀ y ∈ F x ∩ V, ∀ ε : ℝ≥0∞, 0 < ε → ε < δ →
        eball y ε ∩ V ⊆ ⋃ x' ∈ eball x (κ * ε), F x' := by
  refine ⟨fun ⟨hy₀, U, hU, V, hV, hUV⟩ =>
    ⟨hy₀, U, hU, V, hV, 1, one_pos, fun x hx y hy ε hε _ => hUV x hx y hy ε hε⟩, ?_⟩
  rintro ⟨hy₀, U, hU, V, hV, δ, hδ, hUV⟩
  -- Shrink `V` to diameter less than `δ`; then every radius reduces to one below `δ`.
  refine ⟨hy₀, U, hU, V ∩ eball y₀ (δ / 2),
    inter_mem hV (eball_mem_nhds y₀ (ENNReal.half_pos hδ.ne')), fun x hx y hy ε _ y' hy' => ?_⟩
  have hyy' : edist y' y < δ := calc
    edist y' y ≤ edist y' y₀ + edist y₀ y := edist_triangle _ _ _
    _ < δ / 2 + δ / 2 := ENNReal.add_lt_add (mem_eball.1 hy'.2.2) (mem_eball'.1 hy.2.2)
    _ = δ := ENNReal.add_halves δ
  obtain ⟨η, hη, hηε⟩ := exists_between (lt_min (mem_eball.1 hy'.1) hyy')
  rw [lt_min_iff] at hηε
  have hmem := hUV x hx y ⟨hy.1, hy.2.1⟩ η hη.pos hηε.2 ⟨mem_eball.2 hη, hy'.2.1⟩
  exact biUnion_subset_biUnion_left (eball_subset_eball (by gcongr; exact hηε.1.le)) hmem

end TauCeti

namespace TauCeti

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {F : X → Set Y} {x₀ : X}
  {y₀ : Y} {κ : ℝ≥0}

/-- A metrically regular map with modulus `κ` admits, for every `k > κ`, a radius `b` such that
near `(x₀, y₀)` any residual `dist v w < t` with `w ∈ F u` is removed by moving `u` less than
`k t`. -/
theorem MetricallyRegularAt.exists_dist_lt (hF : MetricallyRegularAt F x₀ y₀ κ) {k : ℝ}
    (hk : κ < k) :
    ∃ b > 0, ∀ u ∈ ball x₀ b, ∀ v ∈ ball y₀ b, ∀ t > 0, (∃ w ∈ F u, dist v w < t) →
      ∃ u', v ∈ F u' ∧ dist u u' < k * t := by
  obtain ⟨b, hb, hreg⟩ := Metric.eventually_nhds_iff.1 hF.eventually_infEDist_le
  refine ⟨b, hb, fun u hu v hv t ht ⟨w, hw, hvw⟩ ↦ ?_⟩
  have hD : infEDist v (F u) < ENNReal.ofReal t :=
    infEDist_lt_iff.2 ⟨w, hw, edist_lt_ofReal.2 hvw⟩
  have huv := hreg (y := (u, v)) (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨mem_ball.1 hu, mem_ball.1 hv⟩)
  have hlt : infEDist u {x | v ∈ F x} < ENNReal.ofReal (k * t) := calc
    _ ≤ κ * infEDist v (F u) := huv
    _ ≤ κ * ENNReal.ofReal t := by gcongr
    _ = ENNReal.ofReal (κ * t) := by
      rw [ENNReal.ofReal_mul κ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ < ENNReal.ofReal (k * t) := (ENNReal.ofReal_lt_ofReal_iff
      (mul_pos (κ.coe_nonneg.trans_lt hk) ht)).2 (mul_lt_mul_of_pos_right hk ht)
  obtain ⟨u', hu', huu'⟩ := infEDist_lt_iff.1 hlt
  exact ⟨u', hu', edist_lt_ofReal.1 huu'⟩

/-- If `F` is not metrically regular at `x₀` for `y₀ ∈ F x₀` with the positive modulus `κ`, then
arbitrarily near `x₀` and `y₀` there are points `x`, `y ∈ F x` and `z` such that every solution `x'`
of `z ∈ F x'` has distance more than `κ * dist y z` from `x`. -/
theorem exists_forall_mul_dist_lt_of_not_metricallyRegularAt (hκ : 0 < κ)
    (hy₀ : y₀ ∈ F x₀) (h : ¬MetricallyRegularAt F x₀ y₀ κ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ x ∈ ball x₀ ρ, ∃ y ∈ ball y₀ ρ, ∃ z ∈ ball y₀ ρ, y ∈ F x ∧
      ∀ x', z ∈ F x' → κ * dist y z < dist x x' := by
  rw [metricallyRegularAt_iff_hasAubinPropertyAt hκ, hasAubinPropertyAt_def, not_and] at h
  have h' := h hy₀
  push Not at h'
  obtain ⟨z, hz, y, hy, x, ⟨hxy, hx⟩, hlt⟩ := h' _ (ball_mem_nhds x₀ hρ) _ (ball_mem_nhds y₀ hρ)
  refine ⟨x, hx, y, hy, z, hz, hxy, fun x' hx' ↦ ?_⟩
  have := hlt.trans_le (infEDist_le_edist_of_mem (s := {x | z ∈ F x}) hx')
  rw [eDist_nnDist, eDist_nnDist] at this
  exact_mod_cast this

end TauCeti
