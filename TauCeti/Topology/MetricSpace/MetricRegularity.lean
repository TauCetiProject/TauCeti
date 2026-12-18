/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Metric regularity and the Aubin property

A set-valued map `F : X → Set Y` is *metrically regular* at `x₀` for `y₀ ∈ F x₀` with modulus
`κ` when, for `(x, y)` near `(x₀, y₀)`, the distance from `x` to the solution set
`F⁻¹ y = {x' | y ∈ F x'}` is at most `κ` times the residual `d(y, F x)`. A set-valued map
`S : Y → Set X` has the *Aubin property* at `y₀` for `x₀ ∈ S y₀` with modulus `κ` when there are
neighbourhoods `U` of `x₀` and `V` of `y₀` such that every point of `S y' ∩ U` lies within
`κ d(y', y)` of `S y`, for all `y, y' ∈ V`.

Distances to sets are the extended distances `Metric.infEDist`, so that the distance to the empty
set is `⊤`, and the moduli are in `ℝ≥0`. Since `0 * ⊤ = 0` in `ℝ≥0∞`, the modulus `0` is
degenerate: for `F 0 = ℝ` and `F x = ∅` otherwise, the inverse `F⁻¹ y = {0}` has the Aubin
property with modulus `0`, but `F` is not metrically regular with modulus `0`.

## Main definitions

* `TauCeti.MetricallyRegularAt F x₀ y₀ κ`: metric regularity of `F` at `x₀` for `y₀` with
  modulus `κ`.
* `TauCeti.HasAubinPropertyAt S y₀ x₀ κ`: the Aubin property of `S` at `y₀` for `x₀` with
  modulus `κ`.

## Main results

* `TauCeti.MetricallyRegularAt.hasAubinPropertyAt`: metric regularity of `F` gives the Aubin
  property of its inverse with the same modulus.
* `TauCeti.HasAubinPropertyAt.metricallyRegularAt`: conversely, for a positive modulus, the Aubin
  property of the inverse gives metric regularity with the same modulus.
* `TauCeti.metricallyRegularAt_iff_hasAubinPropertyAt`: for `0 < κ`, metric regularity of `F` is
  equivalent to the Aubin property of its inverse, with the same modulus.
* `TauCeti.MetricallyRegularAt.mem_interior_iUnion`: the reference value of a metrically regular
  map is an interior point of its range.
* `TauCeti.MetricallyRegularAt.exists_dist_lt`: on pseudometric spaces, metric regularity as
  removal of residuals by moving the point less than `k` times the residual, for any `k > κ`.

The results hold on pseudo-extended-metric spaces, except the last one, which is stated with real
distances.

## References

* A. L. Dontchev and R. T. Rockafellar, *Implicit Functions and Solution Mappings: A View from
  Variational Analysis*, Springer, 2009, §3E, pp. 159 and 164, Theorem 3E.6, p. 165, and
  Theorem 5A.3, p. 255.
* A. D. Ioffe, *Variational Analysis of Regular Mappings: Theory and Applications*, Springer,
  2017, Proposition 2.10, p. 43.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998, Definition 9.36,
  pp. 376–377.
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

end TauCeti
