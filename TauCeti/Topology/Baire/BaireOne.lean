/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Functions of the first Baire class

A function `f : X → Y` between topological spaces is of the first Baire class when it is the
pointwise limit of a sequence of continuous functions.

## Main definitions

* `TauCeti.IsBaireOne f`: `f` is a pointwise limit of a sequence of continuous functions.

## Main results

* `TauCeti.IsBaireOne.setOf_continuousAt_mem_residual` (**Baire's continuity theorem**): the
  points of continuity of a function of the first Baire class into a pseudometric space form a
  residual set. No hypothesis on the domain is needed.
* `TauCeti.isBaireOne_indicator_singleton`: the indicator of `{0}` on `ℝ` is of the first Baire
  class, as the limit of the tents `max 0 (1 - (n + 1) |x|)`.
* `TauCeti.not_isBaireOne_indicator_rat`: the indicator of `ℚ` on `ℝ` is not of the first Baire
  class, since it is continuous nowhere.

## Method

For Baire's theorem, fix `ε > 0` and continuous `gₙ → f`. The sets
`F_N = {x | dist (gₘ x) (gₙ x) ≤ ε for all m, n ≥ N}` are closed and cover the space, so the
union of their frontiers is meagre, and on the interior of `F_N` the function `f` is within `ε`
of the continuous `g_N`. Hence the oscillation of `f` is at most `3 ε` off a meagre set.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, §24.A, p. 190, and Theorem (24.14), p. 193.
* J. C. Oxtoby, *Measure and Category*, 2nd ed., Springer, 1980, Theorem 7.3.
-/

public section

open Filter Topology Set

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X]

/-- A function of the first Baire class: a pointwise limit of a sequence of continuous
functions. -/
def IsBaireOne [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∃ g : ℕ → X → Y, (∀ n, Continuous (g n)) ∧ ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))

/-- The defining property of `TauCeti.IsBaireOne`. -/
theorem isBaireOne_iff [TopologicalSpace Y] {f : X → Y} :
    IsBaireOne f ↔
      ∃ g : ℕ → X → Y, (∀ n, Continuous (g n)) ∧ ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) :=
  Iff.rfl

/-- A continuous function is of the first Baire class. -/
theorem _root_.Continuous.isBaireOne [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) :
    IsBaireOne f :=
  ⟨fun _ ↦ f, fun _ ↦ hf, fun _ ↦ tendsto_const_nhds⟩

/-- A function of the first Baire class composed on the left with a continuous function is of
the first Baire class. -/
theorem _root_.Continuous.comp_isBaireOne [TopologicalSpace Y] {Z : Type*} [TopologicalSpace Z]
    {h : Y → Z} {f : X → Y} (hh : Continuous h) (hf : IsBaireOne f) : IsBaireOne (h ∘ f) := by
  obtain ⟨g, hg, hlim⟩ := hf
  exact ⟨fun n ↦ h ∘ g n, fun n ↦ hh.comp (hg n), fun x ↦ (hh.tendsto _).comp (hlim x)⟩

/-- A function of the first Baire class composed on the right with a continuous function is of
the first Baire class. -/
theorem IsBaireOne.comp_continuous [TopologicalSpace Y] {W : Type*} [TopologicalSpace W]
    {f : X → Y} {h : W → X} (hf : IsBaireOne f) (hh : Continuous h) : IsBaireOne (f ∘ h) := by
  obtain ⟨g, hg, hlim⟩ := hf
  exact ⟨fun n ↦ g n ∘ h, fun n ↦ (hg n).comp hh, fun x ↦ hlim (h x)⟩

/-- For a pointwise limit `f` of continuous functions into a pseudometric space and `ε > 0`, the
points at which `f` stays within `3 ε` of its value on a neighbourhood form a residual set. -/
private theorem eventually_dist_le_mem_residual [PseudoMetricSpace Y] {f : X → Y}
    {g : ℕ → X → Y} (hg : ∀ n, Continuous (g n))
    (hlim : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) {ε : ℝ} (hε : 0 < ε) :
    {x | ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ 3 * ε} ∈ residual X := by
  set F : ℕ → Set X := fun N ↦ ⋂ m ≥ N, ⋂ n ≥ N, {x | dist (g m x) (g n x) ≤ ε}
  have hFc (N : ℕ) : IsClosed (F N) :=
    isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_le ((hg m).dist (hg n)) continuous_const
  have hcover (x : X) : ∃ N, x ∈ F N := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hlim x).cauchySeq ε hε
    exact ⟨N, mem_iInter₂.2 fun m hm ↦ mem_iInter₂.2 fun n hn ↦ (hN m hm n hn).le⟩
  -- On `F N`, the limit `f` is within `ε` of `g N`.
  have hclose {N : ℕ} {y : X} (hy : y ∈ F N) : dist (f y) (g N y) ≤ ε :=
    le_of_tendsto ((hlim y).dist tendsto_const_nhds) (eventually_atTop.2
      ⟨N, fun m hm ↦ mem_ofPred.1 (mem_iInter₂.1 (mem_iInter₂.1 hy m hm) N le_rfl)⟩)
  -- The points outside `⋃ N, interior (F N)` lie in the meagre union of the frontiers.
  have hmeagre : IsMeagre (⋃ N, interior (F N))ᶜ := by
    refine (isMeagre_iUnion fun N ↦ ((isClosed_frontier).isNowhereDense_iff.2
      (interior_frontier (hFc N))).isMeagre).mono fun x hx ↦ ?_
    obtain ⟨N, hN⟩ := hcover x
    refine mem_iUnion.2 ⟨N, ?_⟩
    rw [(hFc N).frontier_eq]
    exact ⟨hN, fun h ↦ hx (mem_iUnion.2 ⟨N, h⟩)⟩
  have hres : (⋃ N, interior (F N)) ∈ residual X := by
    simpa only [IsMeagre, compl_compl] using hmeagre
  refine mem_of_superset hres fun x hx ↦ ?_
  obtain ⟨N, hN⟩ := mem_iUnion.1 hx
  filter_upwards [isOpen_interior.mem_nhds hN,
    Metric.tendsto_nhds.1 ((hg N).tendsto x) ε hε] with y hy hgy
  calc dist (f y) (f x) ≤ dist (f y) (g N y) + dist (g N y) (g N x) + dist (g N x) (f x) :=
        dist_triangle4 _ _ _ _
    _ ≤ ε + ε + ε := by
        have h1 := hclose (interior_subset hy)
        have h3 := hclose (interior_subset hN)
        rw [dist_comm] at h3
        linarith [hgy.le]
    _ = 3 * ε := by ring

/-- **Baire's continuity theorem** (Kechris, Theorem (24.14)): the points of continuity of a
function of the first Baire class into a pseudometric space form a residual set. -/
theorem IsBaireOne.setOf_continuousAt_mem_residual [PseudoMetricSpace Y] {f : X → Y}
    (hf : IsBaireOne f) : {x | ContinuousAt f x} ∈ residual X := by
  obtain ⟨g, hg, hlim⟩ := hf
  have hres := (countable_iInter_mem (ι := ℕ)).2 fun k ↦
    eventually_dist_le_mem_residual hg hlim (ε := ((k : ℝ) + 1)⁻¹) (by positivity)
  refine mem_of_superset hres fun x hx ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
  filter_upwards [mem_iInter.1 hx k] with y hy
  have : 3 * ((k : ℝ) + 1)⁻¹ < ε := by
    rw [← one_div]
    linarith
  exact hy.trans_lt this

/-- The indicator of `{0}` on `ℝ` is of the first Baire class: it is the pointwise limit of the
continuous tents `max 0 (1 - (n + 1) |x|)`. -/
theorem isBaireOne_indicator_singleton :
    IsBaireOne (Set.indicator {(0 : ℝ)} fun _ ↦ (1 : ℝ)) := by
  refine ⟨fun n x ↦ max 0 (1 - ((n : ℝ) + 1) * |x|), fun n ↦ by fun_prop, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [indicator_of_notMem (by simpa using hx)]
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨⌈|x|⁻¹⌉₊, fun n hn ↦ ?_⟩)
  have hxpos : 0 < |x| := abs_pos.2 hx
  have hn' : |x|⁻¹ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
  have : 1 ≤ (n : ℝ) * |x| := by
    rw [inv_le_iff_one_le_mul₀' hxpos] at hn'
    linarith
  change 0 = max 0 (1 - ((n : ℝ) + 1) * |x|)
  rw [eq_comm, max_eq_left]
  nlinarith

/-- The indicator of `ℚ` on `ℝ` is continuous at no point. -/
private theorem not_continuousAt_indicator_rat (x : ℝ) :
    ¬ ContinuousAt (Set.indicator (Set.range ((↑) : ℚ → ℝ)) fun _ ↦ (1 : ℝ)) x := by
  intro h
  have hU := Metric.tendsto_nhds.1 h (1 / 2) (by norm_num)
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Dense.inter_nhds_nonempty (Rat.denseRange_cast (𝕜 := ℝ)) hU
  obtain ⟨r, hr, hr'⟩ := dense_irrational.inter_nhds_nonempty hU
  rw [mem_ofPred_eq, indicator_of_mem (mem_range_self q)] at hq
  rw [mem_ofPred_eq, indicator_of_notMem hr] at hr'
  rw [Real.dist_eq] at hq hr'
  have := abs_sub_lt_iff.1 hq
  have := abs_sub_lt_iff.1 hr'
  linarith

/-- The indicator of `ℚ` on `ℝ` is not of the first Baire class, although it vanishes almost
everywhere: it is continuous at no point, against Baire's continuity theorem. -/
theorem not_isBaireOne_indicator_rat :
    ¬ IsBaireOne (Set.indicator (Set.range ((↑) : ℚ → ℝ)) fun _ ↦ (1 : ℝ)) := by
  intro hf
  have h := dense_of_mem_residual hf.setOf_continuousAt_mem_residual
  obtain ⟨x, hx⟩ := h.nonempty
  exact not_continuousAt_indicator_rat x hx

end TauCeti
