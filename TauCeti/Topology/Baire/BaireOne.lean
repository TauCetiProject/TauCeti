/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.Topology.Instances.Real.IndicatorRat
import TauCeti.Topology.LocallyClosed
import TauCeti.Topology.MetricSpace.ThickenedIndicator

/-!
# Functions of the first Baire class

A function `f : X → Y` between topological spaces is of the first Baire class when it is the
pointwise limit of a sequence of continuous functions.

## Main definitions

* `TauCeti.IsBaireOne f`: `f` is a pointwise limit of a sequence of continuous functions.

## Main results

* `TauCeti.isBaireOne_of_continuousOn`: on a normal space, a function with values in a space with
  the Tietze extension property is of the first Baire class if it is continuous on each member
  of a sequence of closed sets that eventually contains every point.
* `TendstoUniformly.isBaireOne`: a uniform limit of real functions of the first Baire class is
  of the first Baire class.
* `TauCeti.IsBaireOne.setOf_continuousAt_mem_residual` (**Baire's continuity theorem**): the
  points of continuity of a function of the first Baire class into a pseudometrizable space
  form a residual set. No hypothesis on the domain is needed.
* `TauCeti.isBaireOne_indicator_singleton`: the indicator of `{0}` on `ℝ` is of the first Baire
  class, as the limit of the continuous thickened indicators of `{0}`.
* `TauCeti.not_isBaireOne_indicator_rat`: the indicator of `ℚ` on `ℝ` is not of the first Baire
  class, since it is continuous nowhere (`Real.not_continuousAt_indicator_rat`).

## Method

For Baire's theorem, fix `ε > 0` and continuous `gₙ → f`. The sets
`F_N = {x | dist (gₘ x) (gₙ x) ≤ ε for all m, n ≥ N}` are closed and cover the space, so the
union of their frontiers is meagre, and on the interior of `F_N` the function `f` is within `ε`
of the continuous `g_N`. Hence the oscillation of `f` is at most `3 ε` off a meagre set.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer,
  1995, §24.A, p. 190, and Theorem (24.14), p. 193. There a function is of Baire class 1 when its
  preimages of open sets are `Fσ`, which in general does not make it a pointwise limit of continuous
  functions.
* J. C. Oxtoby, *Measure and Category*, 2nd ed., Springer, 1980, Theorem 7.3.
-/

public section

open Filter Topology Set

namespace TauCeti

universe u v

variable {X : Type u} {Y : Type*} [TopologicalSpace X]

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

/-- On a normal space, a function with values in a space with the Tietze extension property (for
instance `ℝ`) is of the first Baire class if it is continuous on each member of a sequence of
closed sets, every point lying in all but finitely many of them. -/
theorem isBaireOne_of_continuousOn [NormalSpace X] {Y : Type v} [TopologicalSpace Y]
    [TietzeExtension.{u, v} Y] {f : X → Y} {C : ℕ → Set X} (hC : ∀ n, IsClosed (C n))
    (hf : ∀ n, ContinuousOn f (C n)) (hmem : ∀ x, ∀ᶠ n in atTop, x ∈ C n) : IsBaireOne f := by
  -- extend `f` from each `C n` to a continuous function on the whole space
  have hext (n : ℕ) : ∃ g : C(X, Y), ∀ x ∈ C n, g x = f x := by
    obtain ⟨g, hg⟩ :=
      ContinuousMap.exists_restrict_eq (hC n) ⟨(C n).domRestrict f, (hf n).domRestrict⟩
    exact ⟨g, fun x hx ↦ by
      simpa only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, domRestrict_apply]
        using DFunLike.congr_fun hg ⟨x, hx⟩⟩
  choose g hg using hext
  refine isBaireOne_iff.2 ⟨fun n ↦ g n, fun n ↦ (g n).continuous, fun x ↦ ?_⟩
  exact tendsto_const_nhds.congr' ((hmem x).mono fun n hn ↦ (hg n x hn).symm)

/-- The pointwise limit of a sequence `u` of real functions of the first Baire class is of the
first Baire class when successive terms differ by at most the terms of a summable sequence. -/
private theorem isBaireOne_of_tendsto_of_abs_sub_le {u : ℕ → X → ℝ} {f : X → ℝ} {b : ℕ → ℝ}
    (hu : ∀ k, IsBaireOne (u k)) (hb : Summable b) (hub : ∀ k x, |u (k + 1) x - u k x| ≤ b k)
    (hlim : ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (f x))) : IsBaireOne f := by
  -- the telescoping series of the differences sums to `f - u 0`
  have htel (x : X) : ∑' k, (u (k + 1) x - u k x) = f x - u 0 x := by
    have hs : Summable fun k ↦ u (k + 1) x - u k x :=
      Summable.of_norm_bounded hb fun k ↦ by simpa only [Real.norm_eq_abs] using hub k x
    refine tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ?_
    simp_rw [Finset.sum_range_sub (fun k ↦ u k x)]
    exact (hlim x).sub_const _
  -- continuous approximants `φ k m` of each `u k`, whose differences are truncated at `b k`
  choose φ hφ hφlim using fun k ↦ isBaireOne_iff.1 (hu k)
  set clamp : ℕ → ℝ → ℝ := fun k t ↦ max (-b k) (min (b k) t)
  have hc (k : ℕ) : Continuous (clamp k) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp (k : ℕ) (x : X) : clamp k (u (k + 1) x - u k x) = u (k + 1) x - u k x := by
    obtain ⟨h1, h2⟩ := abs_le.1 (hub k x)
    simp only [clamp, min_eq_right h2, max_eq_right h1]
  refine isBaireOne_iff.2
    ⟨fun m x ↦ φ 0 m x + ∑ k ∈ Finset.range m, clamp k (φ (k + 1) m x - φ k m x),
      fun m ↦ ?_, fun x ↦ ?_⟩
  · exact (hφ 0 m).add
      (continuous_finsetSum _ fun k _ ↦ (hc k).comp ((hφ (k + 1) m).sub (hφ k m)))
  -- Tannery's theorem, with the summable bound `|b k|`, gives the convergence of the sums
  have hterm (k : ℕ) : Tendsto (fun m ↦ (↑(Finset.range m) : Set ℕ).indicator
      (fun k ↦ clamp k (φ (k + 1) m x - φ k m x)) k) atTop (𝓝 (u (k + 1) x - u k x)) := by
    rw [← hclamp k x]
    refine (((hc k).tendsto _).comp ((hφlim (k + 1) x).sub (hφlim k x))).congr' ?_
    filter_upwards [eventually_gt_atTop k] with m hm
    rw [indicator_of_mem (Finset.mem_coe.2 (Finset.mem_range.2 hm)), Function.comp_apply]
  have hT := tendsto_tsum_of_dominated_convergence hb.abs hterm (Eventually.of_forall fun m k ↦ by
    by_cases hk : k ∈ (↑(Finset.range m) : Set ℕ)
    · simpa only [indicator_of_mem hk, Real.norm_eq_abs] using abs_max_min_le (b k) _
    · simpa only [indicator_of_notMem hk, norm_zero] using abs_nonneg (b k))
  simp_rw [← sum_eq_tsum_indicator, htel x] at hT
  simpa only [add_sub_cancel] using (hφlim 0 x).add hT

/-- A uniform limit, along any filter, of real functions that are frequently of the first Baire
class is of the first Baire class. -/
theorem _root_.TendstoUniformly.isBaireOne {ι : Type*} {p : Filter ι} {F : ι → X → ℝ} {f : X → ℝ}
    (h : TendstoUniformly F f p) (hF : ∃ᶠ i in p, IsBaireOne (F i)) : IsBaireOne f := by
  -- functions `F (n k)` of the first Baire class within `2⁻ᵏ` of `f`
  have hsub (k : ℕ) : ∃ i, (∀ x, dist (f x) (F i x) < (1 / 2 : ℝ) ^ k) ∧ IsBaireOne (F i) :=
    ((Metric.tendstoUniformly_iff.1 h _ (by positivity)).and_frequently hF).exists
  choose n hn hnF using hsub
  refine isBaireOne_of_tendsto_of_abs_sub_le (u := fun k ↦ F (n k)) hnF
    (summable_geometric_two.mul_left 2) (fun k x ↦ ?_) (fun x ↦ ?_)
  · have h1 := hn (k + 1) x
    have h2 := hn k x
    rw [Real.dist_eq] at h1 h2
    have : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) k.le_succ
    calc |F (n (k + 1)) x - F (n k) x| = |(f x - F (n k) x) - (f x - F (n (k + 1)) x)| := by
          rw [sub_sub_sub_cancel_left]
      _ ≤ |f x - F (n k) x| + |f x - F (n (k + 1)) x| := abs_sub _ _
      _ ≤ 2 * (1 / 2) ^ k := by linarith
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)))
    rw [dist_comm]
    exact (hn k x).le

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
    refine (isMeagre_iUnion fun N ↦ (hFc N).isNowhereDense_frontier.isMeagre).mono fun x hx ↦ ?_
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

/-- **Baire's continuity theorem** (compare Kechris, Theorem (24.14), for functions whose preimages
of open sets are `Fσ`): the points of continuity of a function of the first Baire class into a
pseudometrizable space form a residual set. -/
theorem IsBaireOne.setOf_continuousAt_mem_residual [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] {f : X → Y} (hf : IsBaireOne f) :
    {x | ContinuousAt f x} ∈ residual X := by
  -- a pseudometric inducing the topology of `Y`, for the distance estimates
  let _ : PseudoMetricSpace Y := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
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
continuous thickened indicators of `{0}` with radii `1 / (n + 1)`. -/
theorem isBaireOne_indicator_singleton :
    IsBaireOne (Set.indicator {(0 : ℝ)} fun _ ↦ (1 : ℝ)) := by
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  exact ⟨fun n x ↦ (thickenedIndicator (hpos n) {(0 : ℝ)} x : ℝ),
    fun n ↦ NNReal.continuous_coe.comp (thickenedIndicator (hpos n) _).continuous,
    tendsto_coe_thickenedIndicator hpos tendsto_one_div_add_atTop_nhds_zero_nat isClosed_singleton⟩

/-- The indicator of `ℚ` on `ℝ` is not of the first Baire class, although it vanishes almost
everywhere: it is continuous at no point, against Baire's continuity theorem. -/
theorem not_isBaireOne_indicator_rat :
    ¬ IsBaireOne (Set.indicator (Set.range ((↑) : ℚ → ℝ)) fun _ ↦ (1 : ℝ)) := by
  intro hf
  have h := dense_of_mem_residual hf.setOf_continuousAt_mem_residual
  obtain ⟨x, hx⟩ := h.nonempty
  exact Real.not_continuousAt_indicator_rat x hx

end TauCeti
