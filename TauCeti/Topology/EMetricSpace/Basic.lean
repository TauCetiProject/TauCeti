/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.EMetricSpace.Weak
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Basic extended-metric inequalities

This file collects bounds in weak extended pseudometric spaces, a comparison of distance kernels
in pseudometric spaces, and criteria for uniform convergence through extended distances.

* The polygon inequality `edist_le_Ico_sum_edist` of Mathlib bounds the distance between two terms
  of a sequence by the sum of the steps between them when the first index is the smaller. Here the
  two indices may come in either order, and the indices may be the ceilings of scaled times, as for
  the piecewise constant interpolant of a time discretization.
* A one-sided bound on the discrepancy between two within-carrier distances controls an extended
  distance by two cross terms, each including an extended radius.
* Two points lying in open extended balls `Metric.eball p r₁` and `Metric.eball p r₂` about a
  common center `p` have extended distance strictly less than `r₁ + r₂` (and strictly less than
  `2 * r` when `r₁ = r₂ = r`).
* A closed extended ball lies in every open extended ball of larger radius about the same center.
* The topology of a weak extended pseudometric space is coarser than that of its extended distance,
  and the two agree on points at finite distance from each other. So a filter tends to `x` if the
  distance to `x` tends to `0`, and the converse holds if it is eventually at finite distance
  from `x`.
* In pseudometric spaces, the extended distance between two `edist` values equals the extended
  distance between the corresponding real `dist` values.

## Main results

* `TauCeti.tendstoUniformlyOn_of_edist_le`: a common extended-distance bound that tends to
  zero gives uniform convergence on a set.
* `TauCeti.tendstoUniformlyOn_iff_tendsto_iSup_edist`: uniform convergence on a set means that the
  supremum over it of the extended distances to the limit tends to zero.
* `TauCeti.edist_edist_edist_eq_edist_dist`: the real and extended distance kernels have the
  same pairwise discrepancy.
* `TauCeti.edist_eq_toNNReal_mul_of_dist_eq_mul`: a real distance that is `a` times another one
  stays so for the extended distances.

* `TauCeti.edist_le_Ico_min_max_sum_edist`: the distance between two terms of a sequence is at most
  the sum of the steps taken between them, whichever index is larger.
* `TauCeti.edist_ceil_div_le_Ico_sum_edist`: the same for the terms at the ceilings of `a / τ` and
  `b / τ`.
* `TauCeti.edist_le_add_add_of_edist_le_add_two_mul`: a one-sided discrepancy bound controls an
  extended distance by two cross terms with an extended radius.
* `TauCeti.edist_lt_add_of_mem_eball`: two points in `Metric.eball p r₁` and `Metric.eball p r₂`
  lie at extended distance strictly less than `r₁ + r₂`.
* `TauCeti.edist_lt_two_mul_of_mem_eball`: any two points in `Metric.eball p r` lie at extended
  distance strictly less than `2 * r`.
* `Metric.closedEBall_subset_eball`: `Metric.closedEBall x ε₁ ⊆ Metric.eball x ε₂` for `ε₁ < ε₂`.
* `TauCeti.tendsto_of_tendsto_edist_zero`: convergence of the distance to `0` gives convergence.
* `Filter.Tendsto.edist_self_of_eventually_ne_top`: convergence at finite distance gives convergence
  of the distance to `0`.
-/

public section

open Filter Topology
open scoped ENNReal

/-- A closed extended ball lies in every open extended ball of larger radius about the same
center. -/
@[gcongr strict]
theorem Metric.closedEBall_subset_eball {X : Type*} [EDist X] {x : X} {ε₁ ε₂ : ℝ≥0∞}
    (h : ε₁ < ε₂) : Metric.closedEBall x ε₁ ⊆ Metric.eball x ε₂ :=
  fun _ hy ↦ lt_of_le_of_lt hy h

namespace TauCeti

/-- An eventually common vanishing upper bound on extended distances gives uniform convergence. -/
theorem tendstoUniformlyOn_of_edist_le {ι α Y : Type*} [PseudoEMetricSpace Y]
    {l : Filter ι} {f : ι → α → Y} {g : α → Y} {s : Set α} {u : ι → ℝ≥0∞}
    (hu : Tendsto u l (𝓝 0)) (h : ∀ᶠ i in l, ∀ x ∈ s, edist (f i x) (g x) ≤ u i) :
    TendstoUniformlyOn f g l s := by
  rw [EMetric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h, (tendsto_order.mp hu).2 ε hε] with i hi hiε x hx
  rw [edist_comm]
  exact (hi x hx).trans_lt hiε

/-- Uniform convergence on `s` means that the supremum over `s` of the extended distances to the
limit tends to zero. For `s = ∅` both sides hold. -/
theorem tendstoUniformlyOn_iff_tendsto_iSup_edist {ι α Y : Type*} [PseudoEMetricSpace Y]
    {l : Filter ι} {f : ι → α → Y} {f₀ : α → Y} {s : Set α} :
    TendstoUniformlyOn f f₀ l s ↔ Tendsto (fun i ↦ ⨆ x ∈ s, edist (f i x) (f₀ x)) l (𝓝 0) := by
  refine ⟨fun h ↦ ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_, fun h ↦
    tendstoUniformlyOn_of_edist_le h <| .of_forall fun i ↦
      le_iSup₂ (f := fun x (_ : x ∈ s) ↦ edist (f i x) (f₀ x))⟩
  filter_upwards [EMetric.tendstoUniformlyOn_iff.1 h ε hε] with i hi
  exact iSup₂_le fun x hx ↦ (edist_comm _ _).trans_le (hi x hx).le

variable {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X]

/-- In a weak extended pseudometric space, a function whose distance to `x` tends to `0` tends
to `x`. -/
theorem tendsto_of_tendsto_edist_zero {ι : Type*} {l : Filter ι} {f : ι → X} {x : X}
    (h : Tendsto (fun i ↦ edist (f i) x) l (𝓝 0)) : Tendsto f l (𝓝 x) := by
  refine Tendsto.mono_right ?_ (nhds_mono WeakPseudoEMetricSpace.topology_le)
  let : PseudoEMetricSpace X :=
    PseudoEMetricSpace.ofEDist edist edist_self edist_comm edist_triangle
  exact tendsto_iff_edist_tendsto_0.2 h

/-- In a weak extended pseudometric space, if a function tends to `x` and is eventually at finite
distance from `x`, then its distance to `x` tends to `0`. -/
theorem _root_.Filter.Tendsto.edist_self_of_eventually_ne_top {ι : Type*} {l : Filter ι}
    {f : ι → X} {x : X} (h : Tendsto f l (𝓝 x)) (hfin : ∀ᶠ i in l, edist (f i) x ≠ ∞) :
    Tendsto (fun i ↦ edist (f i) x) l (𝓝 0) := by
  refine ENNReal.nhds_zero_basis.tendsto_right_iff.2 fun ε hε ↦ ?_
  obtain ⟨u, hu, huε⟩ :=
    isOpen_induced_iff.1 (WeakPseudoEMetricSpace.topology_eq_on_restrict x ε)
  have hx : (⟨x, Metric.mem_eball.2 (by simp)⟩ : Metric.eball x ∞) ∈ Subtype.val ⁻¹' u :=
    huε ▸ Metric.mem_eball.2 (by simpa using hε)
  filter_upwards [hfin, h.eventually (hu.mem_nhds hx)] with i hi hiu
  have hmem : (⟨f i, Metric.mem_eball.2 hi.lt_top⟩ : Metric.eball x ∞) ∈ Subtype.val ⁻¹' u := hiu
  rw [huε] at hmem
  exact Metric.mem_eball.1 hmem

/-- **The polygon inequality for two indices in either order.** The distance between two terms of
a sequence is at most the sum of the steps taken between them. -/
theorem edist_le_Ico_min_max_sum_edist (f : ℕ → X) (m n : ℕ) :
    edist (f m) (f n) ≤ ∑ i ∈ Finset.Ico (min m n) (max m n), edist (f i) (f (i + 1)) := by
  rcases le_total m n with h | h
  · simpa [min_eq_left h, max_eq_right h] using edist_le_Ico_sum_edist f h
  · rw [edist_comm]
    simpa [min_eq_right h, max_eq_left h] using edist_le_Ico_sum_edist f h

/-- The distance between the terms of a sequence at the ceilings of `a / τ` and `b / τ` is at most
the sum of the steps taken between them. -/
theorem edist_ceil_div_le_Ico_sum_edist {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorSemiring K] {τ : K} (hτ : 0 ≤ τ) (U : ℕ → X) (a b : K) :
    edist (U ⌈a / τ⌉₊) (U ⌈b / τ⌉₊) ≤
      ∑ n ∈ Finset.Ico ⌈min a b / τ⌉₊ ⌈max a b / τ⌉₊, edist (U n) (U (n + 1)) := by
  have hmono : Monotone fun x : K ↦ ⌈x / τ⌉₊ := fun x y hxy ↦
    Nat.ceil_mono (div_le_div_of_nonneg_right hxy hτ)
  have hmin : ⌈min a b / τ⌉₊ = min ⌈a / τ⌉₊ ⌈b / τ⌉₊ := hmono.map_min
  have hmax : ⌈max a b / τ⌉₊ = max ⌈a / τ⌉₊ ⌈b / τ⌉₊ := hmono.map_max
  rw [hmin, hmax]
  exact edist_le_Ico_min_max_sum_edist U _ _

/-- A one-sided discrepancy bound controls an extended distance by two cross terms. If
`edist p₁ q₁ ≤ edist p₂ q₂ + 2 * η`, then `edist a a'` is at most the sum of the cross terms
through `p₁`, `p₂` and through `q₁`, `q₂`, with each cross term including an extra radius `η`. -/
theorem edist_le_add_add_of_edist_le_add_two_mul {A B : Type*}
    [PseudoEMetricSpace A] [PseudoEMetricSpace B] {η : ℝ≥0∞}
    (a a' p₁ q₁ : A) (b p₂ q₂ : B) (h : edist p₁ q₁ ≤ edist p₂ q₂ + 2 * η) :
    edist a a' ≤ (edist a p₁ + η + edist p₂ b) + (edist a' q₁ + η + edist q₂ b) := by
  calc
    edist a a' ≤ edist a p₁ + (edist p₁ q₁ + edist q₁ a') := by
      simpa only [add_assoc] using edist_triangle4 a p₁ q₁ a'
    _ ≤ edist a p₁ + (edist p₂ q₂ + 2 * η + edist q₁ a') := by
      gcongr
    _ ≤ edist a p₁ + (edist p₂ b + edist q₂ b + 2 * η + edist q₁ a') := by
      gcongr
      exact edist_triangle_right p₂ q₂ b
    _ = (edist a p₁ + η + edist p₂ b) + (edist a' q₁ + η + edist q₂ b) := by
      rw [two_mul, edist_comm q₁ a']
      ac_rfl

/-- Two points in open extended balls `Metric.eball p r₁` and `Metric.eball p r₂` about a common
center lie at extended distance strictly less than `r₁ + r₂`. -/
theorem edist_lt_add_of_mem_eball {p x y : X} {r₁ r₂ : ℝ≥0∞}
    (hx : x ∈ Metric.eball p r₁) (hy : y ∈ Metric.eball p r₂) :
    edist x y < r₁ + r₂ :=
  (edist_triangle_right x y p).trans_lt
    (ENNReal.add_lt_add (Metric.mem_eball.1 hx) (Metric.mem_eball.1 hy))

/-- Any two points of `Metric.eball p r` lie at extended distance strictly less than `2 * r`. -/
theorem edist_lt_two_mul_of_mem_eball {p x y : X} {r : ℝ≥0∞}
    (hx : x ∈ Metric.eball p r) (hy : y ∈ Metric.eball p r) :
    edist x y < 2 * r :=
  (edist_lt_add_of_mem_eball hx hy).trans_eq (two_mul r).symm

/-- Real and extended distance kernels have the same pairwise discrepancy. -/
theorem edist_edist_edist_eq_edist_dist {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (x x' : A) (y y' : B) : edist (edist x x') (edist y y') =
      edist (dist x x') (dist y y') := by
  rw [← coe_nnreal_ennreal_nnDist x x', ← coe_nnreal_ennreal_nnDist y y', ENNReal.edist_coe]
  simpa only [coe_nnDist] using (NNReal.isometry_coe (nnDist x x') (nnDist y y')).symm

/-- The extended distance between two extended distances is the extended absolute difference of
the corresponding real distances. -/
theorem ofReal_abs_dist_sub_dist_eq_edist_edist {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (x x' : X) (y y' : Y) :
    ENNReal.ofReal |dist x x' - dist y y'| = edist (edist x x') (edist y y') := by
  rw [edist_edist_edist_eq_edist_dist, edist_dist, Real.dist_eq]

/-- If a real distance is `a` times another one, so are the extended distances, with the factor
`a.toNNReal`. The sign of `a` does not matter: if `a` is negative, both distances are `0`. -/
theorem edist_eq_toNNReal_mul_of_dist_eq_mul {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {a : ℝ} {x x' : X} {y y' : Y} (h : dist y y' = a * dist x x') :
    edist y y' = a.toNNReal * edist x x' := by
  rw [edist_dist, edist_dist, h, ENNReal.ofReal_mul' dist_nonneg, ENNReal.ofNNReal_toNNReal]

end TauCeti
