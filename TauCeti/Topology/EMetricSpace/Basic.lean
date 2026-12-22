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
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Basic extended-metric inequalities

This file collects bounds in weak extended pseudometric spaces, continuity of the extended
distance on sets of finite diameter, a comparison of distance kernels in pseudometric spaces, and
a criterion for uniform convergence from extended-distance bounds.

* The polygon inequality `edist_le_Ico_sum_edist` of Mathlib bounds the distance between two terms
  of a sequence by the sum of the steps between them when the first index is the smaller. Here the
  two indices may come in either order, and the indices may be the ceilings of scaled times, as for
  the piecewise constant interpolant of a time discretization.
* A one-sided bound on the discrepancy between two within-carrier distances controls an extended
  distance by two cross terms, each including an extended radius.
* Two points lying in open extended balls `Metric.eball p r₁` and `Metric.eball p r₂` about a
  common center `p` have extended distance strictly less than `r₁ + r₂` (and strictly less than
  `2 * r` when `r₁ = r₂ = r`).
* In a weak extended pseudometric space the topology can be coarser than the one of the extended
  distance, so `edist` need not be continuous. A filter converging to `c` that is eventually at
  finite distance from `c` enters every finite extended ball about `c`, and `edist` is continuous
  on the product of a set with itself when its points lie at finite distance of each other.
* In pseudometric spaces, the extended distance between two `edist` values equals the extended
  distance between the corresponding real `dist` values.

## Main results

* `TauCeti.tendstoUniformlyOn_of_edist_le`: a common extended-distance bound that tends to
  zero gives uniform convergence on a set.
* `TauCeti.edist_edist_edist_eq_edist_dist`: the real and extended distance kernels have the
  same pairwise discrepancy.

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
* `Filter.Tendsto.edist_self_of_eventually_ne_top`: a filter converging to `c` that is eventually
  at finite distance from `c` enters every finite extended ball about `c`.
* `TauCeti.continuousOn_edist_of_pairwise_ne_top`: `edist` is continuous on `s ×ˢ s` when the
  points of `s` lie at finite extended distance of each other.
-/

public section

open Filter Topology
open scoped ENNReal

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

variable {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X]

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

/-- In a weak extended pseudometric space the topology can be coarser than the one of the extended
distance, so a filter converging to `c` need not converge for `edist`. Once the filter is
eventually at finite distance from `c`, the extended distance to `c` tends to zero. -/
theorem _root_.Filter.Tendsto.edist_self_of_eventually_ne_top {ι : Type*} {l : Filter ι}
    {f : ι → X} {c : X} (hf : Tendsto f l (𝓝 c)) (hfin : ∀ᶠ i in l, edist (f i) c ≠ ⊤) :
    Tendsto (fun i ↦ edist (f i) c) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨V, hV, hVeq⟩ :=
    isOpen_induced_iff (f := (Subtype.val : ↥(Metric.eball c ⊤) → X)).1
      (WeakPseudoEMetricSpace.topology_eq_on_restrict c ε)
  have hcv : c ∈ V := by
    have h : (⟨c, by simp⟩ : ↥(Metric.eball c ⊤)) ∈
        Subtype.val ⁻¹' (Metric.eball c ε) := Metric.mem_eball_self hε
    rw [← hVeq] at h
    simpa using h
  filter_upwards [hf (hV.mem_nhds hcv), hfin] with i hi hfi
  have h : (⟨f i, Metric.mem_eball.2 hfi.lt_top⟩ : ↥(Metric.eball c ⊤)) ∈
      Subtype.val ⁻¹' V := hi
  rw [hVeq] at h
  exact le_of_lt (by simpa using h)

/-- In a weak extended pseudometric space the topology can be coarser than the one of the extended
distance, so `edist` need not be continuous. On the product of a set with itself it is continuous
when the points of the set lie at finite extended distance of each other. -/
theorem continuousOn_edist_of_pairwise_ne_top {s : Set X}
    (hs : s.Pairwise fun x y ↦ edist x y ≠ ⊤) :
    ContinuousOn (fun p : X × X ↦ edist p.1 p.2) (s ×ˢ s) := by
  have hne : ∀ x ∈ s, ∀ y ∈ s, edist x y ≠ ⊤ := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | h
    · simp
    · exact hs hx hy h
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [ContinuousWithinAt]
  have hfst : Tendsto Prod.fst (𝓝[s ×ˢ s] (x, y)) (𝓝 x) := by
    simpa using (continuousWithinAt_fst (s := s ×ˢ s) (p := (x, y))).tendsto
  have hsnd : Tendsto Prod.snd (𝓝[s ×ˢ s] (x, y)) (𝓝 y) := by
    simpa using (continuousWithinAt_snd (s := s ×ˢ s) (p := (x, y))).tendsto
  have hmem : ∀ᶠ q : X × X in 𝓝[s ×ˢ s] (x, y), q ∈ s ×ˢ s := eventually_mem_nhdsWithin
  have h1 : Tendsto (fun q : X × X ↦ edist q.1 x) (𝓝[s ×ˢ s] (x, y)) (𝓝 0) :=
    hfst.edist_self_of_eventually_ne_top (hmem.mono fun q hq ↦ hne q.1 hq.1 x hx)
  have h2 : Tendsto (fun q : X × X ↦ edist q.2 y) (𝓝[s ×ˢ s] (x, y)) (𝓝 0) :=
    hsnd.edist_self_of_eventually_ne_top (hmem.mono fun q hq ↦ hne q.2 hq.2 y hy)
  have hxy : edist x y ≠ ⊤ := hne x hx y hy
  have h1' : Tendsto (fun q : X × X ↦ edist x q.1) (𝓝[s ×ˢ s] (x, y)) (𝓝 0) := by
    simpa [edist_comm] using h1
  have h2' : Tendsto (fun q : X × X ↦ edist y q.2) (𝓝[s ×ˢ s] (x, y)) (𝓝 0) := by
    simpa [edist_comm] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun q ↦ edist x y - edist x q.1 - edist q.2 y)
    (h := fun q ↦ edist q.1 x + edist x y + edist y q.2) ?_ ?_ ?_ ?_
  · simpa using ENNReal.Tendsto.sub
      (ENNReal.Tendsto.sub (tendsto_const_nhds (x := edist x y)) h1' (Or.inl hxy)) h2
      (Or.inr ENNReal.zero_ne_top)
  · simpa using (h1.add tendsto_const_nhds).add h2'
  · refine Filter.Eventually.of_forall fun q ↦ ?_
    rw [tsub_le_iff_right, tsub_le_iff_right]
    simpa [add_comm, add_left_comm, add_assoc] using edist_triangle4 x q.1 q.2 y
  · exact Filter.Eventually.of_forall fun q ↦ edist_triangle4 _ _ _ _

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

end TauCeti
