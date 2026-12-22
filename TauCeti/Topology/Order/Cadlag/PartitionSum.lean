/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import TauCeti.Topology.Order.Cadlag.Jumps
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Sums over the cells of finer and finer grids

Let `u k 0 ≤ u k 1 ≤ ⋯ ≤ u k (N k)`, for `k` in an index type with a filter `l`, be finite grids
from `a` to `t` that become arbitrarily fine along `l`. For a càdlàg path `f` and a function `r` of
two values of the path, this file computes the limit of

  `∑ i < N k, r (f (u k i), f (u k (i + 1)))`

when `r (x, y) = o(‖y - x‖ ^ 2)` uniformly on compact sets and the sums of squared increments
`∑ i < N k, ‖f (u k (i + 1)) - f (u k i)‖ ^ 2` stay bounded. Since `f` is càdlàg, only finitely many
cells carry an increment larger than a given size. Each of them shrinks to a jump time `s` of `f`,
and its term converges to `r (f(s-), f s)`; the other terms are negligible compared with the squared
increments. The limit is therefore the sum over the jumps `∑ s ∈ (a, t], r (f(s-), f s)`, which
converges absolutely. When `r` is the second-order Taylor remainder of a `C²` map, this is the jump
term of Itô's formula.

## Conventions

* *Fine grids.* The grids become fine when, for all `b < c` in `[a, t]`, the grid eventually has a
  point in `[b, c)`. This makes sense on every linearly ordered time set, without a distance. If the
  time set has gaps, it says that the grid eventually contains every point of `[a, t)` with an
  immediate successor.
* *Left values.* The value `f(s-)` is the limit of `f` along the times strictly before `s`, that is
  along `atTop` on `Set.Iio s`. It is the limit from the left when `s` is a limit of earlier times,
  and the value of `f` at the predecessor of `s` when there is one, so that `f s - f(s-)` is the
  jump of `f` in continuous time and its increment in discrete time. The statements take a function
  `g` with `g s = f(s-)` for `s ∈ (a, t]`. One exists by `IsCadlag.exists_tendsto_atTop_Iio`, and it
  is `Function.leftLim f` when time is densely ordered (`IsCadlag.tendsto_atTop_Iio_leftLim`).

## Main results

* `TauCeti.tendsto_sum_range_of_forall_exists_finset`: a sum over the cells of finer and finer grids
  converges to a series, if the terms at the cells containing a given time converge and the terms at
  the cells away from a finite set are negligible compared with a bounded sum.
* `IsRightContinuous.summable_norm_sub_sq_of_eventually_sum_le`: if the sums of squared increments
  along the grids stay bounded, then the squares of the jumps are summable.
* `TauCeti.summable_norm_of_forall_norm_le_mul_sq`: a remainder `r (x, y) = o(‖y - x‖ ^ 2)` is
  absolutely summable along a family of pairs in a compact set with square-summable differences.
* `IsCadlag.exists_finset_forall_dist_lt`: a càdlàg path varies by less than `ε` between any two
  times before a horizon that are not separated by a point of a suitable finite set.
* `IsCadlag.summable_norm_of_forall_norm_le_mul_sq`: a second-order remainder is absolutely summable
  over the jumps of a càdlàg path, if the squares of the jumps are summable.
* `IsCadlag.tendsto_sum_range_of_forall_norm_le_mul_sq`: convergence of the sums of a second-order
  remainder along the grids to its sum over the jumps.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §27.1.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Ito/Pathwise.lean` by Rémy Degenne, declarations
`IsCadlag.summable_norm_of_isLittleO` and `IsCadlag.tendsto_sum_partitionIic_of_isLittleO`. The
statements are given here for arbitrary grids, and the proof of the convergence is different.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

section Grid

variable {X κ : Type*} [LinearOrder X] {l : Filter κ} {u : κ → ℕ → X} {N : κ → ℕ} {a t : X}

/-- Every time in `(a, t]` lies in a cell of each grid from `a` to `t`. -/
private theorem exists_forall_mem_Ioc (hua : ∀ k, u k 0 = a) (hut : ∀ k, u k (N k) = t) :
    ∃ J : Ioc a t → κ → ℕ, (∀ s k, J s k < N k) ∧
      ∀ s k, (s : X) ∈ Ioc (u k (J s k)) (u k (J s k + 1)) := by
  have hex (s : Ioc a t) (k : κ) : ∃ j < N k, (s : X) ∈ Ioc (u k j) (u k (j + 1)) :=
    exists_lt_mem_Ioc_of_mem_Ioc (by rw [hua, hut]; exact s.property)
  choose J hJN hJ using hex
  exact ⟨J, hJN, hJ⟩

/-- If the grids become fine, the left endpoint of the cell containing a time `s` converges to `s`
from strictly below. -/
private theorem tendsto_atTop_Iio_of_mem_Ioc
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (hmesh : ∀ b c, a ≤ b → b < c → c ≤ t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c)
    {s : X} (hs : s ∈ Ioc a t) {j : κ → ℕ} (hjN : ∀ k, j k < N k)
    (hj : ∀ k, s ∈ Ioc (u k (j k)) (u k (j k + 1))) :
    Tendsto (fun k ↦ (⟨u k (j k), (hj k).1⟩ : Iio s)) l atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [hmesh (max a b) s (le_max_left _ _) (max_lt hs.1 b.property) hs.2]
    with k ⟨i, hi, hbi, his⟩
  have hij : i ≤ j k := by
    by_contra! h
    exact ((hj k).2.trans (hu k (hjN k) hi h)).not_gt his
  exact Subtype.coe_le_coe.1 ((le_max_right a _).trans (hbi.trans (hu k hi (hjN k).le hij)))

/-- If the grids become fine, the right endpoint of the cell containing a time `s` converges to `s`
from the right. -/
private theorem tendsto_nhdsGE_of_mem_Ioc [TopologicalSpace X] [OrderTopology X]
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hut : ∀ k, u k (N k) = t)
    (hmesh : ∀ b c, a ≤ b → b < c → c ≤ t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c)
    {s : X} (hs : s ∈ Ioc a t) {j : κ → ℕ} (hjN : ∀ k, j k < N k)
    (hj : ∀ k, s ∈ Ioc (u k (j k)) (u k (j k + 1))) :
    Tendsto (fun k ↦ u k (j k + 1)) l (𝓝[≥] s) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun b hb ↦ .of_forall fun k ↦
    hb.trans_le (hj k).2, fun c hc ↦ ?_⟩, .of_forall fun k ↦ (hj k).2⟩
  have hle k : u k (j k + 1) ≤ t := hut k ▸ hu k (hjN k) self_mem_Iic (hjN k)
  rcases hs.2.eq_or_lt with rfl | hst
  · exact .of_forall fun k ↦ (hle k).trans_lt hc
  filter_upwards [hmesh s (min c t) hs.1.le (lt_min hc hst) (min_le_right _ _)]
    with k ⟨i, hi, hsi, hic⟩
  have hij : j k < i := by
    by_contra! h
    exact ((hu k hi (hjN k).le h).trans_lt (hj k).1).not_ge hsi
  exact (hu k (hjN k) hi hij).trans_lt (hic.trans_le (min_le_left _ _))

/-- If the grids become fine, the values of a right-continuous path `f` at the endpoints of the cell
containing a time `s` converge to the left value `x` of `f` at `s` and to `f s`. -/
private theorem tendsto_prodMk_of_mem_Ioc [TopologicalSpace X] [OrderTopology X] {E : Type*}
    [TopologicalSpace E] {f : X → E} (hf : IsRightContinuous f)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hut : ∀ k, u k (N k) = t)
    (hmesh : ∀ b c, a ≤ b → b < c → c ≤ t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c)
    {s : X} (hs : s ∈ Ioc a t) {x : E} (hx : Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 x))
    {j : κ → ℕ} (hjN : ∀ k, j k < N k) (hj : ∀ k, s ∈ Ioc (u k (j k)) (u k (j k + 1))) :
    Tendsto (fun k ↦ (f (u k (j k)), f (u k (j k + 1)))) l (𝓝 (x, f s)) :=
  (hx.comp (tendsto_atTop_Iio_of_mem_Ioc hu hmesh hs hjN hj)).prodMk_nhds
    ((continuousWithinAt_Ioi_iff_Ici.1 (hf s)).tendsto.comp
      (tendsto_nhdsGE_of_mem_Ioc hu hut hmesh hs hjN hj))

/-- If the grids become fine, finitely many distinct times eventually lie in distinct cells. -/
private theorem eventually_injOn_of_mem_Ioc
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (hmesh : ∀ b c, a ≤ b → b < c → c ≤ t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c)
    {J : Ioc a t → κ → ℕ} (hJN : ∀ s k, J s k < N k)
    (hJ : ∀ s k, (s : X) ∈ Ioc (u k (J s k)) (u k (J s k + 1))) (S : Finset (Ioc a t)) :
    ∀ᶠ k in l, InjOn (J · k) S := by
  have hlt (s s' : Ioc a t) (hss' : s < s') : ∀ᶠ k in l, J s k < J s' k := by
    filter_upwards [hmesh s s' s.property.1.le hss' s'.property.2] with k ⟨i, hi, hsi, his'⟩
    have h₁ : J s k < i := by
      by_contra! h
      exact ((hu k hi (hJN s k).le h).trans_lt (hJ s k).1).not_ge hsi
    have h₂ : i ≤ J s' k := by
      by_contra! h
      exact ((hJ s' k).2.trans (hu k (hJN s' k) hi h)).not_gt his'
    exact h₁.trans_le h₂
  have hne : ∀ᶠ k in l, ∀ s ∈ S, ∀ s' ∈ S, s < s' → J s k < J s' k :=
    (Finset.eventually_all S).2 fun s _ ↦ (Finset.eventually_all S).2 fun s' _ ↦
      eventually_imp_distrib_left.2 (hlt s s')
  filter_upwards [hne] with k hk s hs s' hs' h
  rcases lt_trichotomy s s' with hss' | hss' | hss'
  · exact absurd h (hk s hs s' hs' hss').ne
  · exact hss'
  · exact absurd h (hk s' hs' s hs hss').ne'

/-- Let the grids become fine, and let `φ k i` be terms indexed by their cells such that the term at
the cell containing `s` converges to `ψ s`, for every `s`. Then for every finite set `S` of times,
the sum of the terms over the cells that meet `S` converges to `∑ s ∈ S, ψ s`. -/
private theorem tendsto_sum_image_of_mem_Ioc {G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (hmesh : ∀ b c, a ≤ b → b < c → c ≤ t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c)
    {J : Ioc a t → κ → ℕ} (hJN : ∀ s k, J s k < N k)
    (hJ : ∀ s k, (s : X) ∈ Ioc (u k (J s k)) (u k (J s k + 1)))
    {φ : κ → ℕ → G} {ψ : Ioc a t → G} (hφ : ∀ s, Tendsto (fun k ↦ φ k (J s k)) l (𝓝 (ψ s)))
    (S : Finset (Ioc a t)) :
    Tendsto (fun k ↦ ∑ i ∈ S.image (J · k), φ k i) l (𝓝 (∑ s ∈ S, ψ s)) := by
  refine (tendsto_finsetSum S fun s _ ↦ hφ s).congr' ?_
  filter_upwards [eventually_injOn_of_mem_Ioc hu hmesh hJN hJ S] with k hk
  exact (Finset.sum_image hk).symm

/-- **Sums over the cells of finer and finer grids.** Let `u k 0 ≤ ⋯ ≤ u k (N k)` be grids from `a`
to `t` which become fine along `l`, and let `φ k i` be a term attached to the cell
`(u k i, u k (i + 1)]`. Assume that

* for every `s ∈ (a, t]`, the terms at the cells containing `s` converge to `ψ s`, and `ψ` is
  summable;
* for every `ε > 0` there is a finite set of times such that the terms at the cells that do not meet
  it are bounded by `ε * w k i`, where the sums of the weights `w k i ≥ 0` stay bounded.

Then `∑ i < N k, φ k i` converges to `∑' s, ψ s`. -/
theorem tendsto_sum_range_of_forall_exists_finset {G : Type*} [SeminormedAddCommGroup G]
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hua : ∀ k, u k 0 = a) (hut : ∀ k, u k (N k) = t)
    (hmesh : ∀ b c, a ≤ b → b < c → c ≤ t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c)
    {φ : κ → ℕ → G} {ψ : Ioc a t → G} (hψ : Summable ψ)
    (hφ : ∀ (s : Ioc a t) (j : κ → ℕ), (∀ k, j k < N k) →
      (∀ k, (s : X) ∈ Ioc (u k (j k)) (u k (j k + 1))) →
        Tendsto (fun k ↦ φ k (j k)) l (𝓝 (ψ s)))
    {w : κ → ℕ → ℝ} (hw : ∀ k i, 0 ≤ w k i) {C : ℝ}
    (hC : ∀ᶠ k in l, ∑ i ∈ Finset.range (N k), w k i ≤ C)
    (hφw : ∀ ε > 0, ∃ P : Finset (Ioc a t), ∀ k, ∀ i < N k,
      (∀ s ∈ P, (s : X) ∉ Ioc (u k i) (u k (i + 1))) → ‖φ k i‖ ≤ ε * w k i) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), φ k i) l (𝓝 (∑' s, ψ s)) := by
  classical
  obtain ⟨J, hJN, hJ⟩ := exists_forall_mem_Ioc hua hut
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨P, hP⟩ := hφw (ε / 3 / (|C| + 1)) (by positivity)
  obtain ⟨F, hF⟩ := eventually_atTop.1
    (hψ.hasSum.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3)))
  -- The cells meeting `P ∪ F` give almost the whole series, and the others are negligible.
  have hS := Metric.tendsto_nhds.1 (tendsto_sum_image_of_mem_Ioc hu hmesh hJN hJ
    (fun s ↦ hφ s _ (hJN s) (hJ s)) (P ∪ F)) (ε / 3) (by positivity)
  filter_upwards [hS, hC] with k hSk hCk
  set I := (P ∪ F).image (J · k)
  have hI : I ⊆ Finset.range (N k) := Finset.image_subset_iff.2 fun s _ ↦
    Finset.mem_range.2 (hJN s k)
  have hrest : ‖∑ i ∈ Finset.range (N k) \ I, φ k i‖ < ε / 3 := by
    calc ‖∑ i ∈ Finset.range (N k) \ I, φ k i‖
        ≤ ∑ i ∈ Finset.range (N k) \ I, ε / 3 / (|C| + 1) * w k i := by
          refine norm_sum_le_of_le _ fun i hi ↦ ?_
          obtain ⟨hiN, hiI⟩ := Finset.mem_sdiff.1 hi
          have hiN := Finset.mem_range.1 hiN
          refine hP k i hiN fun s hs ↦ (hu k).notMem_Ioc_of_mem_Ioc_of_ne hiN (hJN s k) ?_ (hJ s k)
          rintro rfl
          exact hiI (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hs))
      _ ≤ ε / 3 / (|C| + 1) * C := by
          rw [← Finset.mul_sum]
          gcongr
          exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun i _ _ ↦ hw k i).trans hCk
      _ < ε / 3 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          gcongr
          exact (le_abs_self C).trans_lt (lt_add_one _)
  have hsum := hF (P ∪ F) Finset.subset_union_right
  rw [← Finset.sum_sdiff hI, dist_eq_norm, add_sub_assoc]
  calc _ ≤ ‖∑ i ∈ Finset.range (N k) \ I, φ k i‖ + dist (∑ i ∈ I, φ k i) (∑' s, ψ s) := by
        rw [dist_eq_norm]; exact norm_add_le _ _
    _ ≤ _ + (dist (∑ i ∈ I, φ k i) (∑ s ∈ P ∪ F, ψ s) + dist (∑ s ∈ P ∪ F, ψ s) (∑' s, ψ s)) := by
        gcongr; exact dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by gcongr
    _ = ε := by ring

/-- **Square-summability of the jumps.** Let `f` be right-continuous with left values `g`, and
suppose that the sums of its squared increments along finer and finer grids from `a` to `t` stay
bounded. Then the squares of its jumps on `(a, t]` are summable. -/
theorem _root_.IsRightContinuous.summable_norm_sub_sq_of_eventually_sum_le [TopologicalSpace X]
    [OrderTopology X] {E : Type*} [SeminormedAddCommGroup E] {f g : X → E}
    (hf : IsRightContinuous f)
    (hg : ∀ s ∈ Ioc a t, Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 (g s))) [l.NeBot]
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hua : ∀ k, u k 0 = a) (hut : ∀ k, u k (N k) = t)
    (hmesh : ∀ b c, a ≤ b → b < c → c ≤ t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c) {C : ℝ}
    (hC : ∀ᶠ k in l, ∑ i ∈ Finset.range (N k), ‖f (u k (i + 1)) - f (u k i)‖ ^ 2 ≤ C) :
    Summable fun s : Ioc a t ↦ ‖f s - g s‖ ^ 2 := by
  classical
  obtain ⟨J, hJN, hJ⟩ := exists_forall_mem_Ioc hua hut
  refine summable_of_sum_le (c := C) (fun _ ↦ by positivity) fun S ↦ ?_
  have hcont : Continuous fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2 := by fun_prop
  refine le_of_tendsto (tendsto_sum_image_of_mem_Ioc hu hmesh hJN hJ
    (φ := fun k i ↦ ‖f (u k (i + 1)) - f (u k i)‖ ^ 2) (fun s ↦ (hcont.tendsto _).comp
      (tendsto_prodMk_of_mem_Ioc hf hu hut hmesh s.property (hg s s.property) (hJN s) (hJ s))) S) ?_
  filter_upwards [hC] with k hk
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity).trans hk
  exact Finset.image_subset_iff.2 fun s _ ↦ Finset.mem_range.2 (hJN s k)

end Grid

/-- Let `r (x, y) = o(‖y - x‖ ^ 2)` uniformly on a compact set `K`. Then `r` is absolutely summable
along every family of pairs of points of `K` whose differences are square-summable. -/
theorem summable_norm_of_forall_norm_le_mul_sq {ι E G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup G] {r : E × E → G} {K : Set E}
    (hr : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ → ‖r (x, y)‖ ≤ ε * ‖y - x‖ ^ 2)
    {x y : ι → E} (hx : ∀ i, x i ∈ K) (hy : ∀ i, y i ∈ K)
    (hxy : Summable fun i ↦ ‖y i - x i‖ ^ 2) :
    Summable fun i ↦ ‖r (x i, y i)‖ := by
  obtain ⟨δ, hδ, h⟩ := hr 1 one_pos
  refine .of_norm_bounded_eventually hxy ?_
  filter_upwards [hxy.tendsto_cofinite_zero.eventually_lt_const (sq_pos_of_pos hδ)] with i hi
  simpa using h _ (hx i) _ (hy i) (lt_of_pow_lt_pow_left₀ 2 hδ.le hi)

end TauCeti

namespace IsCadlag

section LeftValue

variable {X E : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X] [TopologicalSpace E]
  {f : X → E}

/-- At a time `s` without predecessor, for instance at any time of a densely ordered time set, the
limit of a càdlàg path along the times strictly before `s` is its limit from the left. -/
theorem tendsto_atTop_Iio_leftLim (hf : IsCadlag f) (s : X)
    (hs : Order.IsSuccPrelimit s := by exact .of_dense _) :
    Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 (f.leftLim s)) :=
  (hf.tendsto_nhdsLT_leftLim s).comp (map_coe_Iio_atTop s hs).le

/-- A càdlàg path has a limit along the times strictly before `s`: its limit from the left, or its
value at the predecessor of `s` if there is one. -/
theorem exists_tendsto_atTop_Iio (hf : IsCadlag f) (s : X) :
    ∃ x, Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 x) := by
  by_cases hs : Order.IsSuccPrelimit s
  · exact ⟨_, hf.tendsto_atTop_Iio_leftLim s hs⟩
  · obtain ⟨p, hp⟩ := not_forall_not.1 hs
    let _ : OrderTop (Iio s) := { top := ⟨p, hp.lt⟩, le_top := fun v ↦ hp.le_of_lt v.property }
    exact ⟨f p, tendsto_atTop_of_eventually_const (i₀ := ⊤) fun v hv ↦ by rw [top_le_iff.1 hv]; rfl⟩

end LeftValue

variable {X E κ : Type*} [ConditionallyCompleteLinearOrderBot X] [TopologicalSpace X]
  [OrderTopology X]

/-- For `ε > 0` and every horizon `T`, there is a finite set `P` of times such that a càdlàg path
varies by less than `ε` between any two times `x ≤ y ≤ T` with no point of `P` in `(x, y]`. -/
theorem exists_finset_forall_dist_lt [PseudoMetricSpace E] {f : X → E} (hf : IsCadlag f) {ε : ℝ}
    (hε : 0 < ε) (T : X) :
    ∃ P : Finset X, ∀ x y, x ≤ y → y ≤ T → (∀ p ∈ P, p ∉ Ioc x y) → dist (f x) (f y) < ε := by
  classical
  obtain ⟨v, p, hp0, hpT, -, hp⟩ := hf.exists_partition_dist_lt hε T
  refine ⟨Finset.univ.image p, fun x y hxy hyT hP ↦ ?_⟩
  rcases hxy.eq_or_lt with rfl | hxy
  · simpa using hε
  -- The cell `[p i, p (i + 1))` containing `x` also contains `y`.
  obtain ⟨i, hi⟩ := TauCeti.exists_Icc_subset_Icc_castSucc_succ (hp0 ▸ bot_le) hxy (hpT ▸ hyT)
    fun i hi ↦ hP _ (Finset.mem_image_of_mem p (Finset.mem_univ i)) (Ioo_subset_Ioc_self hi)
  have hxi := (hi (left_mem_Icc.2 hxy.le)).1
  have hyi : y < p i.succ := (hi (right_mem_Icc.2 hxy.le)).2.lt_of_ne fun h ↦
    hP _ (Finset.mem_image_of_mem p (Finset.mem_univ i.succ)) (h ▸ right_mem_Ioc.2 hxy)
  exact hp i x ⟨hxi, hxy.trans hyi⟩ y ⟨hxi.trans hxy.le, hyi⟩

variable [SeminormedAddCommGroup E] {G : Type*} [SeminormedAddCommGroup G] {f g : X → E} {a t : X}
  {r : E × E → G}

/-- **Absolute summability of a second-order remainder over the jumps.** Let `f` be càdlàg with left
values `g` and let `r (x, y) = o(‖y - x‖ ^ 2)` uniformly on compact sets. If the squares of the
jumps of `f` on `(a, t]` are summable, then so is `‖r (g s, f s)‖`. -/
theorem summable_norm_of_forall_norm_le_mul_sq (hf : IsCadlag f)
    (hg : ∀ s ∈ Ioc a t, Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 (g s)))
    (hr : ∀ K, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ →
      ‖r (x, y)‖ ≤ ε * ‖y - x‖ ^ 2)
    (hsq : Summable fun s : Ioc a t ↦ ‖f s - g s‖ ^ 2) :
    Summable fun s : Ioc a t ↦ ‖r (g s, f s)‖ := by
  refine TauCeti.summable_norm_of_forall_norm_le_mul_sq
    (hr _ (hf.isCompact_closure_image (isCompact_Icc (a := a) (b := t)))) (fun s ↦ ?_)
    (fun s ↦ subset_closure (mem_image_of_mem f (Ioc_subset_Icc_self s.property))) hsq
  have : Nonempty (Iio (s : X)) := ⟨⟨a, s.property.1⟩⟩
  refine mem_closure_of_tendsto (hg s s.property) ?_
  filter_upwards [eventually_ge_atTop ⟨a, s.property.1⟩] with v hv
  exact mem_image_of_mem f ⟨hv, (le_of_lt v.property).trans s.property.2⟩

/-- **Pathwise sums of a second-order remainder.** Let `f` be a càdlàg path with left values `g`,
and let `r` be continuous with `r (x, y) = o(‖y - x‖ ^ 2)` uniformly on compact sets. Along finer
and finer grids from `a` to `t` on which the sums of the squared increments of `f` stay bounded, the
sums of `r` over the increments of `f` converge to the sum of `r` over its jumps in `(a, t]`. The
limit series converges absolutely, by `IsRightContinuous.summable_norm_sub_sq_of_eventually_sum_le`
and `IsCadlag.summable_norm_of_forall_norm_le_mul_sq`. -/
theorem tendsto_sum_range_of_forall_norm_le_mul_sq [CompleteSpace G] (hf : IsCadlag f)
    (hg : ∀ s ∈ Ioc a t, Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 (g s))) (hrc : Continuous r)
    (hr : ∀ K, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ →
      ‖r (x, y)‖ ≤ ε * ‖y - x‖ ^ 2)
    {l : Filter κ} {u : κ → ℕ → X} {N : κ → ℕ}
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hua : ∀ k, u k 0 = a) (hut : ∀ k, u k (N k) = t)
    (hmesh : ∀ b c, a ≤ b → b < c → c ≤ t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c) {C : ℝ}
    (hC : ∀ᶠ k in l, ∑ i ∈ Finset.range (N k), ‖f (u k (i + 1)) - f (u k i)‖ ^ 2 ≤ C) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), r (f (u k i), f (u k (i + 1)))) l
      (𝓝 (∑' s : Ioc a t, r (g s, f s))) := by
  classical
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hsq := hf.isRightContinuous.summable_norm_sub_sq_of_eventually_sum_le hg hu hua hut hmesh hC
  refine TauCeti.tendsto_sum_range_of_forall_exists_finset hu hua hut hmesh
    (hf.summable_norm_of_forall_norm_le_mul_sq hg hr hsq).of_norm
    (fun s j hjN hj ↦ (hrc.tendsto _).comp (TauCeti.tendsto_prodMk_of_mem_Ioc hf.isRightContinuous
      hu hut hmesh s.property (hg s s.property) hjN hj))
    (fun k i ↦ sq_nonneg ‖f (u k (i + 1)) - f (u k i)‖) hC fun ε hε ↦ ?_
  -- Away from the finite set of the partition lemma, the increments are smaller than the `δ` of
  -- `hr`.
  obtain ⟨δ, hδ, hK⟩ := hr _ (hf.isCompact_closure_image (isCompact_Icc (a := a) (b := t))) ε hε
  obtain ⟨P, hP⟩ := hf.exists_finset_forall_dist_lt hδ t
  refine ⟨P.subtype (· ∈ Ioc a t), fun k i hi hPi ↦ ?_⟩
  have hmem (j : ℕ) (hj : j ≤ N k) : u k j ∈ Icc a t :=
    ⟨hua k ▸ hu k (Nat.zero_le _) hj (Nat.zero_le _), hut k ▸ hu k hj self_mem_Iic hj⟩
  have hfmem (j : ℕ) (hj : j ≤ N k) : f (u k j) ∈ closure (f '' Icc a t) :=
    subset_closure (mem_image_of_mem f (hmem j hj))
  refine hK _ (hfmem i hi.le) _ (hfmem (i + 1) hi) ?_
  rw [← dist_eq_norm_sub']
  refine hP _ _ (hu k hi.le hi i.le_succ) (hmem (i + 1) hi).2 fun p hp hpi ↦ ?_
  exact hPi ⟨p, (hmem i hi.le).1.trans_lt hpi.1, hpi.2.trans (hmem (i + 1) hi).2⟩
    (Finset.mem_subtype.2 hp) hpi

end IsCadlag
