/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Analysis.Normed.Group.InfiniteSum
import TauCeti.Analysis.QuadraticSums.Jumps
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.GridCell

/-!
# Sums over the cells of a grid along a càdlàg path

Let `u k 0 ≤ u k 1 ≤ ⋯ ≤ u k (N k)`, for `k` in an index type with a filter `l`, be finite grids
in `[a, t]` that become arbitrarily fine along `l`. For a càdlàg path `f` and a continuous
function `r` of two values of the path, with values in a complete space, this file computes the
limit of

  `∑ i < N k, r (f (u k i), f (u k (i + 1)))`

when `r (x, y)` is small compared with a nonnegative lower semicontinuous weight `w (x, y)` for
nearby values `x` and `y` of the path, and the sums of `w` over the same cells stay bounded. Since
`f` is càdlàg, only finitely many cells carry an increment larger than a given size, and each of
them contains one of finitely many times. Along the grids, the values of `f` at the endpoints of the
cell containing a given time `s` converge to `f(s-)` and `f s`
(`ContinuousWithinAt.tendsto_prodMk_of_mem_Ioc`), so the term of that cell converges to
`r (f(s-), f s)`. The other terms are negligible compared with the weights. By the general statement
`TauCeti.tendsto_sum_range_of_forall_exists_finset` on sums over the cells of grids, the limit is
therefore the sum `∑ s ∈ (a, t], r (f(s-), f s)` over all times, which converges absolutely if `l`
is not the trivial filter. If `r` vanishes on the diagonal, it is a sum over the jumps.

Two weights matter for change-of-variables formulas:

* `w (x, y) = ‖y - x‖ ^ 2`, when `r (x, y) = o(‖y - x‖ ^ 2)` uniformly on compact sets and the sums
  of squared increments stay bounded. When `r` is the second-order Taylor remainder of a `C²` map,
  the limit is the jump term of Itô's formula.
* The size of the increments of a càdlàg path of bounded variation, which gives the covariation of
  this path with another one (`IsCadlag.tendsto_sum_apply_sub_of_boundedVariationOn`).

## Conventions

* *Fine grids.* The grids become fine when every right neighbourhood within `[a, t]` of a time
  `s ∈ [a, t]` eventually contains a point `u k i ≥ s` of the grid, as in
  `IsLeast.exists_seq_monotone_grid`. This makes sense on every linearly ordered time set, without a
  distance. The grid eventually contains `t`, and every point of `[a, t)` with an immediate
  successor.
* *Left values.* The value `f(s-)` is the limit of `f` along the times strictly before `s`, that is
  along `atTop` on `Set.Iio s`. It is the limit from the left when `s` is a limit of earlier times,
  and the value of `f` at the predecessor of `s` when there is one, so that `f s - f(s-)` is the
  jump of `f` in continuous time and its increment in discrete time. The statements take a function
  `g` with `g s = f(s-)` for `s ∈ (a, t]`. One exists by
  `IsCadlag.exists_forall_tendsto_coe_Iio_atTop`, and it is `Function.leftLim f` when time is
  densely ordered (`IsCadlag.tendsto_coe_Iio_atTop_leftLim`).

## Main results

* `IsRightContinuous.summable_of_frequently_sum_le`: if the sums of a weight along the grids are
  frequently bounded by a constant, then the weights `w (f(s-), f s)` are summable. For the squared
  increments, this is `IsRightContinuous.summable_norm_sub_sq_of_frequently_sum_le`.
* `IsCadlag.summable_norm_of_forall_norm_le_mul`: if `r = O(w)` and the weights `w (f(s-), f s)` are
  summable, then the `r (f(s-), f s)` are absolutely summable. For `r (x, y) = O(‖y - x‖ ^ 2)`, this
  is `IsCadlag.summable_norm_of_forall_norm_le_mul_sq`.
* `IsCadlag.tendsto_sum_range_of_forall_norm_le_mul`: if `r = o(w)`, the sums of `r` along the grids
  converge to the sum of the `r (f(s-), f s)`. For a second-order remainder, this is
  `IsCadlag.tendsto_sum_range_of_forall_norm_le_mul_sq`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §27.1.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Ito/Pathwise.lean` by Rémy Degenne, declarations
`IsCadlag.summable_norm_of_isLittleO` and `IsCadlag.tendsto_sum_partitionIic_of_isLittleO`. The
statements are given here for arbitrary grids and weights, and the proof of the convergence is
different.
-/

public section

open Filter Function Set
open scoped Topology

namespace IsRightContinuous

variable {X κ : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X] {l : Filter κ}
  {u : κ → ℕ → X} {N : κ → ℕ} {a t : X}

/-- Let `f` be right-continuous with left values `g`, and let `w` be a nonnegative lower
semicontinuous function of two points. If the sums of `w` over the increments of `f` along finer and
finer grids in `[a, t]` are frequently bounded by a constant, then the family `w (g s, f s)`, over
all times `s` of `(a, t]`, is summable. This is the real-valued form of
`LowerSemicontinuous.tsum_le_liminf_sum_range`. -/
theorem summable_of_frequently_sum_le {E : Type*} [TopologicalSpace E] {f g : X → E}
    {w : E × E → ℝ} (hf : IsRightContinuous f)
    (hg : ∀ s ∈ Ioc a t, Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 (g s)))
    (hwc : LowerSemicontinuous w) (hw : ∀ p, 0 ≤ w p)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ Icc a t)
    (hfine : ∀ s ∈ Icc a t, ∀ U ∈ 𝓝[Icc a t ∩ Ici s] s,
      ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) {C : ℝ}
    (hC : ∃ᶠ k in l, ∑ i ∈ Finset.range (N k), w (f (u k i), f (u k (i + 1))) ≤ C) :
    Summable fun s : Ioc a t ↦ w (g s, f s) := by
  obtain ⟨k₀, -⟩ := hC.exists
  have : l.NeBot := hC.neBot
  have hat : a ≤ t := (huJ k₀ 0 (Nat.zero_le _)).1.trans (huJ k₀ 0 (Nat.zero_le _)).2
  have hφ : LowerSemicontinuous (uncurry fun x y : E ↦ ENNReal.ofReal (w (x, y))) :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous hwc ENNReal.ofReal_mono
  have hle := hφ.tsum_le_liminf_sum_range (left_mem_Icc.2 hat)
    (S := Ioc a t) (fun s hs ↦ ⟨Ioc_subset_Icc_self hs, hs.1⟩)
    (fun s _ ↦ (continuousWithinAt_Ioi_iff_Ici.1 (hf s)).mono inter_subset_right) hg hu huJ hfine
  refine (ENNReal.summable_toReal (hle.trans_lt ?_).ne).congr fun s ↦ ENNReal.toReal_ofReal (hw _)
  refine (liminf_le_of_frequently_le' (x := ENNReal.ofReal C) ?_).trans_lt ENNReal.ofReal_lt_top
  refine hC.mono fun k hk ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hw _]
  exact ENNReal.ofReal_le_ofReal hk

/-- **Square-summability of the jumps.** Let `f` be right-continuous with left values `g`, and
suppose that the sums of its squared increments along finer and finer grids in `[a, t]` are
frequently bounded by a constant. Then the squares of its jumps on `(a, t]` are summable. -/
theorem summable_norm_sub_sq_of_frequently_sum_le {E : Type*} [SeminormedAddCommGroup E]
    {f g : X → E} (hf : IsRightContinuous f)
    (hg : ∀ s ∈ Ioc a t, Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 (g s)))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ Icc a t)
    (hfine : ∀ s ∈ Icc a t, ∀ U ∈ 𝓝[Icc a t ∩ Ici s] s,
      ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) {C : ℝ}
    (hC : ∃ᶠ k in l, ∑ i ∈ Finset.range (N k), ‖f (u k (i + 1)) - f (u k i)‖ ^ 2 ≤ C) :
    Summable fun s : Ioc a t ↦ ‖f s - g s‖ ^ 2 :=
  have hwc : Continuous fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2 := by fun_prop
  hf.summable_of_frequently_sum_le (w := fun p ↦ ‖p.2 - p.1‖ ^ 2) hg
    hwc.lowerSemicontinuous (fun _ ↦ sq_nonneg _) hu huJ hfine hC

end IsRightContinuous

namespace IsCadlag

variable {X G : Type*} [ConditionallyCompleteLinearOrder X] [TopologicalSpace X] [OrderTopology X]
  [SeminormedAddCommGroup G] {a t : X}

section Weight

variable {E : Type*} [PseudoMetricSpace E] {f g : X → E} {r : E × E → G} {w : E × E → ℝ}

/-- Let `f` be càdlàg with left values `g`. If `‖r (x, y)‖` is at most a multiple of `w (x, y)` for
points `x` and `y` close to each other in the closure of the image of `[a, t]` under `f`, and the
family `w (g s, f s)`, over all times `s` of `(a, t]`, is summable, then so is `‖r (g s, f s)‖`. -/
theorem summable_norm_of_forall_norm_le_mul (hf : IsCadlag f)
    (hg : ∀ s ∈ Ioc a t, Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 (g s))) {c δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ x ∈ closure (f '' Icc a t), ∀ y ∈ closure (f '' Icc a t), dist x y < δ →
      ‖r (x, y)‖ ≤ c * w (x, y))
    (hw : Summable fun s : Ioc a t ↦ w (g s, f s)) :
    Summable fun s : Ioc a t ↦ ‖r (g s, f s)‖ := by
  obtain ⟨F, hF, -⟩ := hf.exists_finset_dist_lt hg hδ
  refine (hw.mul_left c).of_norm_bounded_eventually ?_
  filter_upwards [F.eventually_cofinite_notMem] with s hs
  have hgs : g s ∈ closure (f '' Icc a t) := isClosed_closure.mem_of_tendsto_coe_Iio_atTop
    s.property.1 (hg s s.property) fun _ hx ↦
      subset_closure (mem_image_of_mem f ⟨hx.1, hx.2.le.trans s.property.2⟩)
  simpa using hr _ hgs _
    (subset_closure (mem_image_of_mem f (Ioc_subset_Icc_self s.property))) (hF s hs)

/-- **Sums along grids of a càdlàg path converge to a sum over all times.** Let `f` be a càdlàg path
with left values `g`, and let `r` be a continuous function of two points, small compared with a
nonnegative lower semicontinuous weight `w` for nearby points of the closure of the image of
`[a, t]` under `f`. Along finer and finer grids in `[a, t]` on which the sums of `w` over the
increments of `f` stay bounded, the sums of `r` converge to the sum of `r (g s, f s)` over all times
`s` of `(a, t]`. If `r` vanishes on the diagonal, this is a sum over the jumps of `f`. If `l` is not
the trivial filter, the limit series converges absolutely, by
`IsRightContinuous.summable_of_frequently_sum_le` and
`IsCadlag.summable_norm_of_forall_norm_le_mul`. -/
theorem tendsto_sum_range_of_forall_norm_le_mul [CompleteSpace G] (hf : IsCadlag f)
    (hg : ∀ s ∈ Ioc a t, Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 (g s)))
    (hrc : Continuous r) (hwc : LowerSemicontinuous w) (hw : ∀ p, 0 ≤ w p)
    (hr : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ closure (f '' Icc a t), ∀ y ∈ closure (f '' Icc a t),
      dist x y < δ → ‖r (x, y)‖ ≤ ε * w (x, y))
    {κ : Type*} {l : Filter κ} {u : κ → ℕ → X} {N : κ → ℕ}
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ Icc a t)
    (hfine : ∀ s ∈ Icc a t, ∀ U ∈ 𝓝[Icc a t ∩ Ici s] s,
      ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) {C : ℝ}
    (hC : ∀ᶠ k in l, ∑ i ∈ Finset.range (N k), w (f (u k i), f (u k (i + 1))) ≤ C) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), r (f (u k i), f (u k (i + 1)))) l
      (𝓝 (∑' s : Ioc a t, r (g s, f s))) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hsw :=
    hf.isRightContinuous.summable_of_frequently_sum_le hg hwc hw hu huJ hfine hC.frequently
  obtain ⟨k₀⟩ := l.nonempty_of_neBot
  have hat : a ≤ t := (huJ k₀ 0 (Nat.zero_le _)).1.trans (huJ k₀ 0 (Nat.zero_le _)).2
  have hSJ : Ioc a t ⊆ Icc a t ∩ Ioi a := fun s hs ↦ ⟨Ioc_subset_Icc_self hs, hs.1⟩
  obtain ⟨δ₁, hδ₁, hr₁⟩ := hr 1 one_pos
  refine TauCeti.tendsto_sum_range_of_forall_exists_finset (left_mem_Icc.2 hat) hSJ hu hfine
    (hf.summable_norm_of_forall_norm_le_mul hg hδ₁ hr₁ hsw).of_norm
    (fun s j hj ↦ (hrc.tendsto _).comp
      (((continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous s)).mono
        inter_subset_right).tendsto_prodMk_of_mem_Ioc (left_mem_Icc.2 hat) hu huJ hfine
          (hSJ s.property) (hg s s.property) hj))
    (fun k i ↦ hw (f (u k i), f (u k (i + 1)))) hC fun ε hε ↦ ?_
  -- Away from a finite set of times, the increments are smaller than the `δ` of `hr`.
  obtain ⟨δ, hδ, hK⟩ := hr ε hε
  obtain ⟨P, -, hP⟩ := hf.exists_finset_dist_lt hg hδ
  refine ⟨P, fun k i hi hPi ↦ ?_⟩
  have hfmem (j : ℕ) (hj : j ≤ N k) : f (u k j) ∈ closure (f '' Icc a t) :=
    subset_closure (mem_image_of_mem f (huJ k j hj))
  exact hK _ (hfmem i hi.le) _ (hfmem (i + 1) hi)
    (hP _ _ (huJ k i hi.le).1 (hu k hi.le hi i.le_succ) (huJ k (i + 1) hi).2 hPi)

end Weight

section SecondOrder

variable {E : Type*} [SeminormedAddCommGroup E] {f g : X → E} {r : E × E → G}

/-- **Absolute summability of a second-order remainder over the jumps.** Let `f` be càdlàg with left
values `g` and let `r (x, y) = O(‖y - x‖ ^ 2)` as `‖y - x‖ → 0`, uniformly on compact sets. If the
squares of the jumps of `f` on `(a, t]` are summable, then so is `‖r (g s, f s)‖`. -/
theorem summable_norm_of_forall_norm_le_mul_sq (hf : IsCadlag f)
    (hg : ∀ s ∈ Ioc a t, Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 (g s)))
    (hr : ∀ K, IsCompact K → ∃ δ > 0, ∃ c, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ →
      ‖r (x, y)‖ ≤ c * ‖y - x‖ ^ 2)
    (hsq : Summable fun s : Ioc a t ↦ ‖f s - g s‖ ^ 2) :
    Summable fun s : Ioc a t ↦ ‖r (g s, f s)‖ := by
  refine TauCeti.summable_norm_of_forall_norm_le_mul_sq
    (hr _ (hf.isCompact_closure_image (isCompact_Icc (a := a) (b := t)))) (fun s ↦ ?_)
    (fun s ↦ subset_closure (mem_image_of_mem f (Ioc_subset_Icc_self s.property))) hsq
  exact isClosed_closure.mem_of_tendsto_coe_Iio_atTop s.property.1 (hg s s.property)
    fun _ hx ↦ subset_closure (mem_image_of_mem f ⟨hx.1, hx.2.le.trans s.property.2⟩)

/-- **Pathwise sums of a second-order remainder.** Let `f` be a càdlàg path with left values `g`,
and let `r` be continuous with `r (x, y) = o(‖y - x‖ ^ 2)` uniformly on compact sets. Along finer
and finer grids in `[a, t]` on which the sums of the squared increments of `f` stay bounded, the
sums of `r` over the increments of `f` converge to the sum of `r` over its jumps in `(a, t]`. If
`l` is not the trivial filter, the limit series converges absolutely, by
`IsRightContinuous.summable_norm_sub_sq_of_frequently_sum_le` and
`IsCadlag.summable_norm_of_forall_norm_le_mul_sq`. -/
theorem tendsto_sum_range_of_forall_norm_le_mul_sq [CompleteSpace G] (hf : IsCadlag f)
    (hg : ∀ s ∈ Ioc a t, Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 (g s))) (hrc : Continuous r)
    (hr : ∀ K, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ →
      ‖r (x, y)‖ ≤ ε * ‖y - x‖ ^ 2)
    {κ : Type*} {l : Filter κ} {u : κ → ℕ → X} {N : κ → ℕ}
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ Icc a t)
    (hfine : ∀ s ∈ Icc a t, ∀ U ∈ 𝓝[Icc a t ∩ Ici s] s,
      ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) {C : ℝ}
    (hC : ∀ᶠ k in l, ∑ i ∈ Finset.range (N k), ‖f (u k (i + 1)) - f (u k i)‖ ^ 2 ≤ C) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), r (f (u k i), f (u k (i + 1)))) l
      (𝓝 (∑' s : Ioc a t, r (g s, f s))) := by
  have hwc : Continuous fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2 := by fun_prop
  refine hf.tendsto_sum_range_of_forall_norm_le_mul (w := fun p ↦ ‖p.2 - p.1‖ ^ 2) hg hrc
    hwc.lowerSemicontinuous (fun _ ↦ sq_nonneg _) (fun ε hε ↦ ?_) hu huJ hfine hC
  obtain ⟨δ, hδ, h⟩ := hr _ (hf.isCompact_closure_image (isCompact_Icc (a := a) (b := t))) ε hε
  exact ⟨δ, hδ, fun x hx y hy hxy ↦ h x hx y hy (dist_eq_norm_sub' x y ▸ hxy)⟩

end SecondOrder

end IsCadlag
