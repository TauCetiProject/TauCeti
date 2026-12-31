/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Analysis.Normed.Group.InfiniteSum
import TauCeti.Analysis.QuadraticSums.Jumps
import TauCeti.Topology.Order.GridCell

/-!
# Pathwise sums of a second-order remainder along a càdlàg path

Let `u k 0 ≤ u k 1 ≤ ⋯ ≤ u k (N k)`, for `k` in an index type with a filter `l`, be finite grids
in `[a, t]` that become arbitrarily fine along `l`. For a càdlàg path `f` and a continuous
function `r` of two values of the path, this file computes the limit of

  `∑ i < N k, r (f (u k i), f (u k (i + 1)))`

when `r (x, y) = o(‖y - x‖ ^ 2)` uniformly on compact sets and the sums of squared increments
`∑ i < N k, ‖f (u k (i + 1)) - f (u k i)‖ ^ 2` stay bounded. Since `f` is càdlàg, only finitely many
cells carry an increment larger than a given size, and each of them contains one of finitely many
times. Along the grids, the values of `f` at the endpoints of the cell containing a given time `s`
converge to `f(s-)` and `f s` (`ContinuousWithinAt.tendsto_prodMk_of_mem_Ioc`), so the term of that
cell converges to `r (f(s-), f s)`. The other terms are negligible compared with the squared
increments. By the general statement `TauCeti.tendsto_sum_range_of_forall_exists_finset` on sums
over the cells of grids, the limit is therefore the sum over the jumps
`∑ s ∈ (a, t], r (f(s-), f s)`, which converges absolutely. When `r` is the second-order Taylor
remainder of a `C²` map, this is the jump term of Itô's formula.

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

* `IsRightContinuous.summable_norm_sub_sq_of_eventually_sum_le`: if the sums of squared increments
  along the grids stay bounded, then the squares of the jumps are summable.
* `IsCadlag.summable_norm_of_forall_norm_le_mul_sq`: a function `r (x, y) = O(‖y - x‖ ^ 2)` is
  absolutely summable over the jumps of a càdlàg path, if the squares of the jumps are summable.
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

open Filter Function Set
open scoped Topology

namespace TauCeti

/-- **Square-summability of the jumps.** Let `f` be right-continuous with left values `g`, and
suppose that the sums of its squared increments along finer and finer grids in `[a, t]` stay
bounded. Then the squares of its jumps on `(a, t]` are summable. This is the real-valued form of
`LowerSemicontinuous.tsum_le_liminf_sum_range` for the squared increments. -/
theorem _root_.IsRightContinuous.summable_norm_sub_sq_of_eventually_sum_le {X κ E : Type*}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X] [SeminormedAddCommGroup E]
    {l : Filter κ} [l.NeBot] {u : κ → ℕ → X} {N : κ → ℕ} {a t : X} {f g : X → E}
    (hf : IsRightContinuous f)
    (hg : ∀ s ∈ Ioc a t, Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 (g s)))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ Icc a t)
    (hfine : ∀ s ∈ Icc a t, ∀ U ∈ 𝓝[Icc a t ∩ Ici s] s,
      ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) {C : ℝ}
    (hC : ∀ᶠ k in l, ∑ i ∈ Finset.range (N k), ‖f (u k (i + 1)) - f (u k i)‖ ^ 2 ≤ C) :
    Summable fun s : Ioc a t ↦ ‖f s - g s‖ ^ 2 := by
  obtain ⟨k₀⟩ := l.nonempty_of_neBot
  have hat : a ≤ t := (huJ k₀ 0 (Nat.zero_le _)).1.trans (huJ k₀ 0 (Nat.zero_le _)).2
  have hφ : Continuous (uncurry fun x y : E ↦ ENNReal.ofReal (‖y - x‖ ^ 2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2)
  have hle := hφ.lowerSemicontinuous.tsum_le_liminf_sum_range (left_mem_Icc.2 hat)
    (S := Ioc a t) (fun s hs ↦ ⟨Ioc_subset_Icc_self hs, hs.1⟩)
    (fun s _ ↦ (continuousWithinAt_Ioi_iff_Ici.1 (hf s)).mono inter_subset_right) hg hu huJ hfine
  refine (ENNReal.summable_toReal (hle.trans_lt ?_).ne).congr fun s ↦
    ENNReal.toReal_ofReal (by positivity)
  refine (liminf_le_of_frequently_le' (x := ENNReal.ofReal C) ?_).trans_lt ENNReal.ofReal_lt_top
  refine (hC.mono fun k hk ↦ ?_).frequently
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  exact ENNReal.ofReal_le_ofReal hk

end TauCeti

namespace IsCadlag

variable {X E G : Type*} [TopologicalSpace X] [SeminormedAddCommGroup E] [SeminormedAddCommGroup G]
  {f g : X → E} {a t : X} {r : E × E → G}

/-- **Absolute summability of a second-order remainder over the jumps.** Let `f` be càdlàg with left
values `g` and let `r (x, y) = O(‖y - x‖ ^ 2)` as `‖y - x‖ → 0`, uniformly on compact sets. If the
squares of the jumps of `f` on `(a, t]` are summable, then so is `‖r (g s, f s)‖`. -/
theorem summable_norm_of_forall_norm_le_mul_sq [ConditionallyCompleteLinearOrder X]
    [OrderTopology X] (hf : IsCadlag f)
    (hg : ∀ s ∈ Ioc a t, Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 (g s)))
    (hr : ∀ K, IsCompact K → ∃ δ > 0, ∃ c, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ →
      ‖r (x, y)‖ ≤ c * ‖y - x‖ ^ 2)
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
and finer grids in `[a, t]` on which the sums of the squared increments of `f` stay bounded, the
sums of `r` over the increments of `f` converge to the sum of `r` over its jumps in `(a, t]`. If `l`
is a nontrivial filter, the limit series converges absolutely, by
`IsRightContinuous.summable_norm_sub_sq_of_eventually_sum_le` and
`IsCadlag.summable_norm_of_forall_norm_le_mul_sq`. -/
theorem tendsto_sum_range_of_forall_norm_le_mul_sq [ConditionallyCompleteLinearOrder X]
    [OrderTopology X] [CompleteSpace G] (hf : IsCadlag f)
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
  classical
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hsq := hf.isRightContinuous.summable_norm_sub_sq_of_eventually_sum_le hg hu huJ hfine hC
  obtain ⟨k₀⟩ := l.nonempty_of_neBot
  have hat : a ≤ t := (huJ k₀ 0 (Nat.zero_le _)).1.trans (huJ k₀ 0 (Nat.zero_le _)).2
  have hSJ : Ioc a t ⊆ Icc a t ∩ Ioi a := fun s hs ↦ ⟨Ioc_subset_Icc_self hs, hs.1⟩
  have hrO K (hK : IsCompact K) : ∃ δ > 0, ∃ c, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ →
      ‖r (x, y)‖ ≤ c * ‖y - x‖ ^ 2 :=
    (hr K hK 1 one_pos).imp fun _ h ↦ ⟨h.1, 1, h.2⟩
  refine TauCeti.tendsto_sum_range_of_forall_exists_finset (left_mem_Icc.2 hat) hSJ hu hfine
    (hf.summable_norm_of_forall_norm_le_mul_sq hg hrO hsq).of_norm
    (fun s j hj ↦ (hrc.tendsto _).comp
      (((continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous s)).mono
        inter_subset_right).tendsto_prodMk_of_mem_Ioc (left_mem_Icc.2 hat) hu huJ hfine
          (hSJ s.property) (hg s s.property) hj))
    (fun k i ↦ sq_nonneg ‖f (u k (i + 1)) - f (u k i)‖) hC fun ε hε ↦ ?_
  -- Away from the finite set of the partition lemma, the increments are smaller than the `δ` of
  -- `hr`.
  obtain ⟨δ, hδ, hK⟩ := hr _ (hf.isCompact_closure_image (isCompact_Icc (a := a) (b := t))) ε hε
  obtain ⟨P, hP⟩ := hf.exists_finset_forall_dist_lt hδ a t
  refine ⟨P.subtype (· ∈ Ioc a t), fun k i hi hPi ↦ ?_⟩
  have hfmem (j : ℕ) (hj : j ≤ N k) : f (u k j) ∈ closure (f '' Icc a t) :=
    subset_closure (mem_image_of_mem f (huJ k j hj))
  refine hK _ (hfmem i hi.le) _ (hfmem (i + 1) hi) ?_
  rw [← dist_eq_norm_sub']
  refine hP _ _ (huJ k i hi.le).1 (hu k hi.le hi i.le_succ) (huJ k (i + 1) hi).2
    fun p hp hpi ↦ ?_
  exact hPi ⟨p, (huJ k i hi.le).1.trans_lt hpi.1, hpi.2.trans (huJ k (i + 1) hi).2⟩
    (Finset.mem_subtype.2 hp) hpi

end IsCadlag
