/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import TauCeti.Topology.Order.Cadlag.Jumps
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Normed.Group.InfiniteSum
import TauCeti.Topology.Order.GridCell

/-!
# Pathwise sums of a second-order remainder along a càdlàg path

Let `u k 0 ≤ u k 1 ≤ ⋯ ≤ u k (N k)`, for `k` in an index type with a filter `l`, be finite grids
from `a` to `t` that become arbitrarily fine along `l`. For a càdlàg path `f` and a continuous
function `r` of two values of the path, this file computes the limit of

  `∑ i < N k, r (f (u k i), f (u k (i + 1)))`

when `r (x, y) = o(‖y - x‖ ^ 2)` uniformly on compact sets and the sums of squared increments
`∑ i < N k, ‖f (u k (i + 1)) - f (u k i)‖ ^ 2` stay bounded. Since `f` is càdlàg, only finitely many
cells carry an increment larger than a given size, and each of them contains one of finitely many
times. Along the grids, the values of `f` at the endpoints of the cell containing a given time `s`
converge to `f(s-)` and `f s`, so the term of that cell converges to `r (f(s-), f s)`. The other
terms are negligible compared with the squared increments. By the general statement
`TauCeti.tendsto_sum_range_of_forall_exists_finset` on sums over the cells of grids, the limit is
therefore the sum over the jumps `∑ s ∈ (a, t], r (f(s-), f s)`, which converges absolutely. When
`r` is the second-order Taylor remainder of a `C²` map, this is the jump term of Itô's formula.

## Conventions

* *Fine grids.* The grids become fine when, for all `b < c` in `[a, t]`, the grid eventually has a
  point in `[b, c)`. This makes sense on every linearly ordered time set, without a distance. If the
  time set has gaps, it says that the grid eventually contains every point of `[a, t)` with an
  immediate successor.
* *Left values.* The value `f(s-)` is the limit of `f` along the times strictly before `s`, that is
  along `atTop` on `Set.Iio s`. It is the limit from the left when `s` is a limit of earlier times,
  and the value of `f` at the predecessor of `s` when there is one, so that `f s - f(s-)` is the
  jump of `f` in continuous time and its increment in discrete time. The statements take a function
  `g` with `g s = f(s-)` for `s ∈ (a, t]`. One exists by
  `IsCadlag.exists_forall_tendsto_coe_Iio_atTop`, and it is `Function.leftLim f` when time is
  densely ordered (`IsCadlag.tendsto_atTop_Iio_leftLim`).

## Main results

* `IsRightContinuous.tendsto_prodMk_of_mem_Ioc`: along finer and finer grids, the values of a
  right-continuous path at the endpoints of the cell containing `s` converge to `(f(s-), f s)`.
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

open Filter Set
open scoped Topology

namespace TauCeti

section Grid

variable {X κ : Type*} [LinearOrder X] {l : Filter κ} {u : κ → ℕ → X} {N : κ → ℕ} {a t : X}

/-- If the grids become fine, the values of a right-continuous path `f` at the endpoints of the cell
containing a time `s` converge to the left value `x` of `f` at `s` and to `f s`. -/
theorem _root_.IsRightContinuous.tendsto_prodMk_of_mem_Ioc [TopologicalSpace X] [OrderTopology X]
    {E : Type*} [TopologicalSpace E] {f : X → E} (hf : IsRightContinuous f)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hut : ∀ k, u k (N k) = t)
    (hmesh : ∀ b c, a ≤ b → b < c → c ≤ t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c)
    {s : X} (hs : s ∈ Ioc a t) {x : E} (hx : Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 x))
    {j : κ → ℕ} (hjN : ∀ k, j k < N k) (hj : ∀ k, s ∈ Ioc (u k (j k)) (u k (j k + 1))) :
    Tendsto (fun k ↦ (f (u k (j k)), f (u k (j k + 1)))) l (𝓝 (x, f s)) :=
  (hx.comp (tendsto_atTop_Iio_of_mem_Ioc hu hmesh hs hjN hj)).prodMk_nhds
    ((continuousWithinAt_Ioi_iff_Ici.1 (hf s)).tendsto.comp
      (tendsto_nhdsGE_of_mem_Ioc hu hut hmesh hs hjN hj))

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
  obtain ⟨J, hJN, hJ⟩ := exists_forall_lt_and_forall_mem_Ioc hua hut
  refine summable_of_sum_le (c := C) (fun _ ↦ by positivity) fun S ↦ ?_
  have hcont : Continuous fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2 := by fun_prop
  refine le_of_tendsto (tendsto_sum_image_of_mem_Ioc hu hmesh hJN hJ
    (φ := fun k i ↦ ‖f (u k (i + 1)) - f (u k i)‖ ^ 2) (fun s ↦ (hcont.tendsto _).comp
      (hf.tendsto_prodMk_of_mem_Ioc hu hut hmesh s.property (hg s s.property) (hJN s) (hJ s))) S) ?_
  filter_upwards [hC] with k hk
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity).trans hk
  exact Finset.image_subset_iff.2 fun s _ ↦ Finset.mem_range.2 (hJN s k)

end Grid

end TauCeti

namespace IsCadlag

variable {X E κ : Type*} [ConditionallyCompleteLinearOrderBot X] [TopologicalSpace X]
  [OrderTopology X] [SeminormedAddCommGroup E] {G : Type*} [SeminormedAddCommGroup G]
  {f g : X → E} {a t : X} {r : E × E → G}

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
  have hrO K (hK : IsCompact K) : ∃ δ > 0, ∃ c, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ →
      ‖r (x, y)‖ ≤ c * ‖y - x‖ ^ 2 :=
    (hr K hK 1 one_pos).imp fun _ h ↦ ⟨h.1, 1, h.2⟩
  refine TauCeti.tendsto_sum_range_of_forall_exists_finset hu hua hut hmesh
    (hf.summable_norm_of_forall_norm_le_mul_sq hg hrO hsq).of_norm
    (fun s j hjN hj ↦ (hrc.tendsto _).comp (hf.isRightContinuous.tendsto_prodMk_of_mem_Ioc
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
