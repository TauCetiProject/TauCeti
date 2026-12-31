/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences
public import TauCeti.Data.Finset.GridNext
public import TauCeti.Topology.Order.Cadlag.OscillationExit
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Data.Fin.Crossing
import TauCeti.Data.Set.Finite
import TauCeti.Order.CompleteLattice.OfIsLUB
import TauCeti.Topology.EMetricSpace.Truncated
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.Compact
import TauCeti.Topology.Sequences

/-!
# Partitions, jumps and relative compactness of càdlàg paths

This file proves the basic finiteness and compactness properties of a càdlàg function `f`, the
facts that make the Skorokhod space of càdlàg paths workable.

* `IsCadlag.exists_partition_dist_lt`: for every `ε > 0` and horizon `T`, there is a partition
  `⊥ = t₀ < t₁ < ⋯ < tᵥ = T` such that any two values of `f` on each half-open interval
  `[tᵢ, tᵢ₊₁)` lie at distance less than `ε` (Billingsley's Lemma 1 of §12).
* `IsCadlag.exists_partition_edist_lt`: the same partition lemma for paths valued in a
  pseudo-emetric space, with `edist (f s) (f r) < ε` on every cell.
* `IsCadlag.exists_finset_forall_dist_lt`: on `[a, b]`, a path has increments smaller than `ε` over
  all intervals `(x, y]` which avoid a suitable finite set of times.
  `IsCadlag.exists_finset_forall_gridNext_dist_le`: on every cell of a suitable finite grid, the
  path and its left values stay within `ε` of the value at the left endpoint.
* `IsCadlag.exists_finset_dist_lt`: such a finite set of times of `(a, b]` also contains all the
  times at which the left value and the value of the path are at distance at least `ε`. Here the
  left value is the value at the predecessor if there is one, and the left limit otherwise.
* `IsCadlag.finite_setOf_dist_leftLim_gt`: before any horizon `T`, only finitely many times
  carry a jump `dist (f.leftLim t) (f t)` larger than a given `ε > 0`, so the jumps before `T`
  are bounded (`IsCadlag.exists_forall_dist_leftLim_le`);
  `IsCadlag.finite_setOf_dist_gt_of_tendsto_coe_Iio` is the version for jumps measured from the
  limit along the times strictly before `t`, which is the value at the predecessor of `t` when
  there is one;
  `IsCadlag.finite_setOf_edist_leftLim_gt`: the same finiteness for `edist`, for paths valued in a
  pseudo-emetric space;
  `IsCadlag.finite_setOf_dist_leftLim_ge`: if `f` has a limit at infinity, only finitely many
  times in all carry a jump of size at least `ε > 0`;
  `IsCadlag.countable_setOf_dist_leftLim_pos`: the jump times form a countable set.
* `IsCadlag.finite_Ioc_inter_support_jump`: for a path in a seminormed group and a function `g`
  vanishing on a ball about `0`, the sum of `g` over the jumps in `(a, b]` has only finitely many
  nonzero terms; `IsCadlag.tendsto_finsum_mem_jump`: this sum passes to pointwise limits of
  functions vanishing on a common ball.
* `IsCadlag.eventually_edist_lt`: near a time `t`, any two values of `f` are closer than any bound
  exceeding the jump of `f` at `t`.
* `IsCadlag.exists_pos_dist_lt`: near a time `p`, the endpoint values over a cell containing `p` are
  close to the left limit and the value at `p`, and over any other cell they are close to each
  other; `IsCadlag.exists_pos_norm_sub_lt`: for a path in a seminormed group, the increment over a
  cell containing `p` is therefore close to the jump at `p`, and over any other cell close to `0`.
* `IsCadlag.exists_pos_forall_exists_dist_lt_or_dist_lt`: on `[S, T]`, every short enough cell
  either contains a time `p` at which the endpoint values are close to the left limit and the value
  at `p`, or has endpoint values close to each other.
* `IsCadlag.exists_pos_dist_lt_add`: on `[S, T]`, the distance between the endpoint values over a
  short enough cell exceeds the largest jump in the cell by less than any given `η > 0`.
* `IsCadlag.exists_pos_forall_neg_lt_sub`: on `[S, T]`, a càdlàg real path without negative jumps
  has increments larger than `-η` over every short enough cell.
* `IsCadlag.tendsto_subseq`: along any sequence of times in a compact set, the values of `f`
  have a subsequence converging to a value `f σ` or a left limit `f.leftLim σ` at a time `σ` of
  that set. Consequently the closure of the image of a compact set consists of values and left
  limits (`IsCadlag.closure_image_subset`) and is compact (`IsCadlag.isCompact_closure_image`).

The partition lemmas and the statements on the jumps `dist (f.leftLim t) (f t)` take the time domain
to be a conditionally complete linear order with a bottom element, such as `ℝ≥0`. The jumps are read
off from the iterated oscillation exit times `TauCeti.oscillationExit`: a jump of size at least `2ε`
can only occur at an `ε`-oscillation exit time
(`IsCadlag.exists_oscillationExit_eq_of_two_mul_le_dist_leftLim`). This also holds for the jump from
the limit of the path along the times strictly before `t`, which is the value at the predecessor of
`t` when there is one (`IsCadlag.exists_oscillationExit_eq_of_two_mul_le_dist`), so that every jump
of this kind occurs at an exit time of level `1 / (k + 1)` for some `k`
(`IsCadlag.exists_oscillationExit_eq_of_not_tendsto`). The statements on finite sets of
exceptional times in `[a, b]` and on compact sets need no bottom element and also apply to `ℝ`;
`IsCadlag.exists_finset_forall_dist_lt` and `IsCadlag.exists_finset_forall_gridNext_dist_le` only
need a linear order whose closed intervals are compact (`CompactIccSpace`), and
`IsCadlag.eventually_edist_lt` needs only a linear order with the order topology. The estimates over
short cells take the time domain to be a linearly ordered pseudo-metric space with the order
topology; the uniform estimates `IsCadlag.exists_pos_forall_exists_dist_lt_or_dist_lt`,
`IsCadlag.exists_pos_dist_lt_add` and `IsCadlag.exists_pos_forall_neg_lt_sub` on `[S, T]` also need
closed intervals to be compact (`CompactIccSpace`).

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12,
  Lemma 1 and the discussion following it, p. 122.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Lemma 5.1.
-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace IsCadlag

section Jumps

variable {X E : Type*} [ConditionallyCompleteLinearOrderBot X] [TopologicalSpace X]
  [OrderTopology X] [PseudoMetricSpace E] {f : X → E}

/-- A time `t` at which the value of a càdlàg path is at distance at least `2ε` (`ε > 0`) from the
left value `y` of the path is one of its iterated `ε`-oscillation exit times. The left value is the
limit along `atTop` on `Iio t`: the left limit, or the value at the predecessor of `t` when there is
one. -/
theorem exists_oscillationExit_eq_of_two_mul_le_dist (hf : IsCadlag f) {ε : ℝ} (hε : 0 < ε)
    {t : X} {y : E} (hy : Tendsto (fun s : Iio t ↦ f s) atTop (𝓝 y))
    (ht : 2 * ε ≤ dist y (f t)) : ∃ n, TauCeti.oscillationExit f ε n = t := by
  obtain ⟨n, hle, hlt⟩ := hf.exists_mem_Ico_oscillationExit hε t
  refine ⟨n, (eq_or_lt_of_le hle).resolve_right fun hlt' ↦ ?_⟩
  rw [TauCeti.oscillationExit_succ] at hlt
  -- The path stays within `ε` of its value at the last exit time, from this time until `t`.
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 hlt'.ne_top
  have hut : u < t := WithTop.coe_lt_coe.1 (hu ▸ hlt')
  have : Nonempty (Iio t) := ⟨u, hut⟩
  have hleft : dist y (f (TauCeti.oscillationExit f ε n).untopA) ≤ ε := by
    refine le_of_tendsto (hy.dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop (⟨u, hut⟩ : Iio t)] with s hs
    exact (TauCeti.dist_lt_of_lt_oscillationExitAfter hε (hu ▸ WithTop.coe_le_coe.2 hs)
      ((WithTop.coe_lt_coe.2 s.property).trans hlt)).le
  have hval := TauCeti.dist_lt_of_lt_oscillationExitAfter hε hle hlt
  have := dist_triangle_right y (f t) (f (TauCeti.oscillationExit f ε n).untopA)
  linarith

/-- A time at which a càdlàg path jumps by at least `2ε` (`ε > 0`) is one of its iterated
`ε`-oscillation exit times. -/
theorem exists_oscillationExit_eq_of_two_mul_le_dist_leftLim (hf : IsCadlag f) {ε : ℝ}
    (hε : 0 < ε) {t : X} (ht : 2 * ε ≤ dist (f.leftLim t) (f t)) :
    ∃ n, TauCeti.oscillationExit f ε n = t := by
  obtain ⟨f', hf', h⟩ := hf.exists_forall_tendsto_coe_Iio_atTop
  rcases h t with h | h
  · rw [h, dist_self] at ht
    linarith
  · exact hf.exists_oscillationExit_eq_of_two_mul_le_dist hε (hf' t) (h ▸ ht)

/-- A time `t` at which a càdlàg path jumps, that is at which it does not converge to `f t` along
the times strictly before `t`, is one of its iterated `1 / (k + 1)`-oscillation exit times for some
`k`. -/
theorem exists_oscillationExit_eq_of_not_tendsto (hf : IsCadlag f) {t : X}
    (ht : ¬ Tendsto (fun s : Iio t ↦ f s) atTop (𝓝 (f t))) :
    ∃ k n : ℕ, TauCeti.oscillationExit f (1 / (k + 1)) n = t := by
  obtain ⟨f', hf', -⟩ := hf.exists_forall_tendsto_coe_Iio_atTop
  have hpos : 0 < dist (f' t) (f t) := dist_nonneg.lt_of_ne' fun h ↦
    ht ((Metric.inseparable_iff.2 h).nhds_eq ▸ hf' t)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hpos)
  exact ⟨k, hf.exists_oscillationExit_eq_of_two_mul_le_dist Nat.one_div_pos_of_nat (hf' t)
    (by linarith)⟩

/-- **Billingsley's partition lemma.** For `ε > 0` and every horizon `T`, a càdlàg path admits a
partition `⊥ = p 0 < p 1 < ⋯ < p v = T` such that on each half-open interval `[p i, p (i + 1))`
any two values of the path lie at distance less than `ε`. -/
theorem exists_partition_dist_lt (hf : IsCadlag f) {ε : ℝ} (hε : 0 < ε) (T : X) :
    ∃ (v : ℕ) (p : Fin (v + 1) → X), p 0 = ⊥ ∧ p (Fin.last v) = T ∧ StrictMono p ∧
      ∀ i : Fin v, ∀ s ∈ Ico (p i.castSucc) (p i.succ), ∀ r ∈ Ico (p i.castSucc) (p i.succ),
        dist (f s) (f r) < ε := by
  -- The partition consists of the `ε / 2`-oscillation exit times before `T`, followed by `T`.
  set τ := TauCeti.oscillationExit f (ε / 2) with hτ
  obtain ⟨v, hTv, hτT⟩ := hf.exists_le_oscillationExit_and_forall_lt (half_pos hε) T
  let q : ℕ → X := fun n ↦ min ((τ n).untopD T) T
  have hq (n : ℕ) : (q n : WithTop X) = min (τ n) T := by
    cases h : τ n <;> simp [q, h]
  have hq_lt {n : ℕ} (hn : n < v) : (q n : WithTop X) = τ n := by
    rw [hq, min_eq_left (hτT n hn).le]
  have hτ_succ (n : ℕ) : τ (n + 1) = TauCeti.oscillationExitAfter f (ε / 2) (τ n) :=
    TauCeti.oscillationExit_succ f (ε / 2) n
  refine ⟨v, fun i ↦ q i, ?_, ?_, ?_, fun i s hs r hr ↦ ?_⟩
  · dsimp only
    rw [← WithTop.coe_eq_coe, Fin.val_zero, hq, hτ, TauCeti.oscillationExit_zero]
    exact min_eq_left (WithTop.coe_le_coe.2 bot_le)
  · dsimp only
    rw [← WithTop.coe_eq_coe, Fin.val_last, hq]
    exact min_eq_right hTv
  · refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    rw [← WithTop.coe_lt_coe, Fin.val_succ, Fin.val_castSucc, hq_lt i.isLt, hq, hτ_succ]
    exact lt_min (hf.lt_oscillationExitAfter (half_pos hε) (hτT i i.isLt).ne_top) (hτT i i.isLt)
  -- Two values on `[p i, p (i + 1)) ⊆ [τ i, τ (i + 1))` are at distance less than `2 (ε / 2)`.
  simp only [Fin.val_succ, Fin.val_castSucc] at hs hr
  have hmem {s : X} (hs : s ∈ Ico (q i) (q (i + 1))) :
      (s : WithTop X) ∈ Ico (τ i) (TauCeti.oscillationExitAfter f (ε / 2) (τ i)) := by
    rw [← hτ_succ, ← hq_lt i.isLt]
    exact ⟨WithTop.coe_le_coe.2 hs.1,
      (WithTop.coe_lt_coe.2 hs.2).trans_le ((hq _).trans_le (min_le_left _ _))⟩
  exact (TauCeti.dist_lt_two_mul_of_mem_Ico_oscillationExitAfter (half_pos hε) (hmem hs)
    (hmem hr)).trans_eq (mul_div_cancel₀ ε two_ne_zero)

end Jumps

section Grid

variable {X E : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X] [CompactIccSpace X]
  [PseudoMetricSpace E] {f : X → E}

/-- For `ε > 0` and every bounded interval `[a, T]`, there is a finite set `P` of times such that a
càdlàg path varies by less than `ε` between any two times `x ≤ y` of `[a, T]` with no point of `P`
in `(x, y]`. The time set need not have a least element. -/
theorem exists_finset_forall_dist_lt (hf : IsCadlag f) {ε : ℝ} (hε : 0 < ε) (a T : X) :
    ∃ P : Finset X, ∀ x y, a ≤ x → x ≤ y → y ≤ T → (∀ p ∈ P, p ∉ Ioc x y) →
      dist (f x) (f y) < ε := by
  rcases le_or_gt a T with haT | haT
  swap
  · exact ⟨∅, fun x y hax hxy hyT _ ↦ absurd (hax.trans (hxy.trans hyT)) haT.not_ge⟩
  -- Apply the partition lemma to the restriction of the path to `[a, T]`, which is a compact order
  -- and therefore a complete one, with a least time.
  have : Nonempty (Icc a T) := ⟨⟨a, left_mem_Icc.2 haT⟩⟩
  let _ : CompleteLinearOrder (Icc a T) :=
    TauCeti.completeLinearOrderOfIsLUB _ fun _ ↦ TauCeti.exists_isLUB_of_compactSpace
  have hfI : IsCadlag (f ∘ ((↑) : Icc a T → X)) :=
    hf.comp_monotone (Subtype.val_monotone _) continuous_subtypeVal
  obtain ⟨v, p, hp0, hpT, -, hp⟩ := hfI.exists_partition_dist_lt hε ⊤
  refine ⟨Finset.univ.image fun i ↦ (p i : X), fun x y hax hxy hyT hP ↦ ?_⟩
  rcases hxy.eq_or_lt with rfl | hxy
  · simpa using hε
  let x' : Icc a T := ⟨x, hax, hxy.le.trans hyT⟩
  let y' : Icc a T := ⟨y, hax.trans hxy.le, hyT⟩
  have hxy' : x' < y' := hxy
  -- The cell `[p i, p (i + 1))` containing `x` also contains `y`.
  obtain ⟨i, hi, hx⟩ := Fin.exists_castSucc_le_and_lt_succ p (c := x') (hp0 ▸ bot_le)
    (hpT ▸ hxy'.trans_le le_top)
  have hy : y' < p i.succ := not_le.1 fun h ↦ hP (p i.succ) (by simp) ⟨hx, h⟩
  exact hp i x' ⟨hi, hx⟩ y' ⟨hi.trans hxy'.le, hy⟩

/-- For `ε > 0`, there is a finite grid `P` containing `a` and `t` such that, on every cell from a
point `s ∈ [a, t)` of `P` to its successor `s'` in `P`, a càdlàg path stays within `ε` of its value
at `s` on `[s, s')`, and its left values stay within `ε` of that value on `(s, s']`. -/
theorem exists_finset_forall_gridNext_dist_le (hf : IsCadlag f) {f' : X → E} {a t : X}
    (hf' : ∀ s ∈ Ioc a t, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset X, a ∈ P ∧ t ∈ P ∧ ∀ s ∈ P, s ∈ Ico a t →
      (∀ x ∈ Ico s (P.gridNext s), dist (f x) (f s) ≤ ε) ∧
      ∀ x ∈ Ioc s (P.gridNext s), dist (f' x) (f s) ≤ ε := by
  classical
  obtain ⟨P, hP⟩ := hf.exists_finset_forall_dist_lt hε a t
  refine ⟨insert a (insert t P), by simp, by simp, fun s _ hst ↦ ?_⟩
  set Q := insert a (insert t P) with hQ
  have ht : Q.gridNext s ≤ t := Finset.gridNext_le (by simp [hQ]) hst.2
  have hcell (x : X) (hx : x ∈ Ico s (Q.gridNext s)) : dist (f x) (f s) ≤ ε := by
    rw [dist_comm]
    refine (hP s x hst.1 hx.1 (hx.2.le.trans ht) fun q hq hqx ↦ ?_).le
    exact (hx.2.trans_le (Finset.gridNext_le (by simp [hQ, hq]) hqx.1)).not_ge hqx.2
  refine ⟨hcell, fun x hx ↦ ?_⟩
  exact Metric.isClosed_closedBall.mem_of_tendsto_coe_Iio_atTop hx.1
    (hf' x ⟨hst.1.trans_lt hx.1, hx.2.trans ht⟩) fun y hy ↦ hcell y ⟨hy.1, hy.2.trans_le hx.2⟩

end Grid

section EMetricJumps

variable {X E : Type*} [ConditionallyCompleteLinearOrderBot X] [TopologicalSpace X]
  [OrderTopology X] [PseudoEMetricSpace E] {f : X → E}

/-- **Billingsley's partition lemma, extended-distance form.** For `ε > 0` and every horizon `T`,
a càdlàg path admits a partition `⊥ = p 0 < p 1 < ⋯ < p v = T` such that on each half-open
interval `[p i, p (i + 1))` any two values of the path lie at extended distance less than `ε`. -/
theorem exists_partition_edist_lt (hf : IsCadlag f) {ε : ℝ≥0∞} (hε : 0 < ε) (T : X) :
    ∃ (v : ℕ) (p : Fin (v + 1) → X), p 0 = ⊥ ∧ p (Fin.last v) = T ∧ StrictMono p ∧
      ∀ i : Fin v, ∀ s ∈ Ico (p i.castSucc) (p i.succ), ∀ r ∈ Ico (p i.castSucc) (p i.succ),
        edist (f s) (f r) < ε := by
  obtain ⟨δ, -, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_min hε one_pos)
  have hδ1 := ENNReal.ofReal_le_one.1 (hδε.le.trans (min_le_right _ _))
  obtain ⟨v, p, hp0, hpT, hp, hosc⟩ :=
    letI := TauCeti.PseudoEMetricSpace.truncatedPseudoMetricSpace E
    hf.exists_partition_dist_lt (ENNReal.ofReal_pos.1 hδ) T
  exact ⟨v, p, hp0, hpT, hp, fun j s hs r hr ↦
    (TauCeti.PseudoEMetricSpace.edist_lt_ofReal_of_truncatedPseudoMetricSpace_dist_lt hδ1
      (hosc j s hs r hr)).trans_le (hδε.le.trans (min_le_left _ _))⟩

end EMetricJumps

section Jumps

variable {X E : Type*} [ConditionallyCompleteLinearOrderBot X] [TopologicalSpace X]
  [OrderTopology X] [PseudoMetricSpace E] {f : X → E}

/-- Before any horizon `T`, a càdlàg path has only finitely many jumps larger than `ε > 0`. -/
theorem finite_setOf_dist_leftLim_gt (hf : IsCadlag f) {ε : ℝ} (hε : 0 < ε) (T : X) :
    {t | t ≤ T ∧ ε < dist (f.leftLim t) (f t)}.Finite := by
  obtain ⟨N, hN⟩ := (hf.eventually_lt_oscillationExit (half_pos hε) T).exists_forall_of_atTop
  refine ((finite_Iio N).image fun n ↦ (TauCeti.oscillationExit f (ε / 2) n).untopA).subset ?_
  rintro t ⟨htT, ht⟩
  obtain ⟨n, hn⟩ := hf.exists_oscillationExit_eq_of_two_mul_le_dist_leftLim (t := t)
    (half_pos hε) (by linarith)
  refine ⟨n, mem_Iio.2 (not_le.1 fun hNn ↦ ?_), by
    simp only [hn, WithTop.untopA, WithTop.untopD_coe]⟩
  have hTt := hN n hNn
  rw [hn, WithTop.coe_lt_coe] at hTt
  exact not_le.2 hTt htT

/-- Before any horizon `T`, the jumps of a càdlàg path are bounded. -/
theorem exists_forall_dist_leftLim_le (hf : IsCadlag f) (T : X) :
    ∃ C, ∀ t ≤ T, dist (f.leftLim t) (f t) ≤ C := by
  obtain ⟨C, hC⟩ := Set.Finite.bddAbove_image_of_setOf_gt (p := (· ≤ T))
    (f := fun t ↦ dist (f.leftLim t) (f t)) (hf.finite_setOf_dist_leftLim_gt one_pos T)
  exact ⟨C, fun t ht ↦ hC ⟨t, ht, rfl⟩⟩

/-- A càdlàg path with a limit at infinity has only finitely many jumps of size at least
`ε > 0`. -/
theorem finite_setOf_dist_leftLim_ge (hf : IsCadlag f) {l : E} (hl : Tendsto f atTop (𝓝 l))
    {ε : ℝ} (hε : 0 < ε) : {t | ε ≤ dist (f.leftLim t) (f t)}.Finite := by
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hl (ε / 3) (by positivity)
  refine (hf.finite_setOf_dist_leftLim_gt (ε := ε / 2) (by positivity) T).subset fun t ht ↦ ?_
  have hjump : ε ≤ dist (f.leftLim t) (f t) := ht
  refine ⟨le_of_not_gt fun hTt ↦ ?_, by linarith⟩
  -- Without times just before `t`, the left limit is the value itself, so there is no jump.
  rcases (𝓝[<] t).eq_or_neBot with hbot | _
  · rw [leftLim_eq_of_eq_bot f hbot, dist_self] at hjump
    linarith
  have hleft : dist (f.leftLim t) l ≤ ε / 3 :=
    le_of_tendsto ((hf.tendsto_nhdsLT_leftLim t).dist tendsto_const_nhds)
      (eventually_of_mem (Ioo_mem_nhdsLT hTt) fun s hs ↦ (hT s hs.1.le).le)
  have hright := hT t hTt.le
  have := dist_triangle_right (f.leftLim t) (f t) l
  linarith

/-- A càdlàg path has at most countably many jump times. -/
theorem countable_setOf_dist_leftLim_pos (hf : IsCadlag f) :
    {t | 0 < dist (f.leftLim t) (f t)}.Countable := by
  refine (countable_iUnion fun k : ℕ ↦ countable_range fun n ↦
    (TauCeti.oscillationExit f (1 / ((k : ℝ) + 1)) n).untopA).mono
      fun t (ht : 0 < dist (f.leftLim t) (f t)) ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos ht)
  obtain ⟨n, hn⟩ := hf.exists_oscillationExit_eq_of_two_mul_le_dist_leftLim (t := t)
    (ε := 1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat (by linarith)
  exact mem_iUnion.2 ⟨k, n, by simp only [hn, WithTop.untopA, WithTop.untopD_coe]⟩

end Jumps

section EMetricFinite

variable {X E : Type*} [ConditionallyCompleteLinearOrderBot X] [TopologicalSpace X]
  [OrderTopology X] [PseudoEMetricSpace E] {f : X → E}

/-- Before any horizon `T`, a càdlàg path has only finitely many jumps larger than `ε > 0`, in
extended distance. -/
theorem finite_setOf_edist_leftLim_gt (hf : IsCadlag f) {ε : ℝ≥0∞} (hε : 0 < ε) (T : X) :
    {t | t ≤ T ∧ ε < edist (f.leftLim t) (f t)}.Finite := by
  obtain ⟨δ, -, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_min hε one_pos)
  have hδ0 := ENNReal.ofReal_pos.1 hδ
  have hδ1 := ENNReal.ofReal_le_one.1 (hδε.le.trans (min_le_right _ _))
  let := TauCeti.PseudoEMetricSpace.truncatedPseudoMetricSpace E
  refine (hf.finite_setOf_dist_leftLim_gt (half_pos hδ0) T).subset fun t ht ↦ ⟨ht.1, ?_⟩
  by_contra! hle
  have hlt := TauCeti.PseudoEMetricSpace.edist_lt_ofReal_of_truncatedPseudoMetricSpace_dist_lt hδ1
    (hle.trans_lt (half_lt_self hδ0))
  exact ht.2.not_gt (hlt.trans_le (hδε.le.trans (min_le_left _ _)))

end EMetricFinite

section JumpSupport

variable {X E F : Type*} [ConditionallyCompleteLinearOrderBot X] [TopologicalSpace X]
  [OrderTopology X] [SeminormedAddCommGroup E] [Zero F] {x : X → E}

/-- Let `g` vanish on the open ball of radius `ε > 0`. On a window `(a, b]`, only finitely many
jumps of a càdlàg path lie outside that ball, so `g` vanishes on the jumps at all but finitely many
times: the sum `∑ᶠ s ∈ Ioc a b, g (x s - leftLim x s)` over the jumps is a finite sum. -/
theorem finite_Ioc_inter_support_jump (hx : IsCadlag x) {g : E → F} {ε : ℝ} (hε : 0 < ε)
    (hg0 : ∀ y, ‖y‖ < ε → g y = 0) (a b : X) :
    (Ioc a b ∩ support fun s ↦ g (x s - leftLim x s)).Finite := by
  refine (hx.finite_setOf_dist_leftLim_gt (half_pos hε) b).subset fun s ⟨hs, hgs⟩ ↦ ⟨hs.2, ?_⟩
  rw [dist_eq_norm']
  exact (half_lt_self hε).trans_le (not_lt.1 fun hlt ↦ hgs (hg0 _ hlt))

end JumpSupport

section FiniteExceptions

variable {X E : Type*} [ConditionallyCompleteLinearOrder X] [TopologicalSpace X]
  [OrderTopology X] [PseudoMetricSpace E] {f f' : X → E} {a b : X}

/-- Let `f' s` be the left value of a càdlàg path `f` at each time `s` of `(a, b]`, that is its
value at the predecessor of `s` if there is one and its left limit otherwise. For `ε > 0`, outside a
finite set of times of `(a, b]` the jumps `dist (f' s) (f s)` are less than `ε`, and so are the
increments of `f` over all `(x, y]` in `(a, b]` which contain none of these times. -/
theorem exists_finset_dist_lt (hf : IsCadlag f)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (Ioc a b), (∀ s ∉ F, dist (f' s) (f s) < ε) ∧
      ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ s ∈ F, (s : X) ∉ Ioc x y) → dist (f x) (f y) < ε := by
  obtain ⟨J, hJ⟩ := hf.exists_finset_forall_dist_lt (half_pos hε) a b
  refine ⟨J.subtype (· ∈ Ioc a b), fun s hs ↦ ?_, fun x y hax hxy hyb hF ↦ ?_⟩
  · have : Nonempty (Iio (s : X)) := ⟨⟨a, s.property.1⟩⟩
    refine (le_of_tendsto ((hf' s s.property).dist tendsto_const_nhds) ?_).trans_lt
      (half_lt_self hε)
    have hev : ∀ᶠ x : Iio (s : X) in atTop, ∀ p ∈ J, p ∉ Ioc (x : X) s := by
      refine (Finset.eventually_all J).2 fun p hp ↦ ?_
      obtain hps | rfl | hps := lt_trichotomy p s
      · filter_upwards [eventually_ge_atTop (⟨p, hps⟩ : Iio (s : X))] with x hx hpx
        exact hpx.1.not_ge hx
      · exact absurd (Finset.mem_subtype.2 hp) hs
      · exact Eventually.of_forall fun x hpx ↦ hpx.2.not_gt hps
    filter_upwards [hev, eventually_ge_atTop (⟨a, s.property.1⟩ : Iio (s : X))] with x hx hax
    exact (hJ x s hax (le_of_lt x.property) s.property.2 hx).le
  · refine (hJ x y hax hxy hyb fun s hs hsxy ↦ ?_).trans (half_lt_self hε)
    exact hF ⟨s, hax.trans_lt hsxy.1, hsxy.2.trans hyb⟩ (Finset.mem_subtype.2 hs) hsxy

/-- Before any horizon `T`, a càdlàg path has only finitely many jumps larger than `ε > 0`, the jump
at `t` being measured from the left value `f' t`, the limit of the path along the times strictly
before `t`. Unlike `IsCadlag.finite_setOf_dist_leftLim_gt`, this version counts the jumps from the
predecessor of `t` when there is one. The left values are only constrained on `(⊥, T]`. -/
theorem finite_setOf_dist_gt_of_tendsto_coe_Iio {X E : Type*}
    [ConditionallyCompleteLinearOrderBot X] [TopologicalSpace X] [OrderTopology X]
    [PseudoMetricSpace E] {f f' : X → E} (hf : IsCadlag f) {T : X}
    (hf' : ∀ t ∈ Ioc ⊥ T, Tendsto (fun s : Iio t ↦ f s) atTop (𝓝 (f' t))) {ε : ℝ} (hε : 0 < ε) :
    ({t | ε < dist (f' t) (f t)} ∩ Iic T).Finite := by
  obtain ⟨F, hF, -⟩ := hf.exists_finset_dist_lt hf' hε
  refine ((F.finite_toSet.image Subtype.val).insert ⊥).subset fun t ⟨ht, htT⟩ ↦ ?_
  refine (eq_or_ne t ⊥).imp_right fun ht₀ ↦ ⟨⟨t, bot_lt_iff_ne_bot.2 ht₀, htT⟩, ?_, rfl⟩
  by_contra h
  exact (hF _ h).not_gt ht

end FiniteExceptions

section JumpLimit

variable {X E F : Type*} [ConditionallyCompleteLinearOrderBot X] [TopologicalSpace X]
  [OrderTopology X] [SeminormedAddCommGroup E] [AddCommMonoid F] [TopologicalSpace F]
  [ContinuousAdd F] [T2Space F] {x : X → E}

/-- Sums over the jumps of a càdlàg path in a window pass to the pointwise limit of functions
which vanish on a common ball around `0`: they are sums over the same finite set of jumps. -/
theorem tendsto_finsum_mem_jump (hx : IsCadlag x) {ι : Type*} {l : Filter ι} {G : ι → E → F}
    {g : E → F} {ε : ℝ} (hε : 0 < ε) (hG0 : ∀ i y, ‖y‖ < ε → G i y = 0)
    (hlim : ∀ y, Tendsto (G · y) l (𝓝 (g y))) (a b : X) :
    Tendsto (fun i ↦ ∑ᶠ s ∈ Ioc a b, G i (x s - leftLim x s)) l
      (𝓝 (∑ᶠ s ∈ Ioc a b, g (x s - leftLim x s))) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hg0 (y : E) (hy : ‖y‖ < ε) : g y = 0 :=
    tendsto_nhds_unique (hlim y) (tendsto_const_nhds.congr fun i ↦ (hG0 i y hy).symm)
  -- Only the finitely many jumps larger than `ε / 2` contribute.
  have hfin := (hx.finite_setOf_dist_leftLim_gt (half_pos hε) b).inter_of_left (Ioi a)
  have hsum (f : E → F) (hf : ∀ y, ‖y‖ < ε → f y = 0) :
      ∑ᶠ s ∈ Ioc a b, f (x s - leftLim x s) = ∑ s ∈ hfin.toFinset, f (x s - leftLim x s) := by
    refine finsum_mem_eq_sum_of_subset _ (fun s hs ↦ hfin.mem_toFinset.2 ⟨⟨hs.1.2, ?_⟩, hs.1.1⟩)
      fun s hs ↦ ?_
    · rw [dist_eq_norm']
      exact (half_lt_self hε).trans_le (not_lt.1 fun h ↦ hs.2 (hf _ h))
    · have h := hfin.mem_toFinset.1 hs
      exact ⟨h.2, h.1.1⟩
  simp only [hsum _ (hG0 _), hsum g hg0]
  exact tendsto_finsetSum _ fun s _ ↦ hlim _

end JumpLimit

section Oscillation

variable {X E : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
  [PseudoEMetricSpace E] {f : X → E}

/-- **Local oscillation of a càdlàg function.** If the jump of `f` at `x` is less than `c`, then any
two values of `f` at times close enough to `x` lie at distance less than `c`. -/
theorem eventually_edist_lt (hf : IsCadlag f) {x : X} {c : ℝ≥0∞}
    (hc : edist (f.leftLim x) (f x) < c) :
    ∀ᶠ p in 𝓝 (x, x), edist (f p.1) (f p.2) < c := by
  have hc0 : 0 < c := pos_of_gt hc
  have hl : Tendsto f (𝓝[<] x) (𝓝 (f.leftLim x)) := hf.tendsto_nhdsLT_leftLim x
  have hr : Tendsto f (𝓝[≥] x) (𝓝 (f x)) :=
    continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous x)
  have key {F G : Filter X} {a b : E} (hF : Tendsto f F (𝓝 a)) (hG : Tendsto f G (𝓝 b))
      (hab : edist a b < c) : ∀ᶠ p in F ×ˢ G, edist (f p.1) (f p.2) < c :=
    ((hF.comp tendsto_fst).edist (hG.comp tendsto_snd)).eventually_lt_const hab
  simp only [nhds_prod_eq, ← nhdsLT_sup_nhdsGE, sup_prod, prod_sup, eventually_sup]
  exact ⟨⟨key hl hl (by simpa), key hr hl (by rwa [edist_comm])⟩, key hl hr hc,
    key hr hr (by simpa)⟩

end Oscillation

section Increments

variable {X E : Type*} [LinearOrder X] [PseudoMetricSpace X] [OrderTopology X]

/-- Let `(u, v]` be a cell with endpoints near a time `p`. If the cell contains `p`, then `x u` is
close to the left limit of the càdlàg path `x` at `p` and `x v` is close to `x p`; otherwise `x u`
and `x v` are close to each other. -/
theorem exists_pos_dist_lt [PseudoMetricSpace E] {x : X → E} (hx : IsCadlag x) (p : X) {η : ℝ}
    (hη : 0 < η) :
    ∃ r > 0, ∀ u v, u ≤ v → dist u p < r → dist v p < r →
      (p ∈ Ioc u v → dist (x u) (leftLim x p) < η ∧ dist (x v) (x p) < η) ∧
      (p ∉ Ioc u v → dist (x u) (x v) < η) := by
  have hl := Metric.tendsto_nhds.1 (hx.tendsto_nhdsLT_leftLim p) _ (half_pos hη)
  have hr := Metric.tendsto_nhds.1 (continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous p)) _
    (half_pos hη)
  rw [eventually_nhdsWithin_iff] at hl hr
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.1 (hl.and hr)
  refine ⟨r, hr0, fun u v huv hu hv ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩⟩
  · -- The cell straddles `p`: compare `x u` with the left limit and `x v` with `x p`.
    exact ⟨((hball hu).1 hp.1).trans (half_lt_self hη), ((hball hv).2 hp.2).trans (half_lt_self hη)⟩
  · rcases lt_or_ge v p with hvp | hpv
    · -- Both times lie before `p`: compare with the left limit.
      linarith [dist_triangle_right (x u) (x v) (leftLim x p),
        (hball hu).1 (huv.trans_lt hvp), (hball hv).1 hvp]
    · -- Both times lie at or after `p`: compare with `x p`.
      have hpu : p ≤ u := not_lt.1 fun hup ↦ hp ⟨hup, hpv⟩
      linarith [dist_triangle_right (x u) (x v) (x p), (hball hu).2 hpu, (hball hv).2 hpv]

/-- **Uniform oscillation estimates on a compact interval.** If closed intervals of the time domain
are compact, then for a càdlàg path `x` and `η > 0`, there is `δ > 0` such that on `[S, T]` every
cell `(u, v]` of length less than `δ` either contains a time `p` at which the endpoint values are
within `η` of `leftLim x p` and `x p`, or has endpoint values within `η` of each other. -/
theorem exists_pos_forall_exists_dist_lt_or_dist_lt [CompactIccSpace X] [PseudoMetricSpace E]
    {x : X → E} (hx : IsCadlag x) (S T : X) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ u v, S ≤ u → u ≤ v → v ≤ T → dist v u < δ →
      (∃ p ∈ Ioc u v, dist (x u) (leftLim x p) < η ∧ dist (x v) (x p) < η) ∨
        dist (x u) (x v) < η := by
  choose r hr0 hr using fun p ↦ hx.exists_pos_dist_lt p hη
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := S) (b := T))
    (fun p ↦ Metric.isOpen_ball (x := p) (ε := r p))
    (fun p _ ↦ mem_iUnion.2 ⟨p, Metric.mem_ball_self (hr0 p)⟩)
  refine ⟨δ, hδ, fun u v hSu huv hvT hδuv ↦ ?_⟩
  obtain ⟨p, hp⟩ := hcover u ⟨hSu, huv.trans hvT⟩
  have hu : dist u p < r p := hp (Metric.mem_ball_self hδ)
  have hv : dist v p < r p := hp hδuv
  exact if hpc : p ∈ Ioc u v then Or.inl ⟨p, hpc, (hr p u v huv hu hv).1 hpc⟩
    else Or.inr ((hr p u v huv hu hv).2 hpc)

/-- Suppose that closed intervals of the time domain are compact. On `[S, T]`, the distance between
the values of a càdlàg path at the endpoints of a short enough cell exceeds the largest jump in the
cell by less than `η`. -/
theorem exists_pos_dist_lt_add [CompactIccSpace X] [PseudoMetricSpace E] {x : X → E}
    (hx : IsCadlag x) (S T : X) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ u v, S ≤ u → u ≤ v → v ≤ T → dist v u < δ → ∀ κ, 0 ≤ κ →
      (∀ p ∈ Ioc u v, dist (leftLim x p) (x p) ≤ κ) → dist (x u) (x v) < κ + η := by
  obtain ⟨δ, hδ, h⟩ := hx.exists_pos_forall_exists_dist_lt_or_dist_lt S T (half_pos hη)
  refine ⟨δ, hδ, fun u v hSu huv hvT hδuv κ hκ hjump ↦ ?_⟩
  rcases h u v hSu huv hvT hδuv with ⟨p, hpc, h₁, h₂⟩ | h
  · rw [dist_comm] at h₂
    linarith [dist_triangle4 (x u) (leftLim x p) (x p) (x v), hjump p hpc]
  · linarith

/-- Near a time `p`, the increment `x v - x u` of a càdlàg path over a cell `(u, v]` containing `p`
is close to the jump of `x` at `p`, and the increment over every other cell is close to `0`. -/
theorem exists_pos_norm_sub_lt [SeminormedAddCommGroup E] {x : X → E} (hx : IsCadlag x) (p : X)
    {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ u v, u ≤ v → dist u p < r → dist v p < r →
      (p ∈ Ioc u v → ‖x v - x u - (x p - leftLim x p)‖ < η) ∧
      (p ∉ Ioc u v → ‖x v - x u‖ < η) := by
  obtain ⟨r, hr0, hr⟩ := hx.exists_pos_dist_lt p (half_pos hη)
  refine ⟨r, hr0, fun u v huv hu hv ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := (hr u v huv hu hv).1 hp
    rw [dist_eq_norm] at h₁ h₂
    rw [sub_sub_sub_comm]
    linarith [norm_sub_le (x v - x p) (x u - leftLim x p)]
  · rw [← dist_eq_norm']
    exact ((hr u v huv hu hv).2 hp).trans (half_lt_self hη)

/-- If a càdlàg real path has no negative jump in `(S, T]`, then on `[S, T]` the increment over
every short enough cell is larger than `-η`. -/
theorem exists_pos_forall_neg_lt_sub [CompactIccSpace X] {x : X → ℝ} (hx : IsCadlag x)
    {S T : X} (hj : ∀ p ∈ Ioc S T, leftLim x p ≤ x p) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ u v, S ≤ u → u ≤ v → v ≤ T → dist v u < δ → -η < x v - x u := by
  obtain ⟨δ, hδ, h⟩ := hx.exists_pos_forall_exists_dist_lt_or_dist_lt S T (half_pos hη)
  refine ⟨δ, hδ, fun u v hSu huv hvT hδuv ↦ ?_⟩
  rcases h u v hSu huv hvT hδuv with ⟨p, hpc, h₁, h₂⟩ | h
  · rw [Real.dist_eq, abs_lt] at h₁ h₂
    have hpST : p ∈ Ioc S T := ⟨hSu.trans_lt hpc.1, hpc.2.trans hvT⟩
    linarith [h₁.2, h₂.1, hj p hpST, hη]
  · rw [Real.dist_eq, abs_lt] at h
    linarith [h.2, hη]

end Increments

section Compact

variable {X E : Type*} [ConditionallyCompleteLinearOrder X] [TopologicalSpace X]
  [OrderTopology X] {f : X → E} {s : Set X}

/-- **Bolzano–Weierstrass for càdlàg functions.** Along any sequence of times in a compact set
`s`, the values of a càdlàg function have a subsequence converging either to the left limit
`f.leftLim σ` or to the value `f σ` at some time `σ ∈ s`. -/
theorem tendsto_subseq [TopologicalSpace E] (hf : IsCadlag f) (hs : IsCompact s) {t : ℕ → X}
    (ht : ∀ n, t n ∈ s) :
    ∃ σ ∈ s, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (f ∘ t ∘ φ) atTop (𝓝 (f.leftLim σ)) ∨ Tendsto (f ∘ t ∘ φ) atTop (𝓝 (f σ))) := by
  have hrange (g : ℕ → ℕ) : range (t ∘ g) ⊆ s := range_subset_iff.2 fun n ↦ ht (g n)
  have hmem (g : ℕ → ℕ) {σ : X} (h : Tendsto (t ∘ g) atTop (𝓝 σ)) : σ ∈ s :=
    hs.isClosed.mem_of_tendsto h (Eventually.of_forall fun n ↦ ht (g n))
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) t
  · -- A strictly increasing subsequence approaches its supremum from the left.
    have hmono : StrictMono (t ∘ g) := strictMono_nat_of_lt_succ fun n ↦ hg _ _ n.lt_succ_self
    have hbdd : BddAbove (range (t ∘ g)) := hs.bddAbove.mono (hrange g)
    have hlim := tendsto_atTop_ciSup hmono.monotone hbdd
    have hlt (n : ℕ) : (t ∘ g) n < ⨆ k, (t ∘ g) k :=
      (hmono n.lt_succ_self).trans_le (le_ciSup hbdd _)
    exact ⟨_, hmem g hlim, g, g.strictMono, Or.inl <| (hf.tendsto_nhdsLT_leftLim _).comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hlt)⟩
  · -- A nonincreasing subsequence approaches its infimum from the right.
    have hanti : Antitone (t ∘ g) :=
      antitone_nat_of_succ_le fun n ↦ not_lt.1 (hg _ _ n.lt_succ_self)
    have hbdd : BddBelow (range (t ∘ g)) := hs.bddBelow.mono (hrange g)
    have hlim := tendsto_atTop_ciInf hanti hbdd
    have hright := isRightContinuous_iff_continuousWithinAt_Ici.1 hf.isRightContinuous
    exact ⟨_, hmem g hlim, g, g.strictMono, Or.inr <| (hright _).tendsto.comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall fun n ↦ mem_Ici.2 (ciInf_le hbdd n))⟩

/-- Every point in the closure of the image of a compact set `s` under a càdlàg function is a
value `f σ` or a left limit `f.leftLim σ` at some time `σ ∈ s`. -/
theorem closure_image_subset [TopologicalSpace E] [T2Space E] [FrechetUrysohnSpace E]
    (hf : IsCadlag f) (hs : IsCompact s) : closure (f '' s) ⊆ f '' s ∪ f.leftLim '' s := by
  intro a ha
  obtain ⟨y, hy, hya⟩ := mem_closure_iff_seq_limit.1 ha
  choose t ht hty using hy
  obtain ⟨σ, hσ, φ, hφ, hlim⟩ := hf.tendsto_subseq hs ht
  have hya' : Tendsto (f ∘ t ∘ φ) atTop (𝓝 a) := by
    have hft : f ∘ t = y := funext hty
    rw [← comp_assoc, hft]
    exact hya.comp hφ.tendsto_atTop
  rcases hlim with hlim | hlim
  · exact Or.inr ⟨σ, hσ, tendsto_nhds_unique hlim hya'⟩
  · exact Or.inl ⟨σ, hσ, tendsto_nhds_unique hlim hya'⟩

/-- The image of a compact set under a càdlàg function into a pseudometrizable space has compact
closure. -/
theorem isCompact_closure_image [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    (hf : IsCadlag f) (hs : IsCompact s) : IsCompact (closure (f '' s)) := by
  refine TauCeti.isCompact_closure_of_forall_exists_tendsto_subseq fun u hu ↦ ?_
  choose t ht htu using hu
  obtain rfl : f ∘ t = u := funext htu
  obtain ⟨σ, -, φ, hφ, hlim⟩ := hf.tendsto_subseq hs ht
  exact hlim.elim (⟨_, φ, hφ, ·⟩) (⟨_, φ, hφ, ·⟩)

end Compact

end IsCadlag
