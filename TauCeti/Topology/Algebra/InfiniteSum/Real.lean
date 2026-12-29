/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Real summability, finite repetitions, unbounded weights, and tails of nonnegative series

A summable real sequence `a` remains summable after multiplication by suitable weights
`c n ≥ 1` tending to infinity: no summable sequence decays at a slowest possible rate. This is
the standard device for rescaling an absolutely convergent series of products `x n * y n` so that
one factor tends to zero while the other stays absolutely summable.

The weights count the blocks into which the tails of `|a|` are cut: `c n` is one more than the
number of indices `k` with `N k ≤ n`, where the tail of `|a|` beyond `N k` is at most `2⁻ᵏ`.

Natural multiplicities can also be expressed by repeating each nonnegative real term
through a finite fiber. Summability of the repeated family is equivalent to summability of
the original family weighted by those multiplicities.

A sum of two nonnegative real families is summable exactly when both are, so for nonnegative
`μ` and `ν` the weights `μᵢ + νⱼ + 1` are square summable against a family exactly when `μᵢ + 1`
and `νⱼ + 1` both are. If `x n + ∑_{i<n} z i` converges for nonnegative sequences `x` and `z`,
then so do `x` and `∑ z`. If a sequence `e` bounded below by `m` drops by at least `a n ≥ 0`
at each step, then `a` is summable with `∑ a ≤ e 0 - m`. If `∑ a` diverges and `∑ a i * b i`
converges, then `|b i| < ε` for infinitely many `i`, for every `ε > 0`. A summable real family
times a bounded one is summable, so a summable real family is square summable. Mixing families
`ν i`, each nonnegative and summing to one, with nonnegative weights `a i` summing to `A` gives a
family summing to `A`. For nonnegative `a i` and any fixed `b > 0`, the terms
`a i / (a i + b) ^ 2` and `a i / (a i ^ 2 + 1)` are summable together.

Capping a summable real family by eventually nonnegative values keeps it summable, and the
positive parts of the differences sum to the uncapped sum minus the sum of the minima.

A square-summable real family is eventually small: `b i * C ≤ 1` for all but finitely many
`i`, for any fixed real `C`.

A nonnegative sequence obeying the renewal inequality `vₙ ≤ uₙ + ∑_{i + j = n} vᵢ wⱼ`, driven by a
summable `u` and a nonnegative summable `w` with `∑ w < 1`, is summable with
`∑ v ≤ ∑ u / (1 - ∑ w)`; the proof bounds partial sums, so no termwise estimate is needed. In
particular a nonnegative sequence with `v (n + 1) ≤ c v n + uₙ`, `c < 1` and `u` summable, is
summable.

Countably many continuous real functions on a `σ`-compact space admit positive weights making
their weighted series summable at every point.

A series of real functions monotone on `[a, b]` that converges at `a` and at `b` converges at
every point of `[a, b]`, and its remainders `∑' i, f i x - ∑ i ∈ s, f i x` are monotone on
`[a, b]`.

The tails `∑_{m > n} a m` of a nonnegative summable sequence decrease, and satisfy a discrete
analogue of the power-rule integral identity for tails.

The finite binomial expansion is also expressed as an infinite sum over the natural numbers
(`TauCeti.hasSum_choose_mul_pow_mul_pow`). For `x, s ≥ 0`, it equates the summability of the
double series `∑ (n choose k) aₙ x^(n-k) sᵏ` with that of `∑ aₙ (x + s)ⁿ`.

## Main results

* `Summable.exists_tendsto_atTop_summable_mul`: weights `c n ≥ 1` with `c n → ∞` and
  `∑ n, c n * a n` summable.
* `Summable.mul_of_abs_le`: a summable family times a bounded family is summable.
* `Summable.sq`: a summable family is square summable.
* `Summable.min_of_eventually_nonneg`, `Summable.tsum_max_sub_zero_eq`: capping a summable
  family by eventually nonnegative values keeps it summable, and the positive parts of
  `f i - c i` sum to `∑' i, f i - ∑' i, min (f i) (c i)`.
* `Antitone.tendsto_zero_of_summable_mul`: an antitone sequence `b` with `∑ a n * b n`
  convergent and `∑ a n` divergent tends to zero.
* `Antitone.tendsto_zero_of_add_mul_le`: for nonnegative `a`, an antitone nonnegative sequence
  `b` tends to zero when some nonnegative `d` satisfies `d (n + 1) + a n * b n ≤ d n` and `∑ a n`
  diverges.
* `Summable.prod_mul_of_hasSum_one`, `HasSum.tsum_mul_of_hasSum_one`: mixing nonnegative
  families `ν i` summing to one with summable weights `a i` gives a summable family
  on the product, and the mixture `∑' i, a i * ν i m` sums to `∑' i, a i`.
* `TauCeti.exists_pos_forall_summable_mul`: positive weights `c i` making `∑' i, c i * F i x`
  summable everywhere, for countably many continuous real functions `F i` on a `σ`-compact space.
* `TauCeti.summable_of_monotoneOn_Icc`: a series of functions monotone on `[a, b]` that
  converges at `a` and at `b` converges on `[a, b]`.
* `TauCeti.monotoneOn_tsum_sub_sum`: the remainders of such a series are monotone on `[a, b]`.
* `Summable.antitone_tsum_Ioi`: the tails `∑_{m > n} a m` of a nonnegative summable sequence
  decrease with `n`.
* `Summable.mul_pow_tsum_Ioi`: the sequence `a m * (∑_{j > m} a j) ^ k` is summable for a
  nonnegative summable sequence `a`.
* `Summable.tsum_Ioi_mul_pow_tsum_Ioi_le`: the estimate
  `∑_{m > n} a m * (∑_{j > m} a j) ^ k ≤ (∑_{m > n} a m) ^ (k + 1) / (k + 1)` for a nonnegative
  summable sequence `a`, the discrete counterpart of `∫_x^∞ a Ψ ^ k = Ψ x ^ (k + 1) / (k + 1)` for
  `Ψ x = ∫_x^∞ a`.
* `TauCeti.summable_add_iff_of_nonneg`: a sum of two nonnegative families is summable exactly
  when both are.
* `TauCeti.summable_and_tendsto_of_tendsto_add_sum`: if `x n, z i ≥ 0` and
  `x n + ∑_{i<n} z i` converges, then `z` is summable and `x` converges.
* `TauCeti.summable_div_add_sq_iff`: for `a i ≥ 0` and `b > 0`, the families
  `a i / (a i + b) ^ 2` and `a i / (a i ^ 2 + 1)` are summable together.
* `TauCeti.summable_mul_pow_of_le`: weighted powers with real weights stay summable
  when the nonnegative radius decreases.
* `TauCeti.summable_sigma_fin_iff`: repeating each term `m i` times is summable
  exactly when `∑ i, m i * a i` is.
* `TauCeti.eventually_mul_le_one_of_summable_sq`: a square-summable family eventually satisfies
  `b i * C ≤ 1`.
* `Filter.Tendsto.exists_summable_mul_div_pow`: if `r : ι → ℝ` tends to infinity along
  `Filter.cofinite`, then for any natural multiplicities `m : ι → ℕ` there exist exponents
  `p : ι → ℕ` such that `∑' i, m i * (R / r i) ^ (p i + 1) < ∞` for every `R > 0`.
* `Filter.Tendsto.summable_div_pow_succ`: for a sequence `r : ℕ → ℝ` tending to infinity, the
  exponents `p n = n` work without multiplicities: `∑' n, (R / r n) ^ (n + 1) < ∞` for every
  real `R`.
* `TauCeti.summable_pow_natAbs`, `TauCeti.tsum_pow_natAbs`,
  `TauCeti.tsum_ite_eq_zero_pow_natAbs`, `TauCeti.tendsto_tsum_ite_eq_zero_pow_natAbs`: summability,
  sum `(1 + r) * (1 - r)⁻¹`, nonzero-mode sum `2 * (r * (1 - r)⁻¹)`, and limit along `𝓝[≥] 0` of
  the bilateral geometric series `r ^ k.natAbs` on `ℤ` for `0 ≤ r < 1`.
* `TauCeti.tsum_neg_one_pow_div_factorial_mul_descFactorial`: the alternating series of the
  falling factorials of `a`, `∑ₖ (-1)ᵏ a (a - 1) ⋯ (a - k + 1) / k!`, is `1` if `a = 0` and `0`
  otherwise.
* `TauCeti.cauchySeq_of_eventually_dist_le_of_summable`: a sequence whose steps are eventually
  bounded by a summable sequence is Cauchy.
* `TauCeti.summable_and_tsum_le_of_shell_bounds`: a nonnegative family whose shells have partial
  sums bounded by a summable sequence is summable, with total at most the sum of the bounds.
* `TauCeti.summable_and_tsum_le_of_le_mul`: if `0 ≤ f ≤ M g` with `M ≥ 0`, `g` summable and
  `∑ g ≤ b`, then `f` is summable and `∑ f ≤ M b`.
* `TauCeti.summable_of_le_add_sum_antidiagonal`, `TauCeti.tsum_le_div_of_le_add_sum_antidiagonal`:
  the renewal inequality. A nonnegative sequence `v` with `vₙ ≤ uₙ + ∑_{i + j = n} vᵢ wⱼ` for
  summable `u` and nonnegative summable `w` with `∑ w < 1` is summable, with
  `∑ v ≤ ∑ u / (1 - ∑ w)`.
* `TauCeti.summable_of_le_mul_add`: a nonnegative sequence with `v (n + 1) ≤ c v n + uₙ` for
  `c < 1` and summable `u` is summable.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Theorem 15.9 (indexed
  geometric-tail exponent selection for Weierstrass canonical products).
-/

public section

open Filter Finset
open scoped Topology NNReal

/-- The weights `1 + #{k ≤ n | N k ≤ n}` tend to infinity along a strictly increasing sequence
of cut points `N`. -/
private lemma tendsto_one_add_sum_ite {N : ℕ → ℕ} (hN : StrictMono N) :
    Tendsto (fun n ↦ 1 + ∑ k ∈ range (n + 1), if N k ≤ n then (1 : ℝ) else 0) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun r ↦ ⟨N ⌈r⌉₊, fun n hn ↦ ?_⟩
  have hsub : range (⌈r⌉₊ + 1) ⊆ range (n + 1) :=
    Finset.range_subset_range.2 (Nat.succ_le_succ ((hN.id_le _).trans hn))
  have hones : ∑ k ∈ range (⌈r⌉₊ + 1), (if N k ≤ n then (1 : ℝ) else 0) = ⌈r⌉₊ + 1 := by
    rw [Finset.sum_ite_of_true fun k hk ↦
      (hN.monotone (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans hn]
    simp
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k ↦ if N k ≤ n then (1 : ℝ) else 0) fun k _ _ ↦ by split_ifs <;> norm_num
  rw [hones] at hle
  linarith [Nat.le_ceil r]

/-- Cutting a nonnegative summable sequence `b` off below the points `N k`, whose tails are at most
`2⁻ᵏ`, gives column sums `∑' k, (if N k ≤ n then b n else 0)` that are summable in `n`. -/
private lemma summable_tsum_ite_le {b : ℕ → ℝ} (hb : Summable b) (hb0 : ∀ n, 0 ≤ b n)
    {N : ℕ → ℕ} (hNtail : ∀ k, ∑' m, b (m + N k) ≤ (1 / 2 : ℝ) ^ k) :
    Summable fun n ↦ ∑' k, if N k ≤ n then b n else 0 := by
  have hd0 (k n : ℕ) : 0 ≤ (if N k ≤ n then b n else 0) := by
    split_ifs <;> simp [hb0]
  have hdk (k : ℕ) : Summable fun n ↦ if N k ≤ n then b n else 0 :=
    hb.of_nonneg_of_le (hd0 k) fun n ↦ by split_ifs <;> simp [hb0]
  have htsum_d (k : ℕ) : ∑' n, (if N k ≤ n then b n else 0) ≤ (1 / 2 : ℝ) ^ k := by
    rw [← (hdk k).sum_add_tsum_nat_add (N k), Finset.sum_eq_zero fun i hi ↦ by
      simp [not_le.2 (Finset.mem_range.1 hi)]]
    simpa using hNtail k
  -- Summing over `k` first, then over `n`, is possible.
  have hprod : Summable fun p : ℕ × ℕ ↦ if N p.1 ≤ p.2 then b p.2 else 0 :=
    (summable_prod_of_nonneg fun p ↦ hd0 p.1 p.2).2 ⟨hdk, (summable_geometric_two).of_nonneg_of_le
      (fun k ↦ tsum_nonneg (hd0 k)) htsum_d⟩
  exact ((summable_prod_of_nonneg fun p : ℕ × ℕ ↦ hd0 p.2 p.1).1
    ((Equiv.prodComm ℕ ℕ).summable_iff.2 hprod)).2

/-- A summable real sequence remains summable after multiplication by suitable weights `c n ≥ 1`
tending to infinity. -/
theorem Summable.exists_tendsto_atTop_summable_mul {a : ℕ → ℝ} (ha : Summable a) :
    ∃ c : ℕ → ℝ, (∀ n, 1 ≤ c n) ∧ Tendsto c atTop atTop ∧ Summable fun n ↦ c n * a n := by
  set b : ℕ → ℝ := fun n ↦ |a n| with hb_def
  have hb : Summable b := ha.abs
  have hb0 (n : ℕ) : 0 ≤ b n := abs_nonneg _
  -- A strictly increasing sequence of cut points `N k` beyond which the tail of `b` is `≤ 2⁻ᵏ`.
  obtain ⟨N, hN, hNtail⟩ : ∃ N : ℕ → ℕ, StrictMono N ∧
      ∀ k, ∑' m, b (m + N k) ≤ (1 / 2 : ℝ) ^ k :=
    extraction_forall_of_eventually fun k ↦
      (tendsto_sum_nat_add b).eventually (Iic_mem_nhds (by positivity))
  have hcol := summable_tsum_ite_le hb hb0 hNtail
  -- Only the indices `k ≤ n` contribute to the column `n`, since `k ≤ N k`.
  have hcol_eq (n : ℕ) : ∑' k, (if N k ≤ n then b n else 0) =
      ∑ k ∈ range (n + 1), if N k ≤ n then b n else 0 :=
    tsum_eq_sum fun k hk ↦ by
      have hk' : n + 1 ≤ k := by simpa using hk
      have hNk : k ≤ N k := hN.id_le k
      simp [show ¬N k ≤ n by omega]
  -- The weight `c n` is one more than the number of cut points `N k ≤ n`.
  set c : ℕ → ℝ := fun n ↦ 1 + ∑ k ∈ range (n + 1), if N k ≤ n then (1 : ℝ) else 0 with hc_def
  have hc1 (n : ℕ) : 1 ≤ c n := by
    have : 0 ≤ ∑ k ∈ range (n + 1), if N k ≤ n then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num
    simp only [hc_def]
    linarith
  refine ⟨c, hc1, tendsto_one_add_sum_ite hN, ?_⟩
  · -- `|c n * a n| ≤ b n + ∑ k ≤ n, if N k ≤ n then b n else 0`, which is summable.
    refine summable_abs_iff.1 ((hb.add hcol).of_nonneg_of_le (fun n ↦ abs_nonneg _) fun n ↦ ?_)
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans (hc1 n)), hcol_eq]
    simp only [hc_def, add_mul, one_mul, Finset.sum_mul]
    gcongr with k
    simp only [hb_def]
    split_ifs <;> simp

/-- A summable real family times a bounded real family is summable. -/
theorem Summable.mul_of_abs_le {ι : Type*} {f g : ι → ℝ} {C : ℝ} (hf : Summable f)
    (hg : ∀ i, |g i| ≤ C) : Summable fun i ↦ f i * g i :=
  summable_abs_iff.1 <| (hf.abs.mul_right C).of_nonneg_of_le (fun i ↦ abs_nonneg _) fun i ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg i) (abs_nonneg _)

/-- A summable real family is square summable. -/
theorem Summable.sq {ι : Type*} {f : ι → ℝ} (hf : Summable f) : Summable fun i ↦ f i ^ 2 := by
  -- `|f i| ≤ ∑' j, |f j|`, so `f i ^ 2 = f i * f i` is `f` times a bounded family
  simpa only [pow_two] using hf.mul_of_abs_le fun i ↦ hf.abs.le_tsum i fun _ _ ↦ abs_nonneg _

/-- Capping a summable real family by values that are nonnegative for all but finitely many
indices keeps it summable. -/
theorem Summable.min_of_eventually_nonneg {ι : Type*} {f c : ι → ℝ} (hf : Summable f)
    (hc : ∀ᶠ i in cofinite, 0 ≤ c i) : Summable fun i ↦ min (f i) (c i) := by
  refine hf.abs.of_norm_bounded_eventually ?_
  filter_upwards [hc] with i hi
  rw [Real.norm_eq_abs]
  rcases le_total (f i) (c i) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, abs_of_nonneg hi]
    exact h.trans (le_abs_self _)

/-- The positive parts of `f i - c i` sum to `∑' i, f i` minus the sum of the minima
`min (f i) (c i)`, for a summable real family `f` and caps `c` that are nonnegative for all but
finitely many indices. -/
theorem Summable.tsum_max_sub_zero_eq {ι : Type*} {f c : ι → ℝ} (hf : Summable f)
    (hc : ∀ᶠ i in cofinite, 0 ≤ c i) :
    ∑' i, max (f i - c i) 0 = ∑' i, f i - ∑' i, min (f i) (c i) := by
  rw [← hf.tsum_sub (hf.min_of_eventually_nonneg hc)]
  congr 1 with i
  rcases le_total (f i) (c i) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_self]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]

namespace TauCeti

/-- If `∑ i, a i * b i` converges while `∑ i, a i` diverges, then `|b i| < ε` for infinitely many
`i`, for every `ε > 0`: otherwise `|a i| ≤ |a i * b i| / ε` for all but finitely many `i`, and
`∑ i, a i` would converge. With weights `a`, the factor `b` thus has `liminf |b i| = 0`; unlike
`Antitone.tendsto_zero_of_summable_mul`, no monotonicity of `b` is assumed, and `b` need not tend
to `0`. -/
theorem frequently_abs_lt_of_summable_mul {ι : Type*} {a b : ι → ℝ} (ha : ¬ Summable a)
    (hab : Summable fun i ↦ a i * b i) {ε : ℝ} (hε : 0 < ε) : ∃ᶠ i in cofinite, |b i| < ε := by
  by_contra h
  refine ha ((hab.abs.mul_left ε⁻¹).of_norm_bounded_eventually ?_)
  filter_upwards [not_frequently.1 h] with i hi
  rw [Real.norm_eq_abs, abs_mul, le_inv_mul_iff₀ hε, mul_comm]
  exact mul_le_mul_of_nonneg_left (not_lt.1 hi) (abs_nonneg _)

/-- If a sequence `e` bounded below by `m` decreases at each step by at least `a n ≥ 0`, that is
`e (n + 1) + a n ≤ e n`, then the decrements are summable with `∑ a ≤ e 0 - m`. -/
theorem summable_and_tsum_le_sub_of_add_le {e a : ℕ → ℝ} {m : ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : ∀ n, e (n + 1) + a n ≤ e n) (hm : ∀ n, m ≤ e n) :
    Summable a ∧ ∑' n, a n ≤ e 0 - m := by
  have hsum (n : ℕ) : ∑ i ∈ range n, a i ≤ e 0 - m := by
    have := sum_le_sum fun i (_ : i ∈ range n) ↦ le_sub_iff_add_le'.2 (h i)
    rw [sum_range_sub'] at this
    linarith [hm n]
  exact ⟨summable_of_sum_range_le ha hsum, Real.tsum_le_of_sum_range_le ha hsum⟩

end TauCeti

/-- If `b` is antitone and `∑ n, a n * b n` converges while `∑ n, a n` diverges, then `b n → 0`:
otherwise `|b n|` stays above a positive constant, which makes `∑ n, |a n|` converge. Adapted,
with the sign hypotheses dropped, from `tendsto_zero_of_antitone_of_not_summable` in B. Braams,
`lean-NASC`, `NASC/Optimization/FirstOrderAndNewton.lean`, <https://github.com/bjbraams/lean-NASC>.
-/
theorem Antitone.tendsto_zero_of_summable_mul {a b : ℕ → ℝ} (hb : Antitone b)
    (hab : Summable fun n ↦ a n * b n) (ha : ¬ Summable a) : Tendsto b atTop (𝓝 0) := by
  by_contra h
  obtain ⟨c, hc, hev⟩ : ∃ c > 0, ∀ᶠ n in atTop, c ≤ |b n| := by
    rcases tendsto_atTop_of_antitone hb with h' | ⟨l, hl⟩
    · exact ⟨1, one_pos, (tendsto_abs_atBot_atTop.comp h').eventually_ge_atTop 1⟩
    · have hl0 : l ≠ 0 := by
        rintro rfl
        exact h hl
      exact ⟨|l| / 2, by positivity, hl.abs.eventually_const_le (half_lt_self (abs_pos.2 hl0))⟩
  rw [← Nat.cofinite_eq_atTop] at hev
  exact TauCeti.frequently_abs_lt_of_summable_mul ha hab hc (hev.mono fun _ hn ↦ not_lt.2 hn)

/-- If a nonnegative sequence `d` decreases by at least `a n * b n` at each step, with `a n ≥ 0`,
`b n ≥ 0`, `b` antitone and `∑ n, a n` divergent, then `b n → 0`: telescoping makes
`∑ n, a n * b n ≤ d 0` summable. This is how the residuals of Fejér monotone iterations, with
`d n` a squared distance to a fixed point, are shown to vanish. -/
theorem Antitone.tendsto_zero_of_add_mul_le {a b d : ℕ → ℝ} (hb : Antitone b)
    (ha : ∀ n, 0 ≤ a n) (hb₀ : ∀ n, 0 ≤ b n) (hd : ∀ n, 0 ≤ d n)
    (hstep : ∀ n, d (n + 1) + a n * b n ≤ d n) (hdiv : ¬ Summable a) :
    Tendsto b atTop (𝓝 0) :=
  hb.tendsto_zero_of_summable_mul
    (TauCeti.summable_and_tsum_le_sub_of_add_le (fun n ↦ mul_nonneg (ha n) (hb₀ n)) hstep hd).1
    hdiv

/-- Mixing nonnegative families `ν i`, each summing to one, with summable real weights
`a i` gives a summable family `a i * ν i m` on the product. -/
theorem Summable.prod_mul_of_hasSum_one {ι κ : Type*} {a : ι → ℝ} (ha : Summable a)
    {ν : ι → κ → ℝ} (hν0 : ∀ i m, 0 ≤ ν i m) (hν : ∀ i, HasSum (ν i) 1) :
    Summable fun p : ι × κ ↦ a p.1 * ν p.1 p.2 := by
  refine Summable.of_abs ?_
  simp only [abs_mul, abs_of_nonneg (hν0 _ _)]
  exact (summable_prod_of_nonneg fun p ↦ mul_nonneg (abs_nonneg _) (hν0 _ _)).2
    ⟨fun i ↦ (hν i).summable.mul_left |a i|, by
      simpa only [tsum_mul_left, fun i ↦ (hν i).tsum_eq, mul_one] using ha.abs⟩

/-- Mixing nonnegative families `ν i`, each summing to one, with real weights `a i`
summing to `A` gives a family `∑' i, a i * ν i m` summing to `A`. -/
theorem HasSum.tsum_mul_of_hasSum_one {ι κ : Type*} {a : ι → ℝ} {A : ℝ} (ha : HasSum a A)
    {ν : ι → κ → ℝ} (hν0 : ∀ i m, 0 ≤ ν i m) (hν : ∀ i, HasSum (ν i) 1) :
    HasSum (fun m ↦ ∑' i, a i * ν i m) A := by
  have hh := ha.summable.prod_mul_of_hasSum_one hν0 hν
  have hsw : Summable fun p : κ × ι ↦ a p.2 * ν p.2 p.1 := hh.prod_symm
  -- Sum over `m` first, then exchange the order of summation.
  refine hsw.prod.hasSum_iff.2 ?_
  rw [Summable.tsum_comm' hh (fun i ↦ hh.prod_factor i) fun m ↦ hsw.prod_factor m, ← ha.tsum_eq]
  exact tsum_congr fun i ↦ by simp only [tsum_mul_left, (hν i).tsum_eq, mul_one]

section Tail

variable {a : ℕ → ℝ}

/-- The tails `∑_{m > n} a m` of a nonnegative summable sequence decrease with `n`. -/
theorem Summable.antitone_tsum_Ioi (ha : Summable a) (ha0 : ∀ m, 0 ≤ a m) :
    Antitone fun n : ℕ ↦ ∑' m : Set.Ioi n, a m := fun _ _ hnm ↦
  have hsub := Set.Ioi_subset_Ioi hnm
  (ha.subtype _).tsum_le_tsum_of_inj (Set.inclusion hsub) (Set.inclusion_injective hsub)
    (fun j _ ↦ ha0 j) (fun _ ↦ le_rfl) (ha.subtype _)

/-- For a nonnegative summable sequence `a` with tails `Ψ m = ∑_{j > m} a j`, the sequence
`a m * Ψ m ^ k` is summable. -/
theorem Summable.mul_pow_tsum_Ioi (ha : Summable a) (ha0 : ∀ m, 0 ≤ a m) (k : ℕ) :
    Summable fun m ↦ a m * (∑' j : Set.Ioi m, a j) ^ k := by
  have hΨ0 : ∀ m : ℕ, 0 ≤ ∑' j : Set.Ioi m, a j := fun m ↦ tsum_nonneg fun j ↦ ha0 j
  refine (ha.mul_right ((∑' j : Set.Ioi 0, a j) ^ k)).of_nonneg_of_le
    (fun m ↦ mul_nonneg (ha0 m) (pow_nonneg (hΨ0 m) k)) fun m ↦ ?_
  have hle : ∑' j : Set.Ioi m, a j ≤ ∑' j : Set.Ioi 0, a j :=
    ha.antitone_tsum_Ioi ha0 (Nat.zero_le m)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hΨ0 m) hle k) (ha0 m)

/-- For a nonnegative summable sequence `a` with tails `Ψ n = ∑_{m > n} a m`,
`∑_{m > n} a m * Ψ m ^ k ≤ Ψ n ^ (k + 1) / (k + 1)`. This is the discrete counterpart of
`∫_x^∞ a(v) Ψ(v)^k dv = Ψ(x)^(k+1)/(k+1)` for `Ψ(x) = ∫_x^∞ a`. -/
theorem Summable.tsum_Ioi_mul_pow_tsum_Ioi_le (ha : Summable a) (ha0 : ∀ m, 0 ≤ a m)
    (n k : ℕ) :
    ∑' m : Set.Ioi n, a m * (∑' j : Set.Ioi (m : ℕ), a j) ^ k ≤
      (∑' m : Set.Ioi n, a m) ^ (k + 1) / (k + 1) := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℕ → ℝ, ∀ n, ∑' m : Set.Ioi n, a m = Ψ n := ⟨_, fun _ ↦ rfl⟩
  simp only [hΨ]
  have hΨ0 : ∀ n, 0 ≤ Ψ n := fun n ↦ hΨ n ▸ tsum_nonneg fun m ↦ ha0 m
  -- telescoping over the partial sums, using `Ψ (m - 1) = Ψ m + a m`
  have hpartial : ∀ M, (k + 1) * ∑ j ∈ range M,
      a (j + (n + 1)) * Ψ (j + (n + 1)) ^ k ≤ Ψ n ^ (k + 1) - Ψ (n + M) ^ (k + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hsplit : Ψ (n + M) = Ψ (n + M + 1) + a (n + M + 1) := by
        rw [← hΨ, ← hΨ, (ha.subtype _).tsum_Ioi_eq_add (not_isMax (n + M)), add_comm]
      -- Bernoulli's inequality `x ^ (k + 1) + (k + 1) x ^ k y ≤ (x + y) ^ (k + 1)`
      have hstep := pow_add_mul_le_add_pow (hΨ0 (n + M + 1))
        (by linarith [hΨ0 (n + M + 1), ha0 (n + M + 1)]) (k + 1)
      rw [← hsplit, Nat.add_sub_cancel] at hstep
      push_cast at hstep
      rw [sum_range_succ, mul_add, show M + (n + 1) = n + M + 1 by omega,
        show n + (M + 1) = n + M + 1 by omega]
      linarith
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [TauCeti.tsum_Ioi_eq_tsum_nat_add (fun m ↦ a m * Ψ m ^ k)]
  refine Real.tsum_le_of_sum_range_le (fun j ↦ mul_nonneg (ha0 _) (pow_nonneg (hΨ0 _) k))
    fun M ↦ ?_
  rw [le_div_iff₀ hk]
  linarith [hpartial M, pow_nonneg (hΨ0 (n + M)) (k + 1)]

end Tail

namespace TauCeti

open Finset in
/-- `c (x + t)ⁿ = ∑ₖ (n choose k) c x^(n-k) tᵏ`, as a finitely supported sum over `k`. -/
theorem hasSum_choose_mul_pow_mul_pow {𝕜 : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    (c x t : 𝕜) (n : ℕ) :
    HasSum (fun k ↦ (n.choose k : 𝕜) * c * x ^ (n - k) * t ^ k) (c * (x + t) ^ n) := by
  have h : c * (x + t) ^ n = ∑ k ∈ range (n + 1), (n.choose k : 𝕜) * c * x ^ (n - k) * t ^ k := by
    rw [add_comm x t, add_pow, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [mem_range, not_lt] at hk
  rw [Nat.choose_eq_zero_of_lt (by lia)]
  simp

/-- For `x, s ≥ 0`, the double series `∑ (n choose k) aₙ x^(n-k) sᵏ` over `n` and `k` converges
if and only if `∑ₙ aₙ (x + s)ⁿ` does. -/
theorem summable_choose_mul_pow_mul_pow_iff (a : ℕ → ℝ) {x s : ℝ} (hx : 0 ≤ x)
    (hs : 0 ≤ s) :
    Summable (fun p : ℕ × ℕ ↦ (p.1.choose p.2 : ℝ) * a p.1 * x ^ (p.1 - p.2) * s ^ p.2) ↔
      Summable fun n ↦ a n * (x + s) ^ n := by
  rw [← summable_abs_iff, ← summable_abs_iff (f := fun n ↦ a n * (x + s) ^ n)]
  simp only [abs_mul, abs_pow, Nat.abs_cast, abs_of_nonneg hx, abs_of_nonneg hs,
    abs_of_nonneg (add_nonneg hx hs)]
  rw [summable_prod_of_nonneg fun p ↦ by positivity]
  simp only [fun n ↦ (hasSum_choose_mul_pow_mul_pow |a n| x s n).tsum_eq,
    fun n ↦ (hasSum_choose_mul_pow_mul_pow |a n| x s n).summable, implies_true, true_and]

/-- A sum of two nonnegative real families is summable exactly when both families are. -/
theorem summable_add_iff_of_nonneg {ι : Type*} {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) : (Summable fun i ↦ f i + g i) ↔ Summable f ∧ Summable g :=
  ⟨fun h ↦ ⟨h.of_nonneg_of_le hf fun i ↦ le_add_of_nonneg_right (hg i),
    h.of_nonneg_of_le hg fun i ↦ le_add_of_nonneg_left (hf i)⟩, fun h ↦ h.1.add h.2⟩

/-- For nonnegative `μ` and `ν`, the weights `μᵢ + νⱼ + 1` are square summable against `a` exactly
when both `μᵢ + 1` and `νⱼ + 1` are. These are the weights of `H¹` of a product, and of the two
completed tensor products `H¹ ⊗̂ L²` and `L² ⊗̂ H¹`, in a product eigenbasis. -/
theorem summable_add_add_one_mul_sq_iff {ι κ : Type*} {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (a : ι × κ → ℝ) :
    (Summable fun p ↦ (μ p.1 + ν p.2 + 1) * a p ^ 2) ↔
      (Summable fun p ↦ (μ p.1 + 1) * a p ^ 2) ∧ Summable fun p ↦ (ν p.2 + 1) * a p ^ 2 := by
  have hμa (p : ι × κ) : 0 ≤ μ p.1 * a p ^ 2 := mul_nonneg (hμ p.1) (sq_nonneg _)
  have hνa (p : ι × κ) : 0 ≤ ν p.2 * a p ^ 2 := mul_nonneg (hν p.2) (sq_nonneg _)
  -- Split each weighted family into the nonnegative families `μᵢ aᵢⱼ²`, `νⱼ aᵢⱼ²` and `aᵢⱼ²`.
  rw [show (fun p ↦ (μ p.1 + ν p.2 + 1) * a p ^ 2) =
      fun p ↦ (μ p.1 * a p ^ 2 + a p ^ 2) + ν p.2 * a p ^ 2 from funext fun p ↦ by ring,
    show (fun p ↦ (μ p.1 + 1) * a p ^ 2) = fun p ↦ μ p.1 * a p ^ 2 + a p ^ 2 from
      funext fun p ↦ by ring,
    show (fun p ↦ (ν p.2 + 1) * a p ^ 2) = fun p ↦ ν p.2 * a p ^ 2 + a p ^ 2 from
      funext fun p ↦ by ring,
    summable_add_iff_of_nonneg (fun p ↦ add_nonneg (hμa p) (sq_nonneg _)) hνa,
    summable_add_iff_of_nonneg hμa fun p ↦ sq_nonneg _,
    summable_add_iff_of_nonneg hνa fun p ↦ sq_nonneg _]
  tauto

/-- If `x n ≥ 0`, `z i ≥ 0` and `x n + ∑_{i<n} z i` converges, then `z` is summable and `x`
converges. -/
theorem summable_and_tendsto_of_tendsto_add_sum {x z : ℕ → ℝ} {L : ℝ}
    (hx : ∀ n, 0 ≤ x n) (hz : ∀ n, 0 ≤ z n)
    (h : Tendsto (fun n ↦ x n + ∑ i ∈ range n, z i) atTop (𝓝 L)) :
    Summable z ∧ ∃ l, Tendsto x atTop (𝓝 l) := by
  obtain ⟨C, hC⟩ := h.bddAbove_range
  have hzs : Summable z := summable_of_sum_range_le hz fun n ↦
    (le_add_of_nonneg_left (hx n)).trans (hC ⟨n, rfl⟩)
  exact ⟨hzs, _, by simpa using h.sub hzs.hasSum.tendsto_sum_nat⟩

/-- If the terms `a i` have a uniform positive lower bound, then `a i / (a i ^ 2 + 1)`
and `1 / a i` are summable together. -/
theorem summable_div_sq_add_one_iff {ι : Type*} {a : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ i, δ ≤ a i) :
    Summable (fun i ↦ a i / (a i ^ 2 + 1)) ↔ Summable fun i ↦ 1 / a i := by
  have hpos (i : ι) := hδ.trans_le (ha i)
  constructor
  · intro h
    refine (h.mul_left (1 + (δ ^ 2)⁻¹)).of_nonneg_of_le
      (fun i ↦ one_div_nonneg.mpr (hpos i).le) fun i ↦ ?_
    have := hpos i
    field_simp
    nlinarith [ha i]
  · intro h
    refine h.of_nonneg_of_le (fun i ↦ ?_) fun i ↦ ?_ <;> have := hpos i
    · positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- For nonnegative `a i` and any `b > 0`, the terms `a i / (a i + b) ^ 2` and
`a i / (a i ^ 2 + 1)` are bounded by constant multiples of each other, so they are summable
together. -/
theorem summable_div_add_sq_iff {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : ℝ}
    (hb : 0 < b) :
    Summable (fun i ↦ a i / (a i + b) ^ 2) ↔ Summable fun i ↦ a i / (a i ^ 2 + 1) := by
  refine ⟨fun h ↦ .of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (h.mul_left (2 * (1 + b ^ 2))),
    fun h ↦ .of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (h.mul_left (1 + (b ^ 2)⁻¹))⟩ <;>
    have := ha i
  · positivity
  · have h1 : (a i + b) ^ 2 ≤ 2 * (1 + b ^ 2) * (a i ^ 2 + 1) := by
      nlinarith [sq_nonneg (a i - b), sq_nonneg (a i * b)]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), mul_right_comm,
      mul_comm (a i)]
    gcongr
  · positivity
  · have h1 : a i ^ 2 + 1 ≤ (1 + (b ^ 2)⁻¹) * (a i + b) ^ 2 := by
      have h2 : (b ^ 2)⁻¹ * b ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
      calc a i ^ 2 + 1 = a i ^ 2 + (b ^ 2)⁻¹ * b ^ 2 := by rw [h2]
        _ ≤ (a i + b) ^ 2 + (b ^ 2)⁻¹ * (a i + b) ^ 2 := by gcongr <;> linarith
        _ = _ := by ring
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), mul_right_comm,
      mul_comm (a i)]
    gcongr

/-- Weighted powers with real weights that are summable at radius `s` are summable
at every nonnegative radius `r ≤ s`, for any family of natural-number exponents. -/
theorem summable_mul_pow_of_le {ι : Type*} {w : ι → ℝ} {degree : ι → ℕ}
    {r s : ℝ≥0} (hrs : r ≤ s) (h : Summable fun i ↦ w i * (s : ℝ) ^ degree i) :
    Summable fun i ↦ w i * (r : ℝ) ^ degree i :=
  .of_abs <| h.abs.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun i ↦ by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, NNReal.abs_eq, NNReal.abs_eq]
    gcongr

/-- Repeating each real term a finite natural number of times preserves
summability exactly when the multiplicity-weighted family is summable. -/
theorem summable_sigma_fin_iff {ι : Type*} {a : ι → ℝ} (m : ι → ℕ) :
    Summable (fun p : Σ i, Fin (m i) ↦ a p.1) ↔
      Summable (fun i ↦ (m i : ℝ) * a i) := by
  rw [← summable_abs_iff, ← summable_abs_iff (f := fun i ↦ (m i : ℝ) * a i)]
  simp only [abs_mul, Nat.abs_cast]
  rw [summable_sigma_of_nonneg fun p ↦ abs_nonneg _]
  constructor
  · rintro ⟨_, h⟩
    simpa using h
  · intro h
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa using h

/-- A family with summable squares eventually satisfies `b i * C ≤ 1`, for any real `C`. -/
theorem eventually_mul_le_one_of_summable_sq {ι : Type*} {b : ι → ℝ}
    (hb : Summable (fun i ↦ b i ^ 2)) (C : ℝ) : ∀ᶠ i in cofinite, b i * C ≤ 1 := by
  filter_upwards [hb.tendsto_cofinite_zero.eventually
    (ge_mem_nhds (show (0 : ℝ) < (C ^ 2 + 1)⁻¹ by positivity))] with i hi
  have hsq : (b i * C) ^ 2 ≤ 1 :=
    calc
      _ = b i ^ 2 * C ^ 2 := by ring
      _ ≤ (C ^ 2 + 1)⁻¹ * C ^ 2 := by gcongr
      _ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
  nlinarith

private lemma pow_neg_succ_natAbs (r : ℝ) :
    (fun n : ℕ ↦ r ^ (-(n + 1 : ℤ)).natAbs) = fun n : ℕ ↦ r * r ^ n := by
  ext n; rw [(by omega : (-(n + 1 : ℤ)).natAbs = n + 1), pow_succ']

/-- For `0 ≤ r < 1`, the bilateral geometric series `k ↦ r ^ k.natAbs` on `ℤ` is summable. -/
theorem summable_pow_natAbs {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable fun k : ℤ ↦ r ^ k.natAbs :=
  Summable.of_nat_of_neg_add_one (summable_geometric_of_lt_one hr₀ hr₁)
    (pow_neg_succ_natAbs r ▸ (summable_geometric_of_lt_one hr₀ hr₁).mul_left r)

/-- For `0 ≤ r < 1`, `k ↦ r ^ k.natAbs` on `ℤ` sums to `(1 + r) * (1 - r)⁻¹`. -/
theorem tsum_pow_natAbs {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∑' k : ℤ, r ^ k.natAbs) = (1 + r) * (1 - r)⁻¹ := by
  have h1 : (fun n : ℕ ↦ r ^ (n : ℤ).natAbs) = fun n : ℕ ↦ r ^ n := by ext n; simp
  rw [tsum_of_nat_of_neg_add_one (h1 ▸ summable_geometric_of_lt_one hr₀ hr₁)
    (pow_neg_succ_natAbs r ▸ (summable_geometric_of_lt_one hr₀ hr₁).mul_left r), h1,
    pow_neg_succ_natAbs, tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]; ring

/-- For `0 ≤ r < 1`, the nonzero modes of `r ^ k.natAbs` sum to `2 * (r * (1 - r)⁻¹)`. -/
theorem tsum_ite_eq_zero_pow_natAbs {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∑' k : ℤ, if k = 0 then (0 : ℝ) else r ^ k.natAbs) = 2 * (r * (1 - r)⁻¹) := by
  have hite := (summable_pow_natAbs hr₀ hr₁).tsum_eq_add_tsum_ite (0 : ℤ)
  rw [tsum_pow_natAbs hr₀ hr₁, Int.natAbs_zero, pow_zero] at hite
  have : 1 - r ≠ 0 := sub_ne_zero.2 hr₁.ne'; field_simp at hite ⊢; linarith

/-- Along `𝓝[≥] 0`, the nonzero-mode bilateral geometric sum `∑'_{k ≠ 0} r ^ |k|` tends to `0`. -/
theorem tendsto_tsum_ite_eq_zero_pow_natAbs :
    Tendsto (fun r : ℝ ↦ ∑' k : ℤ, if k = 0 then (0 : ℝ) else r ^ k.natAbs) (𝓝[≥] 0) (𝓝 0) :=
  ((by simpa using (((tendsto_id (α := ℝ)).mul (((tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_id).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0))).const_mul 2) :
      Tendsto (fun r : ℝ ↦ 2 * (r * (1 - r)⁻¹)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds).congr'
    (eventually_of_mem (Ico_mem_nhdsGE zero_lt_one) fun _ hr ↦
      (tsum_ite_eq_zero_pow_natAbs hr.1 hr.2).symm)

/-- The alternating series of the falling factorials of `a` detects `a = 0`:
`∑ₖ (-1)ᵏ a (a - 1) ⋯ (a - k + 1) / k! = 1{a = 0}`, where the terms with `k > a` vanish. For a
random count `a`, integrating this writes the probability that `a = 0` as the alternating series
of the factorial moments of `a` weighted by `1 / k!`. -/
theorem tsum_neg_one_pow_div_factorial_mul_descFactorial (a : ℕ) :
    ∑' k, (-1) ^ k / k.factorial * (a.descFactorial k : ℝ) = if a = 0 then 1 else 0 := by
  rw [tsum_eq_sum (s := range (a + 1)) fun k hk ↦ ?_]
  · have := congrArg (Int.cast : ℤ → ℝ) (Int.alternating_sum_range_choose (n := a))
    push_cast at this
    rw [← this]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    field_simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by simpa using hk), Nat.cast_zero, mul_zero]

/-- A sequence whose steps are eventually bounded by a summable sequence is Cauchy. -/
theorem cauchySeq_of_eventually_dist_le_of_summable {α : Type*} [PseudoMetricSpace α]
    {x : ℕ → α} {d : ℕ → ℝ} (hd : Summable d)
    (h : ∀ᶠ m in atTop, dist (x m) (x (m + 1)) ≤ d m) : CauchySeq x := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  exact (cauchySeq_shift n).mp <| cauchySeq_of_dist_le_of_summable (fun k ↦ d (k + n))
    (fun k ↦ by simpa only [Nat.succ_add] using hn (k + n) (Nat.le_add_left n k))
    ((summable_nat_add_iff n).mpr hd)

/-- A nonnegative family, split into shells by `shell : α → ℕ`, is summable with total at most
`∑' j, bound j` if the finite partial sums over each shell are at most `bound j` and `bound` is
summable. -/
theorem summable_and_tsum_le_of_shell_bounds {α : Type*} (shell : α → ℕ)
    {w : α → ℝ} {bound : ℕ → ℝ} (hw : ∀ γ, 0 ≤ w γ) (hsum : Summable bound)
    (hshell : ∀ (t : Finset α) j, ∑ γ ∈ t with shell γ = j, w γ ≤ bound j) :
    Summable w ∧ (∑' γ, w γ) ≤ ∑' j, bound j := by
  classical
  have hb (j : ℕ) : 0 ≤ bound j := by simpa using hshell ∅ j
  have hpartial (t : Finset α) : ∑ γ ∈ t, w γ ≤ ∑' j, bound j := by
    let J := t.image shell
    rw [← Finset.sum_fiberwise_of_maps_to (t := J) (fun γ hγ ↦ Finset.mem_image_of_mem shell hγ) w]
    exact (Finset.sum_le_sum fun j _ ↦ hshell t j).trans (hsum.sum_le_tsum J (fun j _ ↦ hb j))
  exact ⟨summable_of_sum_le hw hpartial, Real.tsum_le_of_sum_le hw hpartial⟩

/-- A nonnegative family dominated by `M` times a summable family with sum at most `b` is summable,
with sum at most `M b`. -/
theorem summable_and_tsum_le_of_le_mul {α : Type*} {f g : α → ℝ} {M b : ℝ}
    (hf : ∀ a, 0 ≤ f a) (hle : ∀ a, f a ≤ M * g a) (hM : 0 ≤ M) (hg : Summable g)
    (hsum : ∑' a, g a ≤ b) : Summable f ∧ ∑' a, f a ≤ M * b := by
  have hMg := hg.mul_left M
  have hfs : Summable f := .of_nonneg_of_le hf hle hMg
  refine ⟨hfs, ?_⟩
  calc ∑' a, f a ≤ ∑' a, M * g a := hfs.tsum_le_tsum hle hMg
    _ = M * ∑' a, g a := tsum_mul_left
    _ ≤ M * b := mul_le_mul_of_nonneg_left hsum hM

/-- Countably many continuous real functions on a `σ`-compact space admit positive weights `c i`
for which the series `∑' i, c i * F i x` is summable at every point `x`. -/
theorem exists_pos_forall_summable_mul {X ι : Type*} [TopologicalSpace X] [SigmaCompactSpace X]
    [Countable ι] {F : ι → X → ℝ} (hF : ∀ i, Continuous (F i)) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ x, Summable fun i => c i * F i x := by
  -- Weight `F i` by `2⁻¹ ^ e i` divided by a bound of `|F i|` on the `e i`-th set of a monotone
  -- compact covering, for an injection `e` of the index type into `ℕ`.
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  have hbound (i : ι) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ compactCovering X (e i), |F i x| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_compactCovering X (e i)).bddAbove_image (hF i).abs.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx => (hM (Set.mem_image_of_mem _ hx)).trans
      (le_max_left _ _)⟩
  choose M hM0 hM using hbound
  set c : ι → ℝ := fun i => (1 / 2 : ℝ) ^ e i / (1 + M i)
  have hc (i : ι) : 0 < c i := div_pos (by positivity) (by linarith [hM0 i])
  refine ⟨c, hc, fun x => ?_⟩
  -- Only the finitely many indices with `e i < n`, for `x` in the `n`-th compact set, escape the
  -- geometric bound.
  obtain ⟨n, hn⟩ := exists_mem_compactCovering x
  refine Summable.of_norm_bounded_eventually (summable_geometric_two.comp_injective he) ?_
  have hfin : {i | ¬ ‖c i * F i x‖ ≤ (1 / 2 : ℝ) ^ e i} ⊆ e ⁻¹' Set.Iio n := by
    intro i hi
    by_contra hlt
    refine hi ?_
    have hx : x ∈ compactCovering X (e i) := compactCovering_subset X (not_lt.1 hlt) hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hc i)]
    calc c i * |F i x| ≤ c i * (1 + M i) :=
          mul_le_mul_of_nonneg_left (by linarith [hM i x hx]) (hc i).le
      _ = (1 / 2 : ℝ) ^ e i := div_mul_cancel₀ _ (by linarith [hM0 i])
  exact eventually_cofinite.2 (((Set.finite_Iio _).preimage he.injOn).subset hfin)

section Renewal

/-- The partial sums of a sequence obeying the renewal inequality satisfy
`(1 - ∑ w) ∑_{n < N} vₙ ≤ ∑_{n < N} uₙ`. -/
private theorem one_sub_tsum_mul_sum_range_le {u v w : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hw : ∀ n, 0 ≤ w n) (hws : Summable w)
    (h : ∀ n, v n ≤ u n + ∑ p ∈ antidiagonal n, v p.1 * w p.2) (N : ℕ) :
    (1 - ∑' n, w n) * ∑ n ∈ range N, v n ≤ ∑ n ∈ range N, u n := by
  have hconv : ∑ n ∈ range N, ∑ p ∈ antidiagonal n, v p.1 * w p.2 ≤
      (∑' n, w n) * ∑ n ∈ range N, v n := by
    rw [sum_congr rfl fun n _ ↦ Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ v i * w j) n]
    simp only [Nat.succ_eq_add_one]
    rw [sum_range_diag_flip N (fun i j ↦ v i * w j), mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hws.sum_le_tsum _ fun j _ ↦ hw j) (hv i)
  have := sum_le_sum fun n (_ : n ∈ range N) ↦ h n
  rw [sum_add_distrib] at this
  linarith

/-- **Renewal inequality.** If `v ≥ 0` satisfies `vₙ ≤ uₙ + ∑_{i + j = n} vᵢ wⱼ`, where `u` is
summable and `w ≥ 0` is summable with `∑ w < 1`, then `v` is summable. -/
theorem summable_of_le_add_sum_antidiagonal {u v w : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hw : ∀ n, 0 ≤ w n) (hus : Summable u) (hws : Summable w) (hlt : ∑' n, w n < 1)
    (h : ∀ n, v n ≤ u n + ∑ p ∈ antidiagonal n, v p.1 * w p.2) : Summable v := by
  refine summable_of_sum_range_le hv (c := (∑' n, |u n|) / (1 - ∑' n, w n)) fun N ↦ ?_
  rw [le_div_iff₀' (sub_pos.2 hlt)]
  refine (one_sub_tsum_mul_sum_range_le hv hw hws h N).trans ?_
  exact (sum_le_sum fun n _ ↦ le_abs_self (u n)).trans
    (hus.abs.sum_le_tsum _ fun n _ ↦ abs_nonneg (u n))

/-- **Renewal inequality.** If `v ≥ 0` satisfies `vₙ ≤ uₙ + ∑_{i + j = n} vᵢ wⱼ`, where `u` is
summable and `w ≥ 0` is summable with `∑ w < 1`, then `∑ v ≤ ∑ u / (1 - ∑ w)`. -/
theorem tsum_le_div_of_le_add_sum_antidiagonal {u v w : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hw : ∀ n, 0 ≤ w n) (hus : Summable u) (hws : Summable w) (hlt : ∑' n, w n < 1)
    (h : ∀ n, v n ≤ u n + ∑ p ∈ antidiagonal n, v p.1 * w p.2) :
    ∑' n, v n ≤ (∑' n, u n) / (1 - ∑' n, w n) := by
  have hpos : 0 < 1 - ∑' n, w n := sub_pos.2 hlt
  refine le_of_tendsto_of_tendsto'
    (summable_of_le_add_sum_antidiagonal hv hw hus hws hlt h).hasSum.tendsto_sum_nat
    (hus.hasSum.tendsto_sum_nat.div_const _) fun N ↦ ?_
  rw [le_div_iff₀' hpos]
  exact one_sub_tsum_mul_sum_range_le hv hw hws h N

/-- If `v ≥ 0` satisfies `v (n + 1) ≤ c * v n + uₙ`, where `c < 1` and `u` is summable, then `v`
is summable. The constant `c` may be negative. -/
theorem summable_of_le_mul_add {u v : ℕ → ℝ} {c : ℝ} (hv : ∀ n, 0 ≤ v n) (hus : Summable u)
    (hc : c < 1) (h : ∀ n, v (n + 1) ≤ c * v n + u n) : Summable v := by
  -- This is the renewal inequality with the single weight `max c 0` at lag one.
  let w : ℕ → ℝ := fun n ↦ if n = 1 then max c 0 else 0
  have hws : HasSum w (max c 0) := hasSum_ite_eq 1 (max c 0)
  have hu : Summable fun n ↦ if n = 0 then v 0 else u (n - 1) :=
    (summable_nat_add_iff 1).1 (by simpa using hus)
  refine summable_of_le_add_sum_antidiagonal hv (fun n ↦ ?_) hu hws.summable
    (hws.tsum_eq ▸ max_lt hc one_pos) fun n ↦ ?_
  · by_cases hn : n = 1 <;> simp [w, hn]
  cases n with
  | zero => simp [w]
  | succ n =>
    rw [sum_eq_single (n, 1)]
    · have := mul_le_mul_of_nonneg_right (le_max_left c 0) (hv n)
      simp only [w, ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      linarith [h n]
    · rintro ⟨i, j⟩ hij hne
      rw [mem_antidiagonal] at hij
      have hj : j ≠ 1 := by rintro rfl; exact hne (by simp; omega)
      simp [w, hj]
    · simp

end Renewal

section MonotoneSeries

open Set

variable {ι α : Type*} [Preorder α] {f : ι → α → ℝ} {a b : α}

/-- A family of functions monotone on `[a, b]` that is summable at `a` and at `b` is summable at
every point of `[a, b]`. -/
theorem summable_of_monotoneOn_Icc {x : α}
    (hf : ∀ i, MonotoneOn (f i) (Icc a b)) (ha : Summable fun i ↦ f i a)
    (hb : Summable fun i ↦ f i b) (hx : x ∈ Icc a b) :
    Summable fun i ↦ f i x := by
  have hab : a ≤ b := hx.1.trans hx.2
  have h : Summable fun i ↦ f i x - f i a :=
    (hb.sub ha).of_nonneg_of_le
      (fun i ↦ sub_nonneg.2 (hf i (left_mem_Icc.2 hab) hx hx.1))
      (fun i ↦ sub_le_sub_right (hf i hx (right_mem_Icc.2 hab) hx.2) _)
  simpa using h.add ha

/-- If a series of functions monotone on `[a, b]` converges at `a` and at `b`, its remainders
`∑' i, f i x - ∑ i ∈ s, f i x` are monotone on `[a, b]`. -/
theorem monotoneOn_tsum_sub_sum (hf : ∀ i, MonotoneOn (f i) (Icc a b))
    (ha : Summable fun i ↦ f i a) (hb : Summable fun i ↦ f i b) (s : Finset ι) :
    MonotoneOn (fun x ↦ ∑' i, f i x - ∑ i ∈ s, f i x) (Icc a b) := by
  intro x hx y hy hxy
  have hsx := summable_of_monotoneOn_Icc hf ha hb hx
  have hsy := summable_of_monotoneOn_Icc hf ha hb hy
  have h := (hsy.sub hsx).sum_le_tsum s fun i _ ↦ sub_nonneg.2 (hf i hx hy hxy)
  rw [hsy.tsum_sub hsx, Finset.sum_sub_distrib] at h
  linarith

end MonotoneSeries

end TauCeti

/-- **Weierstrass genus selection** (Rudin, Theorem 15.9, with natural multiplicities). If
`r : ι → ℝ` tends to infinity along the cofinite filter, then for any multiplicity function
`m : ι → ℕ` there exist exponents `p : ι → ℕ` such that
`∑' i, m i * (R / r i) ^ (p i + 1) < ∞` for every `R > 0`. -/
theorem Filter.Tendsto.exists_summable_mul_div_pow {ι : Type*} {r : ι → ℝ}
    (hr : Tendsto r cofinite atTop) (m : ι → ℕ) :
    ∃ p : ι → ℕ, ∀ R : ℝ, 0 < R → Summable fun i ↦ (m i : ℝ) * (R / r i) ^ (p i + 1) := by
  have hker : (atTop : Filter ℝ).ker = ∅ :=
    le_cofinite_iff_ker.mp (Filter.atTop_le_cofinite : (atTop : Filter ℝ) ≤ cofinite)
  have : Countable ι := Set.countable_univ_iff.mp <| by
    simpa [hker] using hr.countable_compl_preimage_ker
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat ι
  -- Rudin's exponent `idx i`, raised by `m i` so that `m i * (1 / 2) ^ m i ≤ 1` absorbs the
  -- multiplicity and the tail is dominated by `∑' i, (1 / 2) ^ (idx i + 1)`.
  refine ⟨fun i ↦ idx i + m i, fun R hR ↦ ?_⟩
  have hgeom : Summable fun i ↦ (1 / 2 : ℝ) ^ (idx i + 1) :=
    ((summable_nat_add_iff 1).mpr summable_geometric_two).comp_injective hidx
  refine Summable.of_norm_bounded_eventually hgeom ?_
  filter_upwards [hr.eventually_gt_atTop (2 * R)] with i hi
  have hr_pos : 0 < r i := by linarith
  have hhalf : R / r i ≤ 1 / 2 := (div_le_iff₀ hr_pos).mpr (by linarith)
  have hm_two : (m i : ℝ) * (1 / 2 : ℝ) ^ m i ≤ 1 := by
    have hlt : (m i : ℝ) ≤ (2 : ℝ) ^ m i := by exact_mod_cast (m i).lt_two_pow_self.le
    calc (m i : ℝ) * (1 / 2 : ℝ) ^ m i ≤ (2 : ℝ) ^ m i * (1 / 2 : ℝ) ^ m i := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    (m i : ℝ) * (R / r i) ^ (idx i + m i + 1)
      ≤ (m i : ℝ) * (1 / 2 : ℝ) ^ (idx i + m i + 1) := by gcongr
    _ = ((m i : ℝ) * (1 / 2 : ℝ) ^ m i) * (1 / 2 : ℝ) ^ (idx i + 1) := by
        rw [add_right_comm, add_assoc, pow_add]; ring
    _ ≤ 1 * (1 / 2 : ℝ) ^ (idx i + 1) := by gcongr
    _ = (1 / 2 : ℝ) ^ (idx i + 1) := one_mul _

/-- If a real sequence `r` tends to infinity, then `∑' n, (R / r n) ^ (n + 1)` converges for every
real `R`. For `r n = ‖a n‖`, this says that the variable genera `p n = n` are admissible for the
canonical product with zeros `a n`. -/
theorem Filter.Tendsto.summable_div_pow_succ {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (R : ℝ) :
    Summable fun n ↦ (R / r n) ^ (n + 1) := by
  -- Eventually `|R| / r n ≤ 1 / 2`, so the terms are eventually at most `2 ^ -(n + 1)`.
  refine .of_norm_bounded_eventually
    ((summable_nat_add_iff 1).mpr summable_geometric_two) ?_
  filter_upwards [Nat.cofinite_eq_atTop ▸ hr.eventually_gt_atTop (2 * |R|)] with n hn
  have hpos : 0 < r n := lt_of_le_of_lt (by positivity) hn
  rw [Real.norm_eq_abs, abs_pow, abs_div, abs_of_pos hpos]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [div_le_iff₀ hpos]
  linarith
