/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Order.Antidiag.Pi
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Basic.ENNReal.Real
import TauCeti.Data.ENNReal.Inv
import TauCeti.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Group
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Sums of extended nonnegative series

A series in `ℝ≥0∞` with a finite sum has a convergent real-valued series obtained by applying
`ENNReal.toReal` termwise. The real sum is the `toReal` of the original sum. This converts
nonnegative mass series into real probability formulas without repeating the finiteness argument.
In particular, the `ℓ¹` distance `∑' i, |(f i).toReal - (g i).toReal|` of two families of finite
terms is the `toReal` of `∑' i, (f i - g i + (g i - f i))`, a sum of nonnegative terms that needs
no summability bookkeeping and is finite when `f` and `g` have finite sums.

Summing the indicator of a set `s` with value one counts its elements: the sum is `s.encard`.
This is the indicator form of `ENNReal.tsum_set_one`.

Every `y : ℝ≥0∞` is bounded by the arithmetic series `∑ⱼ a 1{j a < y}` for any step `a ≠ 0`,
and by the dyadic series `1 + ∑ₖ 2^k 1{2^k < y}`. Applied pointwise to
a nonnegative function and integrated, this bounds its integral by a weighted sum of the measures
of its dyadic level sets. More generally, for `N > 1` and `p > 0`, the power `tᵖ` is compared
with the series `∑ₖ N^{kp} 1{Nᵏ < t}` from both sides:
`tᵖ ≤ 1 + Nᵖ ∑ₖ N^{kp} 1{Nᵏ < t}` and `∑ₖ N^{kp} 1{Nᵏ < t} ≤ (1 - N⁻ᵖ)⁻¹ tᵖ`; the
second one also holds for the sum over all integers `k`.

A finite product of infinite sums in `ℝ≥0∞` expands as the infinite sum over the dependent
product type of the products of terms (`ENNReal.prod_tsum`), and a fiber-constant series over `A`
regroups by fiber cardinalities (`ENNReal.tsum_encard_sep_eq_mul`).
Grouping `∑' i, v i` along a map `f : I → Y` in this way bounds each fibre by a weight
`w y ≥ v i` times its cardinality, or by a cardinality bound `c y`; the same holds for a covering
relation `R : I → Y → Prop` in place of `f`, and for an injective map into pairs `P × P` landing
in squares `S y ×ˢ S y`, with fibre bound `(c y) ^ 2` when `(S y).encard ≤ c y`.
Bounding each `c j` by a sum of `e B` over the finite sets `B` containing a fixed index `i` and
`j` bounds `∑_j c j` by counting each set `B ∋ i` once for each of its other `|B| - 1` indices.

For an infinite index type the same expansion holds over the families that differ from a base
family `x₀` at finitely many indices, when every weight is `1` at `x₀`: the product of the sums
is then the supremum of its finite partial products (`ENNReal.tsum_finprod_eq_iSup_prod_tsum`).
This is the form of an Euler product in `[0, ∞]`.

A family of finite terms bounded outside a finite set of indices by a family with finite sum has
finite sum. This is the comparison test for eventual majorants of tail probabilities.

If sets `S u` converge pointwise to `S₀` inside a set on which a family has a finite sum, then its
sums over `S u` converge to its sum over `S₀`. This is the version in `ℝ≥0∞` of
`Summable.tendsto_tsum_subtype`.

If a sequence decays as `aₖ₊₁ ≤ q (aₖ + bₖ)` and `q M < 1`, then summing against the
weights `Mᵏ` absorbs the sequence into the left side:
`∑ₖ Mᵏ aₖ ≤ (1 - q M)⁻¹ (a₀ + q M ∑ₖ Mᵏ bₖ)`. This is how a decay of level sets becomes an `Lᵖ`
bound in the Caffarelli–Peral approach to `W^{1,p}` estimates.

The decrements of an antitone sequence `b : ℕ → ℝ≥0∞` with limit `L` telescope:
`L + ∑ₖ (b k - b (k + 1)) = b 0`, with no finiteness assumption. Likewise the increments of a
monotone sequence `a : ℤ → ℝ≥0∞` telescope over the whole past: if `a` tends to `L` at `-∞`, then
`L + ∑_{j ≤ n} (a j - a (j - 1)) = a n`. Applied to running maxima, this writes a running maximum
as its value at `-∞` plus the sum of its increments.

Pairing a sequence `u` with the tails of a sequence `a` is pairing `a` with the partial sums of
`u` (summation by parts in `ℝ≥0∞`, with no finiteness assumption).

Summing the residue-class sums `∑' q, f (k + q M)` over the `M + 1` representatives `k` of a
closed interval counts every integer at most twice.

A product of copies of one factor `p` in `ℝ≥0∞` always converges and is monotone in `p`, and over
an infinite type it vanishes when `p < 1`.

A finite sum in `ℝ≥0∞` has only finitely many terms at least one, so for `0 ≤ p` the `p`-th power
sum of the distances from a real family that is not bounded above to one that is bounded above is
infinite. For the same reason a finite sum of natural numbers is a natural number.

## Main declarations

* `HasSum.toReal`: a series in `ℝ≥0∞` with finite sum has the termwise `toReal` sum.
* `ENNReal.tsum_ofReal_ne_top_iff`: a nonnegative real family is summable exactly when the
  `ℝ≥0∞` sum of its terms is finite.
* `ENNReal.tsum_sub_add_sub_ne_top`, `ENNReal.toReal_tsum_sub_add_sub`: the `ℓ¹` distance of two
  families written in `ℝ≥0∞` with truncated differences, and read in `ℝ`.
* `Filter.EventuallyLE.ennreal_tsum_lt_top`: comparison with a cofinitely larger family of finite
  sum.
* `ENNReal.tendsto_tsum_subtype_of_ne_top`: sums over sets which converge pointwise inside a set
  with finite sum converge.
* `ENNReal.exists_tsum_eq_natCast`: a finite sum of natural numbers is a natural number.
* `ENNReal.tsum_indicator_one`: summing the indicator of `s` with value one gives `s.encard`.
* `ENNReal.tsum_ite_eq_div` factors a common divisor out of a sum omitting one index.
* `ENNReal.le_one_add_tsum_pow_indicator`: `y ≤ 1 + ∑ₖ 2^k 1{2^k < y}`.
* `ENNReal.le_tsum_ite_natCast_mul_lt`: `y ≤ ∑ⱼ a 1{j a < y}` for every step `a ≠ 0`.
* `ENNReal.rpow_le_one_add_mul_tsum_indicator`: `tᵖ ≤ 1 + Nᵖ ∑ₖ N^{kp} 1{Nᵏ < t}`.
* `ENNReal.tsum_indicator_le_mul_rpow`: `∑ₖ N^{kp} 1{Nᵏ < t} ≤ (1 - N⁻ᵖ)⁻¹ tᵖ`.
* `ENNReal.tsum_zpow_indicator_le_mul_rpow`: the same for the sum over all `k ∈ ℤ`.
* `ENNReal.sum_range_pow_sub_le_inv_one_sub`: `∑_{j ≤ m} a ^ (m - j) ≤ (1 - a)⁻¹`.
* `ENNReal.one_add_pow_eq_tsum_descFactorial`: the binomial expansion of `(1 + s) ^ a` in the
  falling factorials of `a`, `(1 + s) ^ a = ∑ₖ a (a - 1) ⋯ (a - k + 1) sᵏ / k!`.
* `ENNReal.prod_tsum`: `∏ i, ∑' y, f i y = ∑' x : ∀ i, κ i, ∏ i, f i (x i)`.
* `ENNReal.tsum_prod_inv_pow_natAbs_lt_top`: `∑' x : ι → ℤ, ∏ i, q⁻¹ ^ |x i| < ∞` for `q > 1`.
* `ENNReal.tsum_finprod_eq_iSup_prod_tsum`: if `w v (x₀ v) = 1` for all `v`, the sum over the
  families `p` differing from `x₀` at finitely many indices of `∏ᶠ v, w v (p v)` is
  `⨆ S : Finset V, ∏ v ∈ S, ∑' x, w v x`.
* `ENNReal.tsum_encard_sep_eq_mul`: regrouping a `tsum` over `A` by fiber `encard`.
* `ENNReal.tsum_le_tsum_mul_encard`: if `v i ≤ w (f i)` for every `i`, then
  `∑' i, v i ≤ ∑' y, w y * (f ⁻¹' {y}).encard`.
* `ENNReal.tsum_le_tsum_mul_of_map_encard_le`: with a fibre bound `(f ⁻¹' {y}).encard ≤ c y`,
  `∑' i, v i ≤ ∑' y, w y * c y`.
* `ENNReal.tsum_le_tsum_mul_of_rel_encard_le`: for a covering relation `R : I → Y → Prop` with
  `∀ i, ∃ y, R i y ∧ v i ≤ w y` and fibre bound `{i | R i y}.encard ≤ c y`,
  `∑' i, v i ≤ ∑' y, w y * c y`.
* `ENNReal.tsum_le_tsum_mul_sq_of_inj_mem_prod`: when an injective map `ι : I → P × P` lands each
  index `i` in a product `S y ×ˢ S y` with `v i ≤ w y` and `(S y).encard ≤ c y`, then
  `∑' i, v i ≤ ∑' y, w y * (c y) ^ 2`.
* `ENNReal.tsum_le_mul_tsum_of_pairwise_disjoint`: sums bounded by sums over pairwise disjoint
  subsets of `T` add up to at most the sum over `T`.
* `ENNReal.tsum_le_tsum_card_sub_one_mul`: if `c i = 0` and each `c j` is at most the sum of `e B`
  over the finite sets `B ∋ i, j`, then `∑_j c j ≤ ∑_{B ∋ i} (|B| - 1) e B`.
* `ENNReal.tsum_pow_mul_le_of_le_mul_add`: summing a decay `aₖ₊₁ ≤ q (aₖ + bₖ)` against the
  weights `Mᵏ`, with `q M < 1`.
* `ENNReal.tsum_le_add_of_add_le`: if `xₙ + uₙ₊₂ ≤ uₙ` for every `n`, then `∑ₙ xₙ ≤ u₀ + u₁`.
* `ENNReal.add_tsum_sub_eq_of_antitone`: the decrements of an antitone sequence `b : ℕ → ℝ≥0∞`,
  together with its limit `L`, add up to `b 0`.
* `ENNReal.add_tsum_sub_eq_of_monotone`: the increments of a monotone sequence `a : ℤ → ℝ≥0∞`
  up to time `n`, together with its limit `L` at `-∞`, add up to `a n`.
* `ENNReal.sum_range_add_one_le_tsum_subtype_int_le`: the terms of `x : ℤ → ℝ≥0∞` at the times
  `1, …, n` sum to at most its sum over all integers up to `n`.
* `ENNReal.tsum_mul_tsum_add_eq_tsum_sum_range_mul`: summation by parts for tails,
  `∑ₙ uₙ ∑_{k ≥ n} aₖ = ∑ₘ (∑_{n ≤ m} uₙ) aₘ`.
* `ENNReal.tsum_mul_tsum_eq_tsum_sum_antidiagonal`: the Cauchy product formula.
* `ENNReal.prod_tsum_eq_tsum_sum_piAntidiag`, `ENNReal.tsum_pow_eq_tsum_sum_piAntidiag`: the
  Cauchy product of finitely many series, and the power of a single series, grouped by the total
  degree `n = ∑ i, m i` of the multi-indices `m`.
* `ENNReal.multipliable_const`, `ENNReal.monotone_tprod_const`,
  `ENNReal.tprod_const_eq_zero_of_lt_one`: products of a constant factor.
* `TauCeti.sum_Icc_tsum_add_mul_le`: the residue-class sums of `f : ℤ → ℝ≥0∞` modulo `M` over the
  representatives in `[a, a + M]` add up to at most `2 ∑' n, f n`.
* `TauCeti.tsum_edist_rpow_eq_top_of_not_bddAbove`: `∑' i, edist (f i) (g i) ^ p = ∞` for `0 ≤ p`
  when `f` is not bounded above and `g` is.

## Provenance

The four fibre-cardinality upper bounds above, `ENNReal.tsum_le_tsum_mul_encard` to
`ENNReal.tsum_le_tsum_mul_sq_of_inj_mem_prod`, are adapted from `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC), `src/New/Spanning/RemainingTerms/Count.lean`: `New.Filling.tsum_le_tsum_mul_of_encard_le`
and the pair-over-lattice counting step of `New.Filling.sum_pairDiscriminant_inv_le_tsum`,
generalized to arbitrary universes, inequality weight bounds `v i ≤ w y`, and variable fibre
bounds `c : Y → ℝ≥0∞`.
`ENNReal.tsum_le_mul_tsum_of_pairwise_disjoint` is adapted from
`New.Filling.tsum_le_of_pair_blocks` in `src/New/Spanning/RemainingTerms/Sum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from `grh-lean`.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

/-- Applying `ENNReal.toReal` termwise preserves a series with finite sum. -/
theorem HasSum.toReal {ι : Type*} {f : ι → ℝ≥0∞} {s : ℝ≥0∞}
    (h : HasSum f s) (hs : s ≠ ∞) : HasSum (fun i ↦ (f i).toReal) s.toReal := by
  have hfin : ∑' i, f i ≠ ∞ := by rwa [h.tsum_eq]
  simpa only [← ENNReal.tsum_toReal_eq (_root_.ne_top_of_tsum_ne_top hfin), h.tsum_eq]
    using ENNReal.hasSum_toReal hfin

/-- A family of nonnegative reals whose `ℝ≥0∞` sum `∑' x, ofReal (g x)` is at most `ofReal B`,
with `B ≥ 0`, is summable with sum at most `B`. -/
theorem ENNReal.summable_and_tsum_le_of_tsum_ofReal_le {α : Type*} {g : α → ℝ}
    (hg : ∀ x, 0 ≤ g x) {B : ℝ} (hB : 0 ≤ B) (h : ∑' x, ENNReal.ofReal (g x) ≤ ENNReal.ofReal B) :
    Summable g ∧ ∑' x, g x ≤ B := by
  have hs :=
    CompleteLattice.summable.hasSum.toReal (_root_.ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  simp only [ENNReal.toReal_ofReal (hg _)] at hs
  exact ⟨hs.summable, hs.tsum_eq ▸ ENNReal.toReal_le_of_le_ofReal hB h⟩

/-- A family of nonnegative reals has finite `ℝ≥0∞` sum `∑' x, ofReal (g x)` exactly when it is
summable. -/
theorem ENNReal.tsum_ofReal_ne_top_iff {α : Type*} {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑' x, ENNReal.ofReal (g x) ≠ ∞ ↔ Summable g := by
  refine ⟨fun h ↦ ?_, Summable.tsum_ofReal_ne_top⟩
  simpa only [ENNReal.toReal_ofReal (hg _)] using ENNReal.summable_toReal h

/-- Every tail of a divergent series of finite nonnegative terms has a nonzero term. -/
theorem ENNReal.exists_ge_ne_zero_of_tsum_eq_top (f : ℕ → ℝ≥0∞)
    (hf : ∀ i, f i ≠ ∞)
    (hs : ∑' i, f i = ∞) (m : ℕ) : ∃ i ≥ m, f i ≠ 0 := by
  by_contra! hzero
  have h : (∑' i, f i) = ∑ i ∈ Finset.range m, f i :=
    tsum_eq_sum (fun i hi ↦ hzero i (by simpa using hi))
  exact (ENNReal.sum_ne_top.mpr (fun i _ ↦ hf i)) (h.symm.trans hs)

/-- The sum of the two truncated differences `f i - g i` and `g i - f i` over all `i` is finite
when `f` and `g` have finite sums. -/
@[simp]
theorem ENNReal.tsum_sub_add_sub_ne_top {ι : Type*} {f g : ι → ℝ≥0∞} (hf : ∑' i, f i ≠ ∞)
    (hg : ∑' i, g i ≠ ∞) : ∑' i, (f i - g i + (g i - f i)) ≠ ∞ := by
  rw [_root_.tsum_add]
  exact ENNReal.add_ne_top.2
    ⟨ne_top_of_le_ne_top hf (_root_.tsum_le_tsum fun _ ↦ tsub_le_self),
      ne_top_of_le_ne_top hg (_root_.tsum_le_tsum fun _ ↦ tsub_le_self)⟩

/-- For families of finite terms, the sum in `ℝ≥0∞` of the two truncated differences
`f i - g i` and `g i - f i`, read in `ℝ`, is the `ℓ¹` distance
`∑' i, |(f i).toReal - (g i).toReal|`. Both sides vanish when the sum is infinite. -/
theorem ENNReal.toReal_tsum_sub_add_sub {ι : Type*} {f g : ι → ℝ≥0∞} (hf : ∀ i, f i ≠ ∞)
    (hg : ∀ i, g i ≠ ∞) :
    (∑' i, (f i - g i + (g i - f i))).toReal = ∑' i, |(f i).toReal - (g i).toReal| := by
  rw [ENNReal.tsum_toReal_eq fun i ↦
    ENNReal.add_ne_top.2 ⟨ENNReal.sub_ne_top (hf i), ENNReal.sub_ne_top (hg i)⟩]
  exact tsum_congr fun i ↦ ENNReal.toReal_sub_add_sub_eq_abs (hf i) (hg i)

/-- A family of finite extended nonnegative reals has finite sum if, outside a finite set of
indices, it is bounded by a family with finite sum. -/
theorem Filter.EventuallyLE.ennreal_tsum_lt_top {ι : Type*} {f b : ι → ℝ≥0∞}
    (h : f ≤ᶠ[cofinite] b) (hf : ∀ i, f i ≠ ∞) (hb : (∑' i, b i) < ∞) :
    (∑' i, f i) < ∞ := by
  -- Apply the real comparison test `Summable.of_norm_bounded_eventually` to the `toReal` terms.
  have hs : Summable fun i ↦ (f i).toReal :=
    (ENNReal.summable_toReal hb.ne).of_norm_bounded_eventually <| h.mono fun i hi ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (_root_.ne_top_of_tsum_ne_top hb.ne i) hi
  simpa only [ENNReal.ofReal_toReal (hf _)] using hs.tsum_ofReal_lt_top

/-- **Dominated convergence for `ℝ≥0∞`-valued sums over a varying set.** If each index is eventually
in `S u` exactly when it is in `S₀`, and `S u` is eventually contained in a set on which `φ` has a
finite sum, then the sums of `φ` over `S u` tend to its sum over `S₀`. -/
theorem ENNReal.tendsto_tsum_subtype_of_ne_top {α ι : Type*} {l : Filter α} {S : α → Set ι}
    {S₀ B : Set ι} {φ : ι → ℝ≥0∞} (hφ : ∑' s : B, φ s ≠ ∞)
    (hS : ∀ s, ∀ᶠ u in l, s ∈ S u ↔ s ∈ S₀) (hB : ∀ᶠ u in l, S u ⊆ B) :
    Tendsto (fun u ↦ ∑' s : S u, φ s) l (𝓝 (∑' s : S₀, φ s)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hS₀ : S₀ ⊆ B := fun s hs ↦ by
    obtain ⟨u, hu, huB⟩ := ((hS s).and hB).exists
    exact huB (hu.2 hs)
  have key {A : Set ι} (hA : A ⊆ B) :
      ENNReal.ofReal (∑' s : A, (φ s).toReal) = ∑' s : A, φ s := by
    have hA' : ∑' s : A, φ s ≠ ∞ := ne_top_of_le_ne_top hφ (tsum_mono_subtype φ hA)
    rw [← ENNReal.tsum_toReal_eq (_root_.ne_top_of_tsum_ne_top hA'), ENNReal.ofReal_toReal hA']
  rw [← key hS₀]
  refine Tendsto.congr' (hB.mono fun u hu ↦ key hu) (ENNReal.tendsto_ofReal ?_)
  exact (ENNReal.summable_toReal hφ).tendsto_tsum_subtype (φ := fun s ↦ (φ s).toReal) hS hB

open Set in
/-- For a finite sum over the integers, the product of the masses on the two sides of a
cut tends to zero as the cut goes to either end of the line. -/
theorem ENNReal.tendsto_tsum_Ici_mul_tsum_Iio {f : ℤ → ℝ≥0∞} (hf : ∑' i, f i ≠ ∞) :
    Tendsto (fun k : ℤ ↦ (∑' i : Ici k, f i) * ∑' j : Iio k, f j) cofinite (𝓝 0) := by
  have hu : ∑' i : (univ : Set ℤ), f i ≠ ∞ := by rwa [tsum_univ]
  have hlim {l : Filter ℤ} (S : ℤ → Set ℤ) (S₀ : Set ℤ) (h : ∀ i, ∀ᶠ k in l, i ∈ S k ↔ i ∈ S₀) :
      Tendsto (fun k ↦ ∑' i : S k, f i) l (𝓝 (∑' i : S₀, f i)) :=
    ENNReal.tendsto_tsum_subtype_of_ne_top hu h (Eventually.of_forall fun _ ↦ subset_univ _)
  rw [Int.cofinite_eq, tendsto_sup]
  constructor
  · have h₁ := hlim (l := atBot) Ici univ fun i ↦
      (eventually_le_atBot i).mono fun k hk ↦ by simpa using hk
    have h₂ := hlim (l := atBot) Iio ∅ fun i ↦
      (eventually_le_atBot i).mono fun k hk ↦ by simpa using hk
    simpa only [tsum_empty, mul_zero] using ENNReal.Tendsto.mul h₁ (.inr (by simp)) h₂ (.inr hu)
  · have h₁ := hlim (l := atTop) Ici ∅ fun i ↦
      (eventually_gt_atTop i).mono fun k hk ↦ by simpa using hk
    have h₂ := hlim (l := atTop) Iio univ fun i ↦
      (eventually_gt_atTop i).mono fun k hk ↦ by simpa using hk
    simpa only [tsum_empty, zero_mul] using ENNReal.Tendsto.mul h₁ (.inr hu) h₂ (.inr (by simp))

/-- The sum of a family of natural numbers in `ℝ≥0∞` is a natural number if it is finite. -/
theorem ENNReal.exists_tsum_eq_natCast {ι : Type*} {a : ι → ℝ≥0∞} (ha : ∀ i, ∃ n : ℕ, a i = n)
    (hfin : ∑' i, a i ≠ ∞) : ∃ n : ℕ, ∑' i, a i = n := by
  choose n hn using ha
  -- Only finitely many terms are at least one, and the others vanish.
  have hs := ENNReal.finite_const_le_of_tsum_ne_top hfin one_ne_zero
  refine ⟨∑ i ∈ hs.toFinset, n i, ?_⟩
  rw [tsum_eq_sum (s := hs.toFinset) fun i hi ↦ ?_, Nat.cast_sum]
  · exact Finset.sum_congr rfl fun i _ ↦ hn i
  · have hi' : a i < 1 := by simpa using hi
    rw [hn, Nat.cast_lt_one] at hi'
    rw [hn, hi', Nat.cast_zero]

/-- Summing the indicator of a set with value one counts its elements. -/
theorem ENNReal.tsum_indicator_one {β : Type*} (s : Set β) :
    ∑' b, s.indicator (fun _ => (1 : ℝ≥0∞)) b = s.encard := by
  rw [← ENNReal.tsum_set_one, tsum_subtype _ fun _ => (1 : ℝ≥0∞)]

/-- If `f j = g j / r` away from `i`, the sum of `f` away from `i` is the corresponding
sum of `g` divided by `r`. This holds also for `r = 0` and `r = ∞`. -/
theorem ENNReal.tsum_ite_eq_div {ι : Type*} [DecidableEq ι] {f : ι → ℝ≥0∞}
    (i : ι) (g : ι → ℝ≥0∞) (r : ℝ≥0∞)
    (h : ∀ j, j ≠ i → f j = g j / r) :
    (∑' j, if j = i then 0 else f j) = (∑' j, if j = i then 0 else g j) / r := by
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun j ↦ ?_
  split_ifs with hj
  · rw [zero_mul]
  · rw [h j hj, div_eq_mul_inv]

/-- A nonnegative extended real is at most `1 + ∑ₖ 2^k 1{2^k < y}`, with equality when `y` is a
power of two. -/
theorem ENNReal.le_one_add_tsum_pow_indicator (y : ℝ≥0∞) :
    y ≤ 1 + ∑' k : ℕ, if (2 : ℝ≥0∞) ^ k < y then 2 ^ k else 0 := by
  set t : ℕ → ℝ≥0∞ := fun k ↦ if 2 ^ k < y then 2 ^ k else 0
  by_contra! hy
  -- Each partial sum `1 + ∑ k < n, t k` is at most the full series, which is below `y`.
  have hpart (n : ℕ) : 1 + ∑ k ∈ Finset.range n, t k ≤ 1 + ∑' k, t k := by
    gcongr; exact sum_le_tsum _
  -- By induction `2 ^ n ≤ 1 + ∑ k < n, t k`: then `2 ^ n < y`, so `t n = 2 ^ n`.
  have hpow (n : ℕ) : (2 : ℝ≥0∞) ^ n ≤ 1 + ∑ k ∈ Finset.range n, t k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have htn : t n = 2 ^ n := by simp [t, (ih.trans (hpart n)).trans_lt hy]
      rw [Finset.sum_range_succ, ← add_assoc, htn, pow_succ, mul_two]
      gcongr
  -- So the finite series dominates every `2 ^ n`, which is absurd.
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hy.ne_top
  have : (n : ℝ≥0∞) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  exact (hn.trans this).not_ge ((hpow n).trans (hpart n))

/-- **Discrete layer cake bound.** For any step `a ≠ 0`, a nonnegative extended real `y` is at
most `a` times the number of natural `j` with `j a < y`, that is `y ≤ ∑ⱼ a 1{j a < y}`. -/
theorem ENNReal.le_tsum_ite_natCast_mul_lt {a : ℝ≥0∞} (ha : a ≠ 0) (y : ℝ≥0∞) :
    y ≤ ∑' j : ℕ, if (j : ℝ≥0∞) * a < y then a else 0 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact zero_le
  rcases eq_or_ne a ∞ with rfl | ha'
  · -- For an infinite step, the term `j = 0` is already infinite.
    calc y ≤ ∞ := le_top
      _ = if ((0 : ℕ) : ℝ≥0∞) * ∞ < y then ∞ else 0 := by simp [pos_iff_ne_zero.2 hy0]
      _ ≤ _ := le_tsum (fun j : ℕ ↦ if (j : ℝ≥0∞) * ∞ < y then ∞ else 0) 0
  lift a to ℝ≥0 using ha'
  have ha₀ : 0 < a := pos_iff_ne_zero.2 (ENNReal.coe_ne_zero.1 ha)
  rcases eq_or_ne y ∞ with rfl | hy
  · have hterm : ∀ j : ℕ, (if (j : ℝ≥0∞) * a < ∞ then (a : ℝ≥0∞) else 0) = a :=
      fun j ↦ ite_eq_left (by simp [ENNReal.mul_lt_top])
    simp only [hterm, ENNReal.tsum_const_eq_top_of_ne_zero ha, le_top]
  · -- Count the levels `j < ⌈y / a⌉₊`; each is strictly below `y`.
    set z : ℝ≥0 := y.toNNReal / a
    have hyz : y = ((z * a : ℝ≥0) : ℝ≥0∞) := by
      rw [div_mul_cancel₀ _ ha₀.ne', ENNReal.coe_toNNReal hy]
    have hmem : ∀ j ∈ Finset.range ⌈z⌉₊,
        (if (j : ℝ≥0∞) * a < y then (a : ℝ≥0∞) else 0) = a := by
      intro j hj
      refine ite_eq_left ?_
      have hjz : (j : ℝ≥0) < z := Nat.lt_ceil.1 (Finset.mem_range.1 hj)
      rw [hyz]
      exact_mod_cast mul_lt_mul_of_pos_right hjz ha₀
    calc y = ((z * a : ℝ≥0) : ℝ≥0∞) := hyz
      _ ≤ ((⌈z⌉₊ * a : ℝ≥0) : ℝ≥0∞) := by
          gcongr
          exact Nat.le_ceil z
      _ = ∑ j ∈ Finset.range ⌈z⌉₊, if (j : ℝ≥0∞) * a < y then (a : ℝ≥0∞) else 0 := by
          rw [Finset.sum_congr rfl hmem]
          simp
      _ ≤ _ := sum_le_tsum _

/-- The `p`-th power of `t` is at most `1 + Nᵖ ∑ₖ Nᵏᵖ 1_{Nᵏ < t}`: on `Nᵏ < t ≤ N^{k+1}` the `k`-th
term alone dominates. -/
theorem ENNReal.rpow_le_one_add_mul_tsum_indicator {N : ℝ≥0∞} {p : ℝ} (hp : 0 < p) (hN : 1 < N)
    (t : ℝ≥0∞) :
    t ^ p ≤ 1 + N ^ p * ∑' k : ℕ, {s : ℝ≥0∞ | N ^ k < s}.indicator (fun _ => (N ^ p) ^ k) t := by
  rcases le_or_gt t 1 with ht1 | ht1
  · exact (ENNReal.rpow_le_one ht1 hp.le).trans le_self_add
  rcases eq_or_ne N ⊤ with rfl | hNt
  · -- The weight `Nᵖ` is infinite and the term `k = 0` is switched on.
    rw [ENNReal.top_rpow_of_pos hp]
    have h0 : 1 ≤ ∑' k : ℕ, {s : ℝ≥0∞ | ⊤ ^ k < s}.indicator (fun _ => (⊤ : ℝ≥0∞) ^ k) t :=
      (by simp [ht1] : (1 : ℝ≥0∞) = _).le.trans (le_tsum _ 0)
    rw [ENNReal.top_mul (zero_lt_one.trans_le h0).ne', add_top]
    exact le_top
  have hM : 1 ≤ N ^ p := ENNReal.one_le_rpow hN.le hp
  rcases eq_or_ne t ⊤ with rfl | htop
  · -- Every term is switched on, and the weights are at least `1`.
    have hsum : ∑' k : ℕ, {s : ℝ≥0∞ | N ^ k < s}.indicator (fun _ => (N ^ p) ^ k) ⊤ = ⊤ := by
      refine top_le_iff.1 ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.le.trans
        (tsum_le_tsum fun k => ?_))
      rw [Set.indicator_of_mem (show N ^ k < ⊤ from ENNReal.pow_lt_top hNt.lt_top)]
      exact one_le_pow₀ hM
    rw [hsum, ENNReal.mul_top (zero_lt_one.trans_le hM).ne', add_top]
    exact le_top
  obtain ⟨k, hlt, hle⟩ := ENNReal.exists_pow_lt_le_pow_succ hN ht1 htop
  calc t ^ p ≤ (N ^ (k + 1)) ^ p := ENNReal.rpow_le_rpow hle hp.le
    _ = N ^ p * (N ^ p) ^ k := by
      rw [ENNReal.pow_rpow_comm, pow_succ']
    _ ≤ N ^ p * ∑' j : ℕ, {s : ℝ≥0∞ | N ^ j < s}.indicator (fun _ => (N ^ p) ^ j) t := by
      gcongr
      exact (Set.indicator_of_mem (show t ∈ {s : ℝ≥0∞ | N ^ k < s} from hlt) _).symm.le.trans
        (le_tsum (fun j => {s : ℝ≥0∞ | N ^ j < s}.indicator (fun _ => (N ^ p) ^ j) t) k)
    _ ≤ _ := le_add_self

/-- For `N > 1` and `p > 0`, the sum of `Nᵏᵖ 1_{Nᵏ < t}` over all integers `k` is at most
`(1 - N⁻ᵖ)⁻¹ tᵖ`. -/
theorem ENNReal.tsum_zpow_indicator_le_mul_rpow {N : ℝ≥0∞} {p : ℝ} (hp : 0 < p) (hN : 1 < N)
    (t : ℝ≥0∞) :
    ∑' k : ℤ, {s : ℝ≥0∞ | N ^ k < s}.indicator (fun _ => (N ^ p) ^ k) t ≤
      (1 - (N ^ p)⁻¹)⁻¹ * t ^ p := by
  rcases eq_or_ne N ⊤ with rfl | hNt
  · -- Only `k = 0` contributes: the level is infinite for `k > 0`, the weight is `0` for `k < 0`.
    have h0 (k : ℤ) (hk : k ≠ 0) :
        {s : ℝ≥0∞ | ⊤ ^ k < s}.indicator (fun _ => (⊤ : ℝ≥0∞) ^ k) t = 0 := by
      rcases lt_or_gt_of_ne hk with h | h
      · simp [Set.indicator_apply, ENNReal.top_zpow_def, hk, not_lt.2 h.le]
      · simp [ENNReal.top_zpow_def, hk, h]
    rw [ENNReal.top_rpow_of_pos hp, tsum_eq_single 0 h0]
    simp only [zpow_zero, ENNReal.inv_top, tsub_zero, inv_one, one_mul, Set.indicator_apply,
      Set.mem_ofPred_eq]
    split_ifs with ht
    · exact ENNReal.one_le_rpow ht.le hp
    · exact zero_le
  have hpow (m : ℤ) : (N ^ p) ^ m = (N ^ m) ^ p := by
    rw [← ENNReal.rpow_mul_intCast, mul_comm, ENNReal.rpow_intCast_mul]
  set M := N ^ p
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le (ENNReal.one_le_rpow hN.le hp)).ne'
  have hMt : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le hNt
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rcases eq_or_ne t ⊤ with rfl | htop
  · rw [ENNReal.top_rpow_of_pos hp, ENNReal.mul_top (ENNReal.inv_ne_zero.2
      (ENNReal.sub_ne_top ENNReal.one_ne_top))]
    exact le_top
  obtain ⟨m, hm, htm⟩ := ENNReal.exists_mem_Ioc_zpow ht0 htop hN
  -- Exactly the terms with `k ≤ m` are switched on; number them as `m - n` with `n ∈ ℕ`.
  have hinj : Function.Injective fun n : ℕ => m - (n : ℤ) := fun a b h => by simpa using h
  have hsupp : (Function.support fun k : ℤ =>
      {s : ℝ≥0∞ | N ^ k < s}.indicator (fun _ => M ^ k) t) ⊆
        Set.range fun n : ℕ => m - (n : ℤ) := by
    intro k hk
    have hkm : k ≤ m := by
      by_contra! h
      exact Function.mem_support.1 hk (Set.indicator_of_notMem
        (not_lt.2 (htm.trans (ENNReal.zpow_le_of_le hN.le (Int.add_one_le_iff.2 h)))) _)
    exact ⟨(m - k).toNat, by dsimp only; omega⟩
  calc ∑' k : ℤ, {s : ℝ≥0∞ | N ^ k < s}.indicator (fun _ => M ^ k) t
      = ∑' n : ℕ, {s : ℝ≥0∞ | N ^ (m - (n : ℤ)) < s}.indicator (fun _ => M ^ (m - (n : ℤ))) t :=
        (hinj.tsum_eq hsupp).symm
    _ = ∑' n : ℕ, M ^ m * M⁻¹ ^ n := tsum_congr fun n => by
        rw [Set.indicator_of_mem (show t ∈ {s : ℝ≥0∞ | N ^ (m - (n : ℤ)) < s} from
          (ENNReal.zpow_le_of_le hN.le (by omega)).trans_lt hm), ENNReal.zpow_sub hM0 hMt,
          zpow_natCast, ENNReal.inv_pow]
    _ = (1 - M⁻¹)⁻¹ * (N ^ m) ^ p := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hpow, mul_comm]
    _ ≤ (1 - M⁻¹)⁻¹ * t ^ p := mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hm.le hp.le)

/-- `∑ₖ Nᵏᵖ 1_{Nᵏ < t}`, for `k ∈ ℕ`, is at most `(1 - N⁻ᵖ)⁻¹ tᵖ`. -/
theorem ENNReal.tsum_indicator_le_mul_rpow {N : ℝ≥0∞} {p : ℝ} (hp : 0 < p) (hN : 1 < N)
    (t : ℝ≥0∞) :
    ∑' k : ℕ, {s : ℝ≥0∞ | N ^ k < s}.indicator (fun _ => (N ^ p) ^ k) t ≤
      (1 - (N ^ p)⁻¹)⁻¹ * t ^ p := by
  have h := (tsum_comp_le_tsum_of_injective (Nat.cast_injective (R := ℤ)) fun k =>
    {s : ℝ≥0∞ | N ^ k < s}.indicator (fun _ => (N ^ p) ^ k) t).trans
      (ENNReal.tsum_zpow_indicator_le_mul_rpow hp hN t)
  simpa only [zpow_natCast] using h

/-- A reflected finite geometric sum is at most the full geometric series:
`∑_{j ≤ m} a ^ (m - j) ≤ (1 - a)⁻¹`. -/
theorem ENNReal.sum_range_pow_sub_le_inv_one_sub (a : ℝ≥0∞) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), a ^ (m - j) ≤ (1 - a)⁻¹ := by
  rw [← ENNReal.tsum_geometric]
  have hreflect := Finset.sum_range_reflect (fun j ↦ a ^ j) (m + 1)
  simp only [add_tsub_cancel_right] at hreflect
  rw [hreflect]
  exact sum_le_tsum _

/-- The binomial expansion of `(1 + s) ^ a` in the falling factorials of `a`:
`(1 + s) ^ a = ∑ₖ a (a - 1) ⋯ (a - k + 1) sᵏ / k!`, where the terms with `k > a` vanish. For a
random count `a`, integrating this writes the moment `𝔼 (1 + s) ^ a` as the series of the factorial
moments of `a` weighted by `sᵏ / k!`. -/
theorem ENNReal.one_add_pow_eq_tsum_descFactorial (s : ℝ≥0∞) (a : ℕ) :
    (1 + s) ^ a = ∑' k, (a.descFactorial k : ℝ≥0∞) * (s ^ k / k.factorial) := by
  rw [tsum_eq_sum (s := Finset.range (a + 1)) fun k hk ↦ ?_, add_comm, add_pow]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, one_pow, mul_one,
      mul_right_comm, ENNReal.mul_div_cancel (by simp [Nat.factorial_ne_zero]) (by simp)]
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by simpa using hk), Nat.cast_zero, zero_mul]

private theorem ENNReal.prod_tsum_fin :
    ∀ {m : ℕ} {κ : Fin m → Type*} (f : ∀ i, κ i → ℝ≥0∞),
      ∏ i, ∑' y : κ i, f i y = ∑' x : ∀ i, κ i, ∏ i, f i (x i)
  | 0, _, f => by simp
  | m + 1, κ, f => by
    rw [← (Fin.consEquiv κ).tsum_eq]
    simp_rw [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_prod' (f := fun p : κ 0 × (∀ i : Fin m, κ i.succ) ↦
      f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i))]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ← ENNReal.prod_tsum_fin fun i ↦ f i.succ]

/-- A finite product of infinite sums in `ℝ≥0∞` equals the infinite sum over the dependent
product type of the products of terms. -/
theorem ENNReal.prod_tsum {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (f : ∀ i, κ i → ℝ≥0∞) :
    ∏ i, ∑' y : κ i, f i y = ∑' x : ∀ i, κ i, ∏ i, f i (x i) := by
  -- Reindex `ι` by `Fin (Fintype.card ι)` in the product and, via `Equiv.piCongrLeft`, in the
  -- tuples.
  let e := (Fintype.equivFin ι).symm
  rw [← e.prod_comp, ENNReal.prod_tsum_fin, ← (Equiv.piCongrLeft κ e).tsum_eq]
  exact tsum_congr fun x ↦ Fintype.prod_equiv e _ _ fun j ↦ by rw [Equiv.piCongrLeft_apply_apply]

/-- The sum over `x ∈ ℤ^ι` of `∏ i, q⁻¹ ^ |x i|`, a product of two-sided geometric series, is finite
for `q > 1`. -/
theorem ENNReal.tsum_prod_inv_pow_natAbs_lt_top {ι : Type*} [Fintype ι] {q : ℝ≥0∞} (hq : 1 < q) :
    ∑' x : ι → ℤ, ∏ i, q⁻¹ ^ (x i).natAbs < ∞ := by
  have h : ∑' k : ℤ, q⁻¹ ^ k.natAbs < ∞ :=
    lt_of_le_of_lt (le_of_add_le_left (tsum_nat_add_neg CompleteLattice.summable).ge)
      (by simp [tsum_add, hq])
  rw [← ENNReal.prod_tsum fun (_ : ι) (k : ℤ) ↦ q⁻¹ ^ k.natAbs]
  exact ENNReal.prod_lt_top fun _ _ ↦ h

/-- **Products of sums over almost trivial families.** Let `w v : X v → ℝ≥0∞` be weights with
`w v (x₀ v) = 1` for every index `v`. Then the sum, over the families `p` that differ from `x₀`
at only finitely many indices, of `∏ᶠ v, w v (p v)` is the supremum, over the finite sets `S` of
indices, of `∏ v ∈ S, ∑' x, w v x`: the infinite product of the sums `∑' x, w v x`, each at
least `1`, read as the supremum of its finite partial products. -/
theorem ENNReal.tsum_finprod_eq_iSup_prod_tsum {V : Type*} {X : V → Type*} (x₀ : ∀ v, X v)
    (w : ∀ v, X v → ℝ≥0∞) (hw : ∀ v, w v (x₀ v) = 1) :
    ∑' p : {p : ∀ v, X v // {v | p v ≠ x₀ v}.Finite}, ∏ᶠ v, w v (p.val v) =
      ⨆ S : Finset V, ∏ v ∈ S, ∑' x, w v x := by
  classical
  -- `ext S q` extends a family `q` over `S` by `x₀` outside `S`.
  let ext (S : Finset V) (q : ∀ v : S, X v) : {p : ∀ v, X v // {v | p v ≠ x₀ v}.Finite} :=
    ⟨fun v ↦ if h : v ∈ S then q ⟨v, h⟩ else x₀ v,
      S.finite_toSet.subset fun v hv ↦ by_contra fun h ↦ hv (dite_eq_right h)⟩
  have h_off (S : Finset V) (q : ∀ v : S, X v) {v : V} (hv : v ∉ S) : (ext S q).val v = x₀ v :=
    dite_eq_right hv
  have h_inj (S : Finset V) : Function.Injective (ext S) := fun q₁ q₂ h ↦ funext fun v ↦ by
    simpa only [ext, dite_eq_left v.property] using congr_fun (congrArg Subtype.val h) v.val
  have h_ext (S : Finset V) (q : ∀ v : S, X v) :
      ∏ᶠ v, w v ((ext S q).val v) = ∏ v : S, w v (q v) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) fun v hv ↦ by_contra fun h ↦
      hv ((congrArg (w v) (h_off S q h)).trans (hw v)), ← Finset.prod_coe_sort]
    simp only [ext, dite_eq_left (Subtype.prop _)]
  have h_prod (S : Finset V) :
      ∏ v ∈ S, ∑' x, w v x = ∑' q : ∀ v : S, X v, ∏ᶠ v, w v ((ext S q).val v) := by
    rw [← Finset.prod_coe_sort, ENNReal.prod_tsum]
    exact tsum_congr fun q ↦ (h_ext S q).symm
  refine le_antisymm (tsum_eq_iSup_sum.trans_le (iSup_le fun T ↦ ?_)) (iSup_le fun S ↦ ?_)
  · -- Every family in `T` is the extension of its restriction to the union `S` of the sets
    -- where the families of `T` differ from `x₀`.
    let S := T.biUnion fun p ↦ p.property.toFinset
    have h_range (p) (hp : p ∈ T) : p ∈ Set.range (ext S) := by
      refine ⟨fun v ↦ p.val v, Subtype.ext (funext fun v ↦ ?_)⟩
      by_cases hv : v ∈ S
      · simp only [ext, dite_eq_left hv]
      · refine (h_off S (fun v ↦ p.val v) hv).trans ?_
        by_contra h
        exact hv (Finset.mem_biUnion.2 ⟨p, hp, by simpa using Ne.symm h⟩)
    rw [← Finset.sum_preimage (ext S) T (h_inj S).injOn _ fun p hp h ↦ absurd (h_range p hp) h]
    exact (sum_le_tsum _).trans ((h_prod S).ge.trans (le_iSup_of_le S le_rfl))
  · rw [h_prod]
    exact tsum_comp_le_tsum_of_injective (h_inj S) fun p ↦ ∏ᶠ v, w v (p.val v)

/-- Regrouping a fiber-constant extended nonnegative series over `A : Set α` by the extended
cardinality of each fiber `{x ∈ A | f x = j}`. -/
theorem ENNReal.tsum_encard_sep_eq_mul {α β : Type*} (A : Set α) (f : α → β)
    (w : β → ℝ≥0∞) :
    ∑' j : β, ({x ∈ A | f x = j}.encard : ℝ≥0∞) * w j = ∑' x : A, w (f x.val) := by
  rw [← tsum_fiberwise (fun x : A ↦ w (f x.val)) (fun x : A ↦ f x.val)]
  refine tsum_congr fun j ↦ ?_
  have hconst : ∀ x : (fun x : A ↦ f x.val) ⁻¹' {j}, w (f x.val.val) = w j :=
    fun x ↦ congrArg w (Set.mem_singleton_iff.mp (Set.mem_preimage.mp x.property))
  have heq : (∑' _ : (fun x : A ↦ f x.val) ⁻¹' {j}, w j) =
      ∑' _ : {x ∈ A | f x = j}, w j :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ A) fun x ↦ f x = j).tsum_eq fun _ ↦ w j
  rw [tsum_congr hconst, heq, ENNReal.tsum_set_const]

namespace ENNReal

variable {I Y : Type*} {v : I → ℝ≥0∞} {w : Y → ℝ≥0∞}

/-- **Fibre-cardinality bound along a map.** If `v i ≤ w (f i)` for every `i : I`, then
`∑' i, v i ≤ ∑' y, w y * (f ⁻¹' {y}).encard`. -/
theorem tsum_le_tsum_mul_encard (f : I → Y) (hvw : ∀ i : I, v i ≤ w (f i)) :
    ∑' i : I, v i ≤ ∑' y : Y, w y * ((f ⁻¹' {y}).encard : ℝ≥0∞) := by
  refine (tsum_le_tsum hvw).trans_eq ?_
  rw [← tsum_univ (f := fun i ↦ w (f i))]
  simpa only [Set.mem_univ, true_and, mul_comm, Set.preimage, Set.mem_singleton_iff] using
    (ENNReal.tsum_encard_sep_eq_mul (Set.univ : Set I) f w).symm

/-- If `v i ≤ w (f i)` for every `i` and each fibre `f ⁻¹' {y}` has cardinality at most `c y`, then
`∑' i, v i ≤ ∑' y, w y * c y`. -/
theorem tsum_le_tsum_mul_of_map_encard_le (f : I → Y) {c : Y → ℝ≥0∞}
    (hvw : ∀ i : I, v i ≤ w (f i)) (hc : ∀ y : Y, ((f ⁻¹' {y}).encard : ℝ≥0∞) ≤ c y) :
    ∑' i : I, v i ≤ ∑' y : Y, w y * c y :=
  (tsum_le_tsum_mul_encard f hvw).trans <|
    tsum_le_tsum fun y ↦ mul_le_mul' le_rfl (hc y)

/-- **Relation-covering fibre bound.** If every `i : I` is related by `R` to some `y : Y` with
`v i ≤ w y`, and at most `c y` indices are related to each `y`, then
`∑' i, v i ≤ ∑' y, w y * c y`. -/
theorem tsum_le_tsum_mul_of_rel_encard_le (R : I → Y → Prop) {c : Y → ℝ≥0∞}
    (h_cover : ∀ i : I, ∃ y : Y, R i y ∧ v i ≤ w y)
    (h_fibre : ∀ y : Y, ({i : I | R i y}.encard : ℝ≥0∞) ≤ c y) :
    ∑' i : I, v i ≤ ∑' y : Y, w y * c y := by
  choose f hf hvw using h_cover
  refine tsum_le_tsum_mul_of_map_encard_le f hvw fun y ↦ ?_
  have hsub : f ⁻¹' {y} ⊆ {i : I | R i y} := fun i hi ↦
    (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hi)) ▸ hf i
  exact (ENat.toENNReal_mono (Set.encard_le_encard hsub)).trans (h_fibre y)

/-- **Pair-over-set counting bound.** If `ι : I → P × P` is injective, every `i : I` has some
`y : Y` with `ι i ∈ S y ×ˢ S y` and `v i ≤ w y`, and `(S y).encard ≤ c y` for every `y`, then
`∑' i, v i ≤ ∑' y, w y * (c y) ^ 2`. -/
theorem tsum_le_tsum_mul_sq_of_inj_mem_prod {P : Type*} {ι : I → P × P}
    (hι : Function.Injective ι) (S : Y → Set P) {c : Y → ℝ≥0∞}
    (h_cover : ∀ i : I, ∃ y : Y, ι i ∈ S y ×ˢ S y ∧ v i ≤ w y)
    (h_card : ∀ y : Y, ((S y).encard : ℝ≥0∞) ≤ c y) :
    ∑' i : I, v i ≤ ∑' y : Y, w y * (c y) ^ 2 := by
  refine tsum_le_tsum_mul_of_rel_encard_le (fun i y ↦ ι i ∈ S y ×ˢ S y) h_cover fun y ↦ ?_
  calc
    ({i : I | ι i ∈ S y ×ˢ S y}.encard : ℝ≥0∞) ≤ ((S y ×ˢ S y).encard : ℝ≥0∞) := by
      exact ENat.toENNReal_mono
        (Set.encard_le_encard_of_injOn (Set.mapsTo_preimage ι (S y ×ˢ S y)) hι.injOn)
    _ = ((S y).encard : ℝ≥0∞) * ((S y).encard : ℝ≥0∞) := by
      rw [Set.encard_prod, ENat.toENNReal_mul]
    _ ≤ c y * c y := mul_le_mul' (h_card y) (h_card y)
    _ = (c y) ^ 2 := (sq (c y)).symm

open Function in
/-- **Sums over disjoint blocks.** Let the sets `S i` be pairwise disjoint subsets of `T`. If each
`g i` is at most `k` times the sum of `w` over `S i`, then `∑' i, g i ≤ k * ∑' x : T, w x`. -/
theorem tsum_le_mul_tsum_of_pairwise_disjoint {ι β : Type*} {S : ι → Set β} {T : Set β}
    {g : ι → ℝ≥0∞} {k : ℝ≥0∞} (w : β → ℝ≥0∞) (hS : Pairwise (Disjoint on S))
    (hST : ∀ i, S i ⊆ T) (bound : ∀ i, g i ≤ k * ∑' x : S i, w x) :
    ∑' i, g i ≤ k * ∑' x : T, w x :=
  calc ∑' i, g i ≤ ∑' i, k * ∑' x : S i, w x := tsum_le_tsum bound
    _ = k * ∑' x : ⋃ i, S i, w x := by rw [ENNReal.tsum_mul_left, tsum_iUnion_eq_tsum w S hS]
    _ ≤ k * ∑' x : T, w x := by
      gcongr
      exact tsum_mono_subtype w (Set.iUnion_subset hST)

/-- **Row sums from bounds by the sets containing a pair of sites.** If `c i = 0` and, for every
`j ≠ i`, `c j` is at most the sum of `e B` over the sets `B` containing both `i` and `j`, then
`∑_j c j ≤ ∑_{B ∋ i} (|B| - 1) e B`: each set `B ∋ i` is counted once for each of its other
`|B| - 1` sites. This is how Dobrushin's row sums are bounded by oscillations of a potential. -/
theorem tsum_le_tsum_card_sub_one_mul {c : I → ℝ≥0∞} {e : Finset I → ℝ≥0∞} {i : I}
    (hi : c i = 0) (hc : ∀ j, j ≠ i → c j ≤ ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, e B) :
    ∑' j, c j ≤ ∑' B : {B : Finset I // i ∈ B}, (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * e B := by
  classical
  -- The bound on `c j` is the sum of `e B` over the sets `B ∋ i` with `j ∈ B \ {i}`.
  have hj (j : I) :
      c j ≤ ∑' B : {B : Finset I // i ∈ B}, if j ∈ (B : Finset I).erase i then e B else 0 := by
    obtain rfl | hij := eq_or_ne j i
    · rw [hi]
      exact bot_le
    refine (hc j hij).trans (le_of_eq ?_)
    calc
      _ = ∑' B, {B : Finset I | i ∈ B ∧ j ∈ B}.indicator e B :=
        tsum_subtype {B : Finset I | i ∈ B ∧ j ∈ B} e
      _ = ∑' B, {B : Finset I | i ∈ B}.indicator
          (fun B ↦ if j ∈ B.erase i then e B else 0) B := by
        refine tsum_congr fun B ↦ ?_
        by_cases hi : i ∈ B <;> by_cases hjB : j ∈ B <;> simp [hi, hjB, hij]
      _ = _ := (tsum_subtype {B : Finset I | i ∈ B}
        (fun B ↦ if j ∈ B.erase i then e B else 0)).symm
  calc ∑' j, c j
      ≤ ∑' j, ∑' B : {B : Finset I // i ∈ B}, if j ∈ (B : Finset I).erase i then e B else 0 :=
        tsum_le_tsum hj
    _ = _ := by
        rw [tsum_comm]
        refine tsum_congr fun B ↦ ?_
        rw [tsum_eq_sum (s := (B : Finset I).erase i) fun j hj ↦ ite_eq_right hj,
          Finset.sum_ite_of_true fun j hj ↦ hj, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem B.property]

/-- The total weight of sets crossing the boundary of `Λ` is bounded by the sum of the
cardinality-weighted rows over `Λ`. Each crossing set meets a row and has at least two elements.
This is the counting step in Georgii's oscillation criterion (Proposition 8.8). -/
theorem tsum_crossing_le_sum_tsum_card_sub_one_mul (w : Finset I → ℝ≥0∞) (Λ : Finset I) :
    ∑' B : {B : Finset I // ¬Disjoint B Λ ∧ ¬B ⊆ Λ}, w B ≤
      ∑ i ∈ Λ, ∑' B : {B : Finset I // i ∈ B}, (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * w B := by
  let v : Finset I → ℝ≥0∞ := fun B ↦ ((B.card - 1 : ℕ) : ℝ≥0∞) * w B
  have hsub : {B : Finset I | ¬Disjoint B Λ ∧ ¬B ⊆ Λ} ⊆ ⋃ i ∈ Λ, {B : Finset I | i ∈ B} := by
    intro B hB
    rw [Set.mem_ofPred_eq] at hB
    obtain ⟨i, hiB, hiΛ⟩ := Finset.not_disjoint_iff.1 hB.1
    exact Set.mem_biUnion hiΛ (by simpa only [Set.mem_ofPred_eq] using hiB)
  refine le_trans ?_ ((tsum_mono_subtype v hsub).trans
    (tsum_biUnion_le v Λ fun i ↦ {B : Finset I | i ∈ B}))
  refine tsum_le_tsum fun B ↦ ?_
  obtain ⟨i, hiB, hiΛ⟩ := Finset.not_disjoint_iff.1 B.property.1
  obtain ⟨j, hjB, hjΛ⟩ := Finset.not_subset.1 B.property.2
  have : 2 ≤ B.val.card := Finset.one_lt_card.2 ⟨i, hiB, j, hjB, fun h ↦ hjΛ (h ▸ hiΛ)⟩
  apply le_mul_of_one_le_left'
  exact_mod_cast (show 1 ≤ B.val.card - 1 by omega)

end ENNReal

/-- Summing the decay `a (k + 1) ≤ q (a k + b k)` against the weights `Mᵏ`, with `q M < 1`:
`∑ₖ Mᵏ aₖ ≤ (1 - q M)⁻¹ (a₀ + q M ∑ₖ Mᵏ bₖ)`. -/
theorem ENNReal.tsum_pow_mul_le_of_le_mul_add {a b : ℕ → ℝ≥0∞} {q M : ℝ≥0∞} (hθ : q * M < 1)
    (hstep : ∀ k, a (k + 1) ≤ q * (a k + b k)) :
    ∑' k, M ^ k * a k ≤ (1 - q * M)⁻¹ * (a 0 + q * M * ∑' k, M ^ k * b k) := by
  rcases eq_or_ne (a 0 + q * M * ∑' k, M ^ k * b k) ⊤ with hR | hR
  · rw [hR, ENNReal.mul_top (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))]
    exact le_top
  -- When the right side is finite, so is every term `Mᵏ aₖ`, by induction on `k`.
  have hfin : ∀ k, M ^ k * a k ≠ ⊤ := by
    intro k
    induction k with
    | zero => simpa using ne_top_of_le_ne_top hR le_self_add
    | succ k ih =>
      refine ne_top_of_le_ne_top ?_ (mul_le_mul_right (hstep k) _)
      rw [show M ^ (k + 1) * (q * (a k + b k)) = q * M * (M ^ k * a k) + q * M * (M ^ k * b k) by
        ring]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hθ.ne_top ih, ne_top_of_le_ne_top hR
        (le_add_left (mul_le_mul_right (le_tsum (fun k => M ^ k * b k) k) _))⟩
  refine ENNReal.tsum_le_of_sum_range_le fun K => ?_
  have hx : ∑ k ∈ Finset.range K, M ^ k * a k ≤ ∑ k ∈ Finset.range (K + 1), M ^ k * a k :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 K.le_succ)
  refine hx.trans ?_
  set x := ∑ k ∈ Finset.range (K + 1), M ^ k * a k
  have hxt : x ≠ ⊤ := ENNReal.sum_ne_top.2 fun k _ => hfin k
  -- Absorb `q M x` into the left side: `(1 - q M) x ≤ a₀ + q M ∑ₖ Mᵏ bₖ`.
  suffices h : x ≤ a 0 + q * M * ∑' k, M ^ k * b k + q * M * x by
    have h1 : (1 - q * M) * x ≤ a 0 + q * M * ∑' k, M ^ k * b k := by
      rw [ENNReal.sub_mul fun _ _ => hxt, one_mul]
      exact tsub_le_iff_right.2 h
    calc x = (1 - q * M)⁻¹ * ((1 - q * M) * x) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (tsub_pos_of_lt hθ).ne'
            (ENNReal.sub_ne_top ENNReal.one_ne_top), one_mul]
      _ ≤ _ := by gcongr
  have hB : ∑ k ∈ Finset.range K, M ^ k * b k ≤ ∑' k, M ^ k * b k := sum_le_tsum _
  calc ∑ k ∈ Finset.range (K + 1), M ^ k * a k
      = ∑ k ∈ Finset.range K, M ^ (k + 1) * a (k + 1) + a 0 := by
        rw [Finset.sum_range_succ', pow_zero, one_mul]
    _ ≤ ∑ k ∈ Finset.range K, q * M * (M ^ k * a k + M ^ k * b k) + a 0 :=
        add_le_add (Finset.sum_le_sum fun k _ =>
          calc M ^ (k + 1) * a (k + 1) ≤ M ^ (k + 1) * (q * (a k + b k)) := by gcongr; exact hstep k
            _ = q * M * (M ^ k * a k + M ^ k * b k) := by ring) le_rfl
    _ = q * M * ∑ k ∈ Finset.range K, M ^ k * a k +
          q * M * ∑ k ∈ Finset.range K, M ^ k * b k + a 0 := by
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ q * M * ∑ k ∈ Finset.range (K + 1), M ^ k * a k + q * M * ∑' k, M ^ k * b k + a 0 := by
        gcongr
    _ = a 0 + q * M * ∑' k, M ^ k * b k + q * M * ∑ k ∈ Finset.range (K + 1), M ^ k * a k := by
        ring

/-- **Two interleaved telescoping sums.** If `x n + u (n + 2) ≤ u n` for every `n`, then
`∑ₙ xₙ ≤ u₀ + u₁`. -/
theorem ENNReal.tsum_le_add_of_add_le {x u : ℕ → ℝ≥0∞} (h : ∀ n, x n + u (n + 2) ≤ u n) :
    ∑' n, x n ≤ u 0 + u 1 := by
  -- The even and the odd terms each telescope.
  have hpart (j : ℕ) : ∑' k, x (2 * k + j) ≤ u j := by
    refine ENNReal.tsum_le_of_sum_range_le fun K ↦ ?_
    have hK : ∑ k ∈ Finset.range K, x (2 * k + j) + u (2 * K + j) ≤ u j := by
      induction K with
      | zero => simp
      | succ K ih =>
        have hstep := h (2 * K + j)
        rw [show 2 * K + j + 2 = 2 * (K + 1) + j by ring] at hstep
        rw [Finset.sum_range_succ, add_assoc]
        exact (add_le_add le_rfl hstep).trans ih
    exact le_self_add.trans hK
  rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable]
  exact add_le_add (by simpa using hpart 0) (hpart 1)

/-- **Telescoping series.** If `b : ℕ → ℝ≥0∞` is antitone and tends to `L`, then `L` together with
the decrements `b k - b (k + 1)` adds up to `b 0`. No term needs to be finite. -/
theorem ENNReal.add_tsum_sub_eq_of_antitone {b : ℕ → ℝ≥0∞} (hb : Antitone b) {L : ℝ≥0∞}
    (hL : Tendsto b atTop (𝓝 L)) : L + ∑' k, (b k - b (k + 1)) = b 0 := by
  have hsum (N : ℕ) : ∑ k ∈ Finset.range N, (b k - b (k + 1)) = b 0 - b N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih,
        tsub_add_tsub_cancel (hb (Nat.zero_le N)) (hb N.le_succ)]
  have hinf : ⨅ k, b k = L := tendsto_nhds_unique (tendsto_atTop_iInf hb) hL
  simp_rw [ENNReal.tsum_eq_iSup_nat, hsum, ← ENNReal.sub_iInf, hinf]
  exact add_tsub_cancel_of_le (hinf ▸ iInf_le b 0)

/-- **Telescoping over the past.** If `a : ℤ → ℝ≥0∞` is monotone and tends to `L` at `-∞`, then
`L` together with the increments `a j - a (j - 1)` for `j ≤ n` add up to `a n`. No term needs to be
finite. -/
theorem ENNReal.add_tsum_sub_eq_of_monotone {a : ℤ → ℝ≥0∞} (ha : Monotone a) {L : ℝ≥0∞}
    (hL : Tendsto a atBot (𝓝 L)) (n : ℤ) :
    L + ∑' j : {k : ℤ // k ≤ n}, (a j - a (j - 1)) = a n := by
  set b : ℕ → ℝ≥0∞ := fun k ↦ a (n - k) with hb
  have hb_anti : Antitone b := fun k l hkl ↦ ha (by omega)
  have hb_lim : Tendsto b atTop (𝓝 L) :=
    hL.comp (tendsto_atBot.2 fun c ↦ (eventually_ge_atTop (n - c).toNat).mono fun k hk ↦ by omega)
  -- Count backwards from `n`.
  rw [TauCeti.tsum_subtype_int_le fun j ↦ a j - a (j - 1)]
  have hterm (k : ℕ) : a (n - k) - a (n - k - 1) = b k - b (k + 1) := by
    simp only [hb]
    congr 2
    push_cast
    ring
  simp_rw [hterm, ENNReal.add_tsum_sub_eq_of_antitone hb_anti hb_lim]
  simp [hb]

/-- The terms of `x : ℤ → ℝ≥0∞` at the times `1, …, n` sum to at most the sum of its terms at all
integers up to `n`. -/
theorem ENNReal.sum_range_add_one_le_tsum_subtype_int_le (x : ℤ → ℝ≥0∞) (n : ℕ) :
    ∑ k ∈ Finset.range n, x (k + 1) ≤ ∑' j : {k : ℤ // k ≤ n}, x j :=
  calc ∑ k ∈ Finset.range n, x (k + 1) = ∑' k : Fin n, x ((k : ℕ) + 1) := by
        rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun k ↦ x ((k : ℤ) + 1))]
    _ ≤ ∑' j : {k : ℤ // k ≤ n}, x j :=
        tsum_comp_le_tsum_of_injective
          (f := fun k : Fin n ↦ (⟨(k : ℕ) + 1, by omega⟩ : {k : ℤ // k ≤ n}))
          (fun i j hij ↦ Fin.ext (by simpa using congrArg Subtype.val hij)) fun j ↦ x j

/-- Summation by parts for tails in `ℝ≥0∞`: pairing `u` with the tails of `a` is pairing `a` with
the partial sums of `u`. -/
theorem ENNReal.tsum_mul_tsum_add_eq_tsum_sum_range_mul (u a : ℕ → ℝ≥0∞) :
    ∑' n, u n * ∑' k, a (n + k) = ∑' m, (∑ n ∈ Finset.range (m + 1), u n) * a m := by
  have htail : ∀ n, ∑' k, a (n + k) = ∑' m, if n ≤ m then a m else 0 := fun n ↦ by
    refine Eq.trans ?_ ((add_right_injective n).tsum_eq
      (f := fun m ↦ if n ≤ m then a m else 0) fun m hm ↦ ?_)
    · simp
    · have hnm : n ≤ m := by by_contra h; simp [h] at hm
      exact ⟨m - n, by simp only; omega⟩
  simp_rw [htail, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
  rw [tsum_comm]
  refine tsum_congr fun m ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (m + 1)) fun n hn ↦ by
    simp only [Finset.mem_range, not_lt] at hn
    exact ite_eq_right (by omega), Finset.sum_mul]
  exact Finset.sum_congr rfl fun n hn ↦ by simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)]

/-- **The Cauchy product formula in `ℝ≥0∞`**, without summability hypotheses. Mathlib's
`Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal` does not apply, since multiplication is not
continuous on `ℝ≥0∞`. -/
theorem ENNReal.tsum_mul_tsum_eq_tsum_sum_antidiagonal {A : Type*} [AddMonoid A]
    [Finset.HasAntidiagonal A] (f g : A → ℝ≥0∞) :
    (∑' n, f n) * ∑' n, g n = ∑' n, ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2 := by
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [← tsum_prod (f := fun i j ↦ f i * g j)]
  exact CompleteLattice.summable.hasSum.sum_antidiagonal.tsum_eq.symm

/-- **The Cauchy product of finitely many series** in `ℝ≥0∞`:
`∏ i, ∑' k, f i k` is the sum over `n` of the finite sums of `∏ i, f i (m i)` over the
multi-indices `m` of total degree `n`. -/
theorem ENNReal.prod_tsum_eq_tsum_sum_piAntidiag {ι μ : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid μ] [Finset.HasAntidiagonal μ] [DecidableEq μ] (f : ι → μ → ℝ≥0∞) :
    ∏ i, ∑' k, f i k = ∑' n, ∑ m ∈ (Finset.univ : Finset ι).piAntidiag n, ∏ i, f i (m i) := by
  rw [ENNReal.prod_tsum, ← (Finset.sigmaPiAntidiagUnivEquiv ι μ).tsum_eq, tsum_sigma']
  refine tsum_congr fun n ↦ ?_
  simp only [Finset.sigmaPiAntidiagUnivEquiv_apply]
  exact Finset.tsum_subtype _ fun m : ι → μ ↦ ∏ i, f i (m i)

/-- The `d`-th power of a series in `ℝ≥0∞`, grouped by total degree. -/
theorem ENNReal.tsum_pow_eq_tsum_sum_piAntidiag {μ : Type*} [AddCommMonoid μ]
    [Finset.HasAntidiagonal μ] [DecidableEq μ] (f : μ → ℝ≥0∞) (d : ℕ) :
    (∑' k, f k) ^ d = ∑' n, ∑ m ∈ (Finset.univ : Finset (Fin d)).piAntidiag n, ∏ i, f (m i) := by
  simpa using ENNReal.prod_tsum_eq_tsum_sum_piAntidiag fun _ : Fin d ↦ f

/-! ### Products of a constant factor -/

namespace ENNReal

variable {ι : Type*}

/-- In `ℝ≥0∞` every product of copies of one factor converges: to the infimum of the finite
products when the factor is at most one, and to their supremum when it is at least one. -/
theorem multipliable_const (p : ℝ≥0∞) : Multipliable fun _ : ι ↦ p := by
  rcases le_total p 1 with hp | hp
  · exact ENNReal.multipliable_of_le_one fun _ ↦ hp
  · exact ⟨_, tendsto_atTop_iSup (Finset.prod_mono_set_of_one_le fun _ ↦ hp)⟩

/-- The product of copies of one factor in `ℝ≥0∞` is monotone in the factor. -/
theorem monotone_tprod_const : Monotone fun p : ℝ≥0∞ ↦ ∏' _ : ι, p :=
  fun p q hpq ↦ hasProd_le (fun _ ↦ hpq) (multipliable_const p).hasProd
    (multipliable_const q).hasProd

/-- Over an infinite type, the product of copies of `p < 1` vanishes. -/
theorem tprod_const_eq_zero_of_lt_one [Infinite ι] {p : ℝ≥0∞} (hp : p < 1) :
    ∏' _ : ι, p = 0 := by
  rw [ENNReal.tprod_eq_iInf_prod fun _ ↦ hp.le]
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp)
    fun n ↦ ?_) bot_le
  obtain ⟨s, -, hs⟩ := (Set.infinite_univ (α := ι)).exists_subset_card_eq n
  exact iInf_le_of_le s (by simp [hs])

end ENNReal

namespace TauCeti

/-- Summing residue-class sums in `ℝ≥0∞` over the closed interval `[a, a + M]` for a positive
`M` counts every integer at most twice. -/
theorem sum_Icc_tsum_add_mul_le (f : ℤ → ℝ≥0∞) (a : ℤ) (M : ℕ) [NeZero M] :
    ∑ k ∈ Finset.Icc a (a + M), ∑' q : ℤ, f (k + q * M) ≤ 2 * ∑' n, f n := by
  have hM : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_neZero M
  have hIco : ∑ k ∈ Finset.Ico a (a + M), ∑' q : ℤ, f (k + q * M) = ∑' n, f n := by
    rw [← (Equiv.addLeft a).tsum_eq f,
      tsum_int_eq_sum_fin_tsum (M := M) fun _ ↦ CompleteLattice.summable,
      Finset.sum_Ico_int_add_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ tsum_congr fun q ↦ ?_
    simp only [Equiv.coe_addLeft]
    ring_nf
  rw [Finset.Icc_eq_cons_Ico (by omega), Finset.sum_cons, hIco, two_mul]
  refine add_le_add_left (tsum_comp_le_tsum_of_injective
    (f := fun q : ℤ ↦ a + M + q * M) (fun q r hqr ↦ ?_) f) _
  simpa [NeZero.ne M] using hqr

/-- The `p`-th power sum of the distances from a real family that is not bounded above to one that
is bounded above is infinite, for every `0 ≤ p`. -/
theorem tsum_edist_rpow_eq_top_of_not_bddAbove {ι : Type*} {f g : ι → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hf : ¬ BddAbove (Set.range f)) (hg : BddAbove (Set.range g)) :
    ∑' i, edist (f i) (g i) ^ p = ∞ := by
  obtain ⟨G, hG⟩ := hg
  by_contra h
  -- Off the finitely many indices with distance at least one, `f` stays below `G + 1`.
  refine hf (Filter.isBoundedUnder_of_eventually_le (a := G + 1) ?_).bddAbove_range_of_cofinite
  refine Filter.mem_of_superset
    (ENNReal.finite_const_le_of_tsum_ne_top h one_ne_zero).compl_mem_cofinite fun i hi ↦ ?_
  have hlt : edist (f i) (g i) < ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact lt_of_not_ge fun h1 ↦
      hi <| (ENNReal.one_rpow p).symm.trans_le (ENNReal.rpow_le_rpow h1 hp)
  rw [edist_lt_ofReal, Real.dist_eq] at hlt
  exact Set.mem_ofPred.2 <| by linarith [hG ⟨i, rfl⟩, (abs_lt.1 hlt).2]

end TauCeti
