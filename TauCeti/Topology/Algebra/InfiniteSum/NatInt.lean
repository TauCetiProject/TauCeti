/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import TauCeti.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Data.ZMod.FinEquiv

/-!
# Reindexing infinite sums between the integers and natural numbers

This file supplements Mathlib's results on infinite sums over `ℕ` and `ℤ` with a reindexing
lemma for an integer-indexed family whose support is bounded below, with reindexing lemmas for
the tails `∑_{m > n} f m` of a family indexed by the natural numbers, with the splitting of a
summable integer-indexed family into its residue classes modulo `M`, and with the grouping of an
integer-indexed sum, or of a product or sum indexed by the natural numbers, into blocks of `M`
consecutive terms. It also turns convergent series over `ℕ` into limits of the partial sums
`∑_{a < j ≤ 0} f j` and `∑_{0 < j ≤ b} f j` of an integer-indexed family, and combines these into
the two-sided partial sums `∑_{a < j ≤ b} f j`.

## Main results

* `TauCeti.hasSum_int_iff_natCast_sub`: reindex a family supported in `[-k, ∞)` by `n ↦ n - k`.
* `TauCeti.hasSum_mul_zpow_natCast_sub_iff`: move an integer-power shift between the summands and
  their sum.
* `TauCeti.hasSum_conditional_nat_iff`, `TauCeti.summable_conditional_nat_iff`: a sequence is
  summable for `SummationFilter.conditional ℕ` exactly when its partial sums `∑_{n < N} f n`
  converge, and its conditional sum is their limit.
* `TauCeti.tsum_Ioi_eq_tsum_nat_add`: the tail `∑_{m > n} f m` is the sum of the family shifted
  by `n + 1`.
* `Summable.tsum_Ioi_eq_add`: the tail `∑_{m > n} f m` splits off its first term `f (n + 1)`,
  in any topological monoid.
* `TauCeti.tsum_int_eq_sum_fin_tsum`: a summable family on `ℤ` sums to the sum over the residues
  `r < M` of its sums over the classes `qM + r`.
* `Summable.tsum_int_eq_sum_zmod_tsum`: the same split indexed by `ZMod M` via `ZMod.finEquiv`.
* `HasSum.sum_fin_mul_add`: a family on `ℤ` has the same sum as its sums over the blocks
  `qM + r`, `r < M`.
* `HasSum.sum_zmod_val_sub`: the same, with the blocks `a - N y` indexed by the least
  nonnegative representatives `a` of the residues modulo `N`.
* `HasProd.prod_fin_mul_add_nat`, `HasSum.sum_fin_mul_add_nat`: the grouping of
  `HasSum.sum_fin_mul_add` into blocks `qM + r`, `r < M`, for a product or sum over the natural
  numbers.
* `HasSum.tendsto_sum_Ioc_atBot`, `HasSum.tendsto_sum_Ioc_atTop`: if `∑ₖ f (-k)`, respectively
  `∑ₖ f (k + 1)`, converges over `k ∈ ℕ`, then the partial sums `∑_{a < j ≤ 0} f j` converge as
  `a → -∞`, respectively `∑_{0 < j ≤ b} f j` as `b → ∞`, to the same sum.
* `Filter.Tendsto.sum_Ioc_prod_atBot_atTop`: if the partial sums `∑_{a < j ≤ 0} f j` and
  `∑_{0 < j ≤ b} f j` converge, then so do the two-sided partial sums `∑_{a < j ≤ b} f j`, as
  `a → -∞` and `b → ∞`, to the sum of the two limits.
* `HasSum.tendsto_sum_nat_of_even_add_odd_of_tendsto_zero`: if the paired terms
  `f (2 n) + f (2 n + 1)` sum to `a` and `f n → 0`, then the partial sums `∑_{k < N} f k` tend
  to `a`; this is how a conditionally convergent series such as an alternating one is summed from
  its pairs. It is adapted from `tendsto_of_tendsto_even_odd` in `DLMF/Gamma/RationalSeries.lean`
  of B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>.
* `Summable.hasSum_int_sub_sub_one`: a summable family of differences `g j - g (j - 1)` over `ℤ`
  telescopes to the difference of the limits of `g` at `+∞` and `-∞`;
  `Summable.hasSum_int_add_one_sub` is the same for the forward differences `g (j + 1) - g j`.
* `TauCeti.exists_tendsto_atTop_of_summable_add_one_sub`: in a complete uniform additive group, a
  family over `ℤ` with summable forward differences converges at `+∞`.
-/

public section

namespace TauCeti

/-- A sum over the integers whose terms vanish below `-k` can be reindexed over the natural
numbers by `n ↦ n - k`. -/
theorem hasSum_int_iff_natCast_sub {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {k : ℤ} {f : ℤ → E} (hf : ∀ j < -k, f j = 0) {s : E} :
    HasSum f s ↔ HasSum (fun n : ℕ ↦ f ((n : ℤ) - k)) s := by
  let g : ℕ → ℤ := fun n ↦ (n : ℤ) - k
  have hg : Function.Injective g := by
    intro m n hmn
    simp only [g] at hmn
    omega
  have hoff : ∀ j ∉ Set.range g, f j = 0 := by
    intro j hj
    apply hf j
    by_contra hjlt
    apply hj
    use (j + k).toNat
    simp only [g]
    omega
  simpa only [Function.comp_def, g] using (hg.hasSum_iff hoff).symm

/-- Multiplication by `q ^ k` converts a sum with powers `q ^ (n - k)` into one with powers
`q ^ n`. -/
theorem hasSum_mul_zpow_natCast_sub_iff {K : Type*} [Semifield K] [TopologicalSpace K]
    [IsTopologicalSemiring K] {a : ℕ → K} {q s : K}
    (hq : q ≠ 0) (k : ℤ) :
    HasSum (fun n : ℕ ↦ a n * q ^ ((n : ℤ) - k)) s ↔
      HasSum (fun n : ℕ ↦ a n * q ^ n) (q ^ k * s) := by
  have hpow (n : ℕ) : q ^ k * (a n * q ^ ((n : ℤ) - k)) = a n * q ^ n := by
    rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ hq, add_sub_cancel]
  exact (hasSum_mul_left_iff (zpow_ne_zero k hq)).symm.trans (by simp only [hpow])

/-- **A sum over the integers splits into its residue classes modulo `M`**: for a summable family,
`∑ n, f n = ∑_{r < M} ∑ q, f (q * M + r)`. -/
theorem tsum_int_eq_sum_fin_tsum {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T0Space E] {f : ℤ → E} (hf : Summable f) (M : ℕ)
    [NeZero M] :
    ∑' n, f n = ∑ r : Fin M, ∑' q : ℤ, f (q * M + r) := by
  have hs : Summable (f ∘ (Int.divModEquiv M).symm) := (Equiv.summable_iff _).2 hf
  have h := hs.tsum_prod' fun _ ↦ .of_finite
  simp only [Function.comp_apply, tsum_fintype, Int.divModEquiv_symm_apply] at h
  rw [← (Int.divModEquiv M).symm.tsum_eq f]
  simp only [Int.divModEquiv_symm_apply]
  rw [h]
  refine Summable.tsum_finsetSum fun r _ ↦ hf.comp_injective fun a b h ↦ ?_
  simpa [NeZero.ne M] using h

/-- A summable integer-indexed series splits into sums over the classes of `ZMod M`, sampled
at `q * M + r.val` for each residue `r`. -/
theorem _root_.Summable.tsum_int_eq_sum_zmod_tsum {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T0Space E] {f : ℤ → E} (hf : Summable f) (M : ℕ)
    [NeZero M] :
    ∑' n, f n = ∑ r : ZMod M, ∑' q : ℤ, f (q * M + r.val) := by
  rw [tsum_int_eq_sum_fin_tsum hf M, ← (ZMod.finEquiv M).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr : (ZMod.finEquiv M).toEquiv r = (r.val : ZMod M) := ZMod.finEquiv_apply r
  simp only [hr, ZMod.val_natCast_of_lt r.isLt]

/-- A sequence has conditional sum `a` exactly when its partial sums `∑_{n < N} f n` tend to
`a`. -/
theorem hasSum_conditional_nat_iff {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℕ → α} {a : α} : HasSum f a (SummationFilter.conditional ℕ) ↔
      Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N, f n) Filter.atTop (nhds a) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff,
    Function.comp_def]

/-- A sequence is conditionally summable exactly when its partial sums `∑_{n < N} f n`
converge. -/
theorem summable_conditional_nat_iff {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℕ → α} : Summable f (SummationFilter.conditional ℕ) ↔
      ∃ a, Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N, f n) Filter.atTop (nhds a) :=
  exists_congr fun _ ↦ hasSum_conditional_nat_iff

/-- A sum over the natural numbers greater than `n` is the sum of the family shifted by
`n + 1`. -/
theorem tsum_Ioi_eq_tsum_nat_add {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : ℕ → α) (n : ℕ) : ∑' m : Set.Ioi n, f m = ∑' j, f (j + (n + 1)) := by
  have hrange : Set.range (fun j : ℕ ↦ j + (n + 1)) = Set.Ioi n := by
    ext m
    simp only [Set.mem_range, Set.mem_Ioi]
    exact ⟨fun ⟨j, hj⟩ ↦ by omega, fun hm ↦ ⟨m - (n + 1), by omega⟩⟩
  rw [← hrange, tsum_range f (add_left_injective (n + 1))]

end TauCeti

/-- The tail `∑_{m > n} f m` splits off its first term `f (n + 1)`, provided the tail
`∑_{m > n + 1} f m` is summable. -/
theorem Summable.tsum_Ioi_eq_add {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] [T2Space α] {f : ℕ → α} {n : ℕ}
    (hf : Summable fun m : Set.Ioi (n + 1) ↦ f m) :
    ∑' m : Set.Ioi n, f m = f (n + 1) + ∑' m : Set.Ioi (n + 1), f m := by
  have hrange : Set.range (fun j : ℕ ↦ j + (n + 2)) = Set.Ioi (n + 1) := by
    ext m
    simp only [Set.mem_range, Set.mem_Ioi]
    exact ⟨fun ⟨j, hj⟩ ↦ by omega, fun hm ↦ ⟨m - (n + 2), by omega⟩⟩
  rw [← hrange] at hf
  obtain ⟨s, hs⟩ := hf
  have hs' : Summable fun j ↦ f (j + 1 + (n + 1)) :=
    (((add_left_injective (n + 2)).hasSum_range_iff.1 hs).summable).congr fun j ↦ by
      simp only [Function.comp_apply]; congr 1; omega
  rw [TauCeti.tsum_Ioi_eq_tsum_nat_add, TauCeti.tsum_Ioi_eq_tsum_nat_add, tsum_eq_zero_add' hs']
  simp only [zero_add]
  congr 1
  exact tsum_congr fun j ↦ by congr 1; omega

/-- **A sum over the integers grouped into blocks of `M` consecutive terms**: if `f` has sum `s`,
then so does the family of block sums `q ↦ ∑_{r < M} f (q * M + r)`. -/
theorem HasSum.sum_fin_mul_add {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {s : E} (hf : HasSum f s) (M : ℕ)
    [NeZero M] : HasSum (fun q : ℤ ↦ ∑ r : Fin M, f (q * M + r)) s := by
  simpa [Function.comp_def] using
    ((Int.divModEquiv M).symm.hasSum_iff.mpr hf).sum_fiberwise_of_fintype

/-- **A product over the natural numbers grouped into blocks of `M` consecutive factors**: if `f`
has product `a`, then so does the family of block products `n ↦ ∏_{r < M} f (n * M + r)`. -/
@[to_additive /-- **A sum over the natural numbers grouped into blocks of `M` consecutive terms**:
if `f` has sum `s`, then so does the family of block sums `n ↦ ∑_{r < M} f (n * M + r)`. -/]
theorem HasProd.prod_fin_mul_add_nat {E : Type*} [CommMonoid E] [TopologicalSpace E]
    {f : ℕ → E} {a : E} (hf : HasProd f a) (M : ℕ)
    [NeZero M] : HasProd (fun n : ℕ ↦ ∏ r : Fin M, f (n * M + r)) a := by
  simpa [Function.comp_def] using
    ((Nat.divModEquiv M).symm.hasProd_iff.mpr hf).prod_fiberwise_of_fintype

/-- **A sum over the integers grouped into blocks of `N` consecutive terms**: if `f` has sum `s`,
then so does the family of block sums `y ↦ ∑_a f (a - N y)`, where `a` runs over the least
nonnegative representatives of the residues modulo `N`. -/
theorem HasSum.sum_zmod_val_sub {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {s : E} (hf : HasSum f s) (N : ℕ)
    [NeZero N] : HasSum (fun y : ℤ ↦ ∑ a : ZMod N, f ((a.val : ℤ) - N * y)) s := by
  have hbij : Function.Bijective fun r : Fin N ↦ ((r : ℕ) : ZMod N) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨fun j ↦ ⟨⟨j.val, j.val_lt⟩, by simp⟩, by simp [ZMod.card]⟩
  refine ((Equiv.neg ℤ).hasSum_iff.mpr (hf.sum_fin_mul_add N)).congr_fun fun y ↦ ?_
  rw [Function.comp_apply, Equiv.neg_apply,
    ← Fintype.sum_bijective _ hbij (fun r : Fin N ↦ _) _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ZMod.val_cast_of_lt r.isLt]
  rw [sub_eq_neg_add, neg_mul, mul_comm]

section PartialSums

open Filter Topology

variable {M : Type*} [AddCommMonoid M] [TopologicalSpace M] {f : ℤ → M}

/-- **Partial sums over the nonpositive integers.** If `∑ₖ f (-k)` converges to `w` over
`k ∈ ℕ`, then the partial sums `∑_{a < j ≤ 0} f j` converge to `w` as `a → -∞`. -/
theorem HasSum.tendsto_sum_Ioc_atBot {w : M} (hf : HasSum (fun k : ℕ ↦ f (-k)) w) :
    Tendsto (fun a : ℤ ↦ ∑ j ∈ Finset.Ioc a 0, f j) atBot (𝓝 w) := by
  have htoNat : Tendsto (fun a : ℤ ↦ (-a).toNat) atBot atTop :=
    tendsto_atTop.2 fun N ↦ (eventually_le_atBot (-(N : ℤ))).mono fun a ha ↦ by omega
  refine (hf.tendsto_sum_nat.comp htoNat).congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℤ)] with a ha
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = -n := ⟨(-a).toNat, by omega⟩
  simp [Finset.sum_Ioc_neg_zero_eq_sum_range]

/-- **Partial sums over the positive integers.** If `∑ₖ f (k + 1)` converges to `w` over
`k ∈ ℕ`, then the partial sums `∑_{0 < j ≤ b} f j` converge to `w` as `b → ∞`. -/
theorem HasSum.tendsto_sum_Ioc_atTop {w : M} (hf : HasSum (fun k : ℕ ↦ f (k + 1)) w) :
    Tendsto (fun b : ℤ ↦ ∑ j ∈ Finset.Ioc 0 b, f j) atTop (𝓝 w) := by
  have htoNat : Tendsto (fun b : ℤ ↦ b.toNat) atTop atTop :=
    tendsto_atTop.2 fun N ↦ (eventually_ge_atTop (N : ℤ)).mono fun b hb ↦ by omega
  refine (hf.tendsto_sum_nat.comp htoNat).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with b hb
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = n := ⟨b.toNat, by omega⟩
  simp [Finset.sum_Ioc_zero_natCast_eq_sum_range]

/-- **Two-sided partial sums over the integers.** If the partial sums `∑_{a < j ≤ 0} f j`
converge to `v` as `a → -∞` and the partial sums `∑_{0 < j ≤ b} f j` converge to `w` as
`b → ∞`, then the partial sums `∑_{a < j ≤ b} f j` converge to `v + w` as `a → -∞` and
`b → ∞`. -/
theorem Filter.Tendsto.sum_Ioc_prod_atBot_atTop [ContinuousAdd M] {v w : M}
    (hlow : Tendsto (fun a : ℤ ↦ ∑ j ∈ Finset.Ioc a 0, f j) atBot (𝓝 v))
    (hhigh : Tendsto (fun b : ℤ ↦ ∑ j ∈ Finset.Ioc 0 b, f j) atTop (𝓝 w)) :
    Tendsto (fun ab : ℤ × ℤ ↦ ∑ j ∈ Finset.Ioc ab.1 ab.2, f j) (atBot ×ˢ atTop) (𝓝 (v + w)) := by
  refine ((hlow.comp tendsto_fst).add (hhigh.comp tendsto_snd)).congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_le_atBot (0 : ℤ)),
    tendsto_snd.eventually (eventually_ge_atTop (0 : ℤ))] with ab ha hb
  rw [Function.comp_apply, Function.comp_apply, ← Finset.sum_union
    (Finset.Ioc_disjoint_Ioc_of_le le_rfl), Finset.Ioc_union_Ioc_eq_Ioc ha hb]

end PartialSums

section PairedPartialSums

open Filter Topology

variable {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] {f : ℕ → M}

/-- **Partial sums from paired terms.** If the sums `f (2 n) + f (2 n + 1)` of consecutive pairs
of terms have the sum `a` and the terms tend to `0`, then the partial sums `∑_{k < N} f k` tend
to `a`. The family `f` itself need not be summable, as for an alternating series.

Adapted from `tendsto_of_tendsto_even_odd` in `DLMF/Gamma/RationalSeries.lean` of B. Braams,
`lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>. -/
theorem HasSum.tendsto_sum_nat_of_even_add_odd_of_tendsto_zero {a : M}
    (h : HasSum (fun n ↦ f (2 * n) + f (2 * n + 1)) a) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, f k) atTop (𝓝 a) := by
  have heven (n : ℕ) : ∑ k ∈ Finset.range (2 * n), f k =
      ∑ m ∈ Finset.range n, (f (2 * m) + f (2 * m + 1)) := by
    rw [Finset.sum_range_two_mul, Finset.sum_add_distrib]
  have h0 : Tendsto (fun n ↦ ∑ k ∈ Finset.range (2 * n), f k) atTop (𝓝 a) := by
    simpa only [heven] using h.tendsto_sum_nat
  have h1 : Tendsto (fun n ↦ ∑ k ∈ Finset.range (2 * n + 1), f k) atTop (𝓝 a) := by
    have h2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by simp only [id]; omega) tendsto_id
    simpa only [Finset.sum_range_succ, Function.comp_apply, add_zero] using h0.add (hf.comp h2)
  rw [tendsto_atTop'] at h0 h1 ⊢
  intro s hs
  obtain ⟨N₀, hN₀⟩ := h0 s hs
  obtain ⟨N₁, hN₁⟩ := h1 s hs
  refine ⟨2 * (N₀ + N₁), fun n hn ↦ ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact hN₀ k (by omega)
  · exact hN₁ k (by omega)

end PairedPartialSums

section Telescoping

open Filter Topology

/-- **A telescoping sum over the integers.** If the differences `g j - g (j - 1)` of a family
`g` indexed by `ℤ` are summable, and `g` tends to `a` at `+∞` and to `b` at `-∞`, then they sum
to `a - b`. Summability of the differences is needed: the symmetric partial sums of
`g j = (-1) ^ j / (|j| + 1)` telescope, while the differences are not summable. -/
theorem Summable.hasSum_int_sub_sub_one {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {g : ℤ → G} {a b : G}
    (hg : Summable fun j ↦ g j - g (j - 1)) (ha : Tendsto g atTop (𝓝 a))
    (hb : Tendsto g atBot (𝓝 b)) : HasSum (fun j ↦ g j - g (j - 1)) (a - b) := by
  have hsum (N : ℕ) : ∑ j ∈ Finset.Ico (-N : ℤ) N, (g j - g (j - 1)) =
      g (N - 1) - g (-N - 1) := by
    simpa only [neg_sub_neg, add_sub_cancel_right] using
      Finset.sum_Ico_int_sub N (fun j ↦ -g (j - 1))
  have h₁ : Tendsto (fun N : ℕ ↦ g (N - 1) - g (-N - 1)) atTop
      (𝓝 (∑' j, (g j - g (j - 1)))) :=
    (hg.hasSum.comp Finset.tendsto_Ico_neg).congr hsum
  have hp : Tendsto (fun N : ℕ ↦ (N : ℤ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun N : ℕ ↦ -(N : ℤ) - 1) atTop atBot :=
    tendsto_atBot_add_const_right _ (-1)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have h₂ : Tendsto (fun N : ℕ ↦ g (N - 1) - g (-N - 1)) atTop (𝓝 (a - b)) :=
    (ha.comp hp).sub (hb.comp hm)
  -- The two limits of the symmetric partial sums are inseparable, so they have the same
  -- neighbourhoods; `HasSum` is convergence of the finite partial sums to the given point.
  have h := tendsto_nhds_unique_inseparable h₁ h₂
  have hs := hg.hasSum
  rwa [HasSum, h.nhds_eq] at hs

/-- **A telescoping sum over the integers, forward differences.** If the differences
`g (j + 1) - g j` of a family `g` indexed by `ℤ` are summable, and `g` tends to `a` at `+∞` and to
`b` at `-∞`, then they sum to `a - b`. -/
theorem Summable.hasSum_int_add_one_sub {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {g : ℤ → G} {a b : G}
    (hg : Summable fun j ↦ g (j + 1) - g j) (ha : Tendsto g atTop (𝓝 a))
    (hb : Tendsto g atBot (𝓝 b)) : HasSum (fun j ↦ g (j + 1) - g j) (a - b) := by
  -- apply the backward-difference form to the shifted family `j ↦ g (j + 1)`
  have h := (hg.congr fun j ↦ by rw [sub_add_cancel]).hasSum_int_sub_sub_one
    (g := fun j ↦ g (j + 1))
    (ha.comp (tendsto_atTop_add_const_right _ _ tendsto_id))
    (hb.comp (tendsto_atBot_add_const_right _ _ tendsto_id))
  simpa only [sub_add_cancel] using h

/-- In a complete uniform additive group, a family `v` indexed by `ℤ` whose forward differences
`v (j + 1) - v j` are summable converges at `+∞`: `v N = v 0 + ∑_{n < N} (v (n + 1) - v n)`. -/
theorem TauCeti.exists_tendsto_atTop_of_summable_add_one_sub {G : Type*} [AddCommGroup G]
    [UniformSpace G] [IsUniformAddGroup G] [CompleteSpace G] {v : ℤ → G}
    (hv : Summable fun j ↦ v (j + 1) - v j) : ∃ b, Tendsto v atTop (𝓝 b) := by
  have hn : Summable fun n : ℕ ↦ v (n + 1) - v n := hv.comp_injective Nat.cast_injective
  have hlim : Tendsto (fun N : ℕ ↦ v N) atTop (𝓝 (v 0 + ∑' n : ℕ, (v (n + 1) - v n))) := by
    refine (tendsto_const_nhds.add hn.hasSum.tendsto_sum_nat).congr fun N ↦ ?_
    have h := Finset.sum_range_sub (fun n : ℕ ↦ v n) N
    push_cast at h
    rw [h, add_sub_cancel]
  exact ⟨_, by rwa [← Nat.map_cast_int_atTop, tendsto_map'_iff]⟩

end Telescoping
