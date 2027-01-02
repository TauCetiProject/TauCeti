/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.Order.Interval.Set.SuccPred
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Order.Filter.AtTopBot.Parity
import TauCeti.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Topology.Algebra.InfiniteSum.Ring

/-!
# Reindexing infinite products and sums between the integers and natural numbers

This file supplements Mathlib's results on infinite products and sums over `ℕ` and `ℤ` with
reindexing lemmas for an integer-indexed family whose support is bounded below or above, with
reindexing lemmas for the tails `∏_{m > n} f m` and `∑_{m > n} f m`, with the grouping of a product
or sum indexed by `ℤ` or `ℕ` into blocks of `M` consecutive terms, and with the splitting of a
multipliable or summable integer-indexed family into its residue classes modulo `M`. It also
identifies limits of one-sided partial products or sums `∏_{a < j ≤ c} f j` and
`∏_{c < j ≤ b} f j` with partial products or sums over `ℕ`, and passes from paired partial products
or sums over `ℕ` to ordinary ones.

## Main results

* `TauCeti.hasProd_int_iff_natCast_sub`, `TauCeti.hasSum_int_iff_natCast_sub`: reindex a family
  supported in `[-k, ∞)` by `n ↦ n - k`.
* `TauCeti.hasProd_int_iff_sub_natCast`, `TauCeti.hasSum_int_iff_sub_natCast`: reindex a family
  supported in `(-∞, m]` by `n ↦ m - n`.
* `Nat.hasProd_ite_le_sub_iff`, `Nat.hasSum_ite_le_sub_iff`: shifting a family over `ℕ`
  by `m`, with `1` (`0`) in the first `m` places, does not change its product (sum).
* `TauCeti.hasSum_mul_zpow_natCast_sub_iff`: move an integer-power shift between the summands and
  their sum in a division semiring with continuous right multiplication, for any summation
  filter on `ℕ`.
* `TauCeti.hasProd_conditional_nat_iff`, `TauCeti.hasSum_conditional_nat_iff`,
  `TauCeti.multipliable_conditional_nat_iff`, `TauCeti.summable_conditional_nat_iff`: a sequence is
  multipliable (summable) for `SummationFilter.conditional ℕ` exactly when its partial products
  (sums) over `Finset.range N` converge, with the same limit.
* `TauCeti.multipliable_conditional_nat_add_iff`, `TauCeti.summable_conditional_nat_add_iff`:
  deleting a finite prefix preserves convergence of partial products (sums) over `ℕ`.
* `Multipliable.tendsto_atTop_one_of_conditional`, `Summable.tendsto_atTop_zero_of_conditional`:
  convergence of partial products (sums) over `ℕ` forces the factors (terms) to tend to `1` (`0`).
* `TauCeti.tprod_Ioi_eq_tprod_nat_add`, `TauCeti.tsum_Ioi_eq_tsum_nat_add`: the tail
  `∏_{m > n} f m` (`∑_{m > n} f m`) is the product (sum) of the family shifted by `n + 1`.
* `Multipliable.prod_Icc_mul_tprod_nat_add`, `Summable.sum_Icc_add_tsum_nat_add`: a family over
  `ℕ` that is trivial at `0` splits as `∏_{1 ≤ n ≤ N} f n` (`∑_{1 ≤ n ≤ N} f n`) times (plus) the
  product (sum) of the family shifted by `N + 1`.
* `HasProd.prod_fin_mul_add`, `HasSum.sum_fin_mul_add`: a family on `ℤ` has the same product (sum)
  as its products (sums) over the blocks `q * M + r`, `r < M`.
* `HasProd.prod_fin_mul_add_nat`, `HasSum.sum_fin_mul_add_nat`: the same grouping into blocks
  `n * M + r`, `r < M`, for a product or sum over the natural numbers.
* `HasProd.prod_zmod_val_sub`, `HasSum.sum_zmod_val_sub`: the same on `ℤ`, with the blocks
  `r - N * y` indexed by the least nonnegative representatives `r` of the residues modulo `N`.
* `TauCeti.hasProd_int_of_fin_mul_add`, `TauCeti.hasSum_int_of_fin_mul_add`,
  `TauCeti.hasProd_int_of_zmod_mul_add`, `TauCeti.hasSum_int_of_zmod_mul_add`,
  `TauCeti.tprod_int_eq_prod_fin_tprod`, `TauCeti.tsum_int_eq_sum_fin_tsum`,
  `TauCeti.tprod_int_eq_prod_zmod_tprod`, `TauCeti.tsum_int_eq_sum_zmod_tsum`: reassemble and
  split an integer-indexed family into its residue classes modulo `M` (indexed by `Fin M` or
  `ZMod M`) in a commutative monoid with continuous multiplication (addition), given convergence
  on each residue class. The identities for `tprod` and `tsum` also assume a Hausdorff topology.
* `Multipliable.tprod_int_eq_prod_fin_tprod`, `Summable.tsum_int_eq_sum_fin_tsum`,
  `Multipliable.tprod_int_eq_prod_zmod_tprod`, `Summable.tsum_int_eq_sum_zmod_tsum`: the
  corollaries for a single multipliable (summable) family in a complete uniform group.
* `TauCeti.tendsto_prod_Ioc_atBot_iff`, `TauCeti.tendsto_sum_Ioc_atBot_iff`,
  `TauCeti.tendsto_prod_Ioc_atTop_iff`, `TauCeti.tendsto_sum_Ioc_atTop_iff`,
  `HasProd.tendsto_prod_Ioc_atBot`, `HasSum.tendsto_sum_Ioc_atBot`,
  `HasProd.tendsto_prod_Ioc_atTop`, `HasSum.tendsto_sum_Ioc_atTop`: the partial products
  (sums) over `Ioc a c` as `a → -∞`, respectively `Ioc c b` as `b → ∞`, converge to `w` if and only
  if the partial products (sums) over `k < n` of `f (c - k)`, respectively `f (c + k + 1)`, do,
  with corollaries for unconditionally convergent products (sums).
* `TauCeti.prod_Ioc_le_tprod_sub`, `TauCeti.sum_Ioc_le_tsum_sub`: in an ordered monoid, the product
  (sum) over the window `a < j ≤ c` is at most the infinite product (sum) of `f (c - k)` over
  `k ∈ ℕ` when the factors (terms) at times `≤ a` are at least `1` (nonnegative).
* `Filter.Tendsto.prod_range_of_even_mul_odd`, `Filter.Tendsto.sum_range_of_even_add_odd`: if the
  partial products (sums) of the paired terms `f (2 n) * f (2 n + 1)` (`f (2 n) + f (2 n + 1)`)
  tend to `a` and the even terms `f (2 n)` tend to `1` (`0`), then the partial products (sums) over
  `Finset.range N` tend to `a`. It is adapted from `tendsto_of_tendsto_even_odd` in
  `DLMF/Gamma/RationalSeries.lean` of B. Braams, `lean-DLMF`,
  <https://github.com/bjbraams/lean-DLMF>.
* `HasSum.odd_of_neg_one_pow_sub_one_smul`: if `∑ₘ ((-1)ᵐ - 1) • aₘ = L`, then
  `∑ₖ a_{2k+1} = -⅟2 • L`, since the factor kills the even terms and multiplies the odd ones
  by `-2`.
* `Summable.hasSum_int_sub_sub_one`: a summable family of differences `g j - g (j - 1)` over `ℤ`
  telescopes to the difference of the limits of `g` at `+∞` and `-∞`;
  `Summable.hasSum_int_add_one_sub` is the same for the forward differences `g (j + 1) - g j`.
* `TauCeti.exists_tendsto_atTop_of_summable_add_one_sub`: in a complete uniform additive group, a
  family over `ℤ` with summable forward differences converges at `+∞`.
-/

public section

namespace TauCeti

/-- A product over the integers whose factors equal `1` below `-k` can be reindexed over the natural
numbers by `n ↦ n - k`. -/
@[to_additive /-- A sum over the integers whose terms vanish below `-k` can be reindexed over the
natural numbers by `n ↦ n - k`. -/]
theorem hasProd_int_iff_natCast_sub {E : Type*} [CommMonoid E] [TopologicalSpace E]
    {k : ℤ} {f : ℤ → E} (hf : ∀ j < -k, f j = 1) {s : E} :
    HasProd f s ↔ HasProd (fun n : ℕ ↦ f ((n : ℤ) - k)) s := by
  have hg : Function.Injective (fun n : ℕ ↦ (n : ℤ) - k) := fun m n hmn ↦ by dsimp at hmn; omega
  have hoff : ∀ j ∉ Set.range (fun n : ℕ ↦ (n : ℤ) - k), f j = 1 := fun j hj ↦
    hf j (by by_contra hjlt; exact hj ⟨(j + k).toNat, by dsimp; omega⟩)
  simpa only [Function.comp_def] using (hg.hasProd_iff hoff).symm

/-- A product over the integers whose factors equal `1` above `m` can be reindexed over the natural
numbers by `n ↦ m - n`. -/
@[to_additive /-- A sum over the integers whose terms vanish above `m` can be reindexed over the
natural numbers by `n ↦ m - n`. -/]
theorem hasProd_int_iff_sub_natCast {E : Type*} [CommMonoid E] [TopologicalSpace E]
    {m : ℤ} {f : ℤ → E} (hf : ∀ j, m < j → f j = 1) {s : E} :
    HasProd f s ↔ HasProd (fun n : ℕ ↦ f (m - n)) s := by
  have hg : Function.Injective (fun n : ℕ ↦ m - (n : ℤ)) := fun a b hab ↦ by dsimp at hab; omega
  have hoff : ∀ j ∉ Set.range (fun n : ℕ ↦ m - (n : ℤ)), f j = 1 := fun j hj ↦
    hf j (by by_contra hjm; exact hj ⟨(m - j).toNat, by dsimp; omega⟩)
  simpa only [Function.comp_def] using (hg.hasProd_iff hoff).symm

/-- Shifting a family over the natural numbers by `m`, with the value `1` in the first `m` places,
does not change its product. -/
@[to_additive (attr := simp) /-- Shifting a family over the natural numbers by `m`, with the value
`0` in the first `m` places, does not change its sum. -/]
theorem _root_.Nat.hasProd_ite_le_sub_iff {E : Type*} [CommMonoid E] [TopologicalSpace E]
    {f : ℕ → E} {a : E} (m : ℕ) :
    HasProd (fun n ↦ if m ≤ n then f (n - m) else 1) a ↔ HasProd f a := by
  rw [← (add_left_injective m).hasProd_iff fun n hn ↦
    ite_eq_right fun hmn ↦ hn ⟨n - m, Nat.sub_add_cancel hmn⟩]
  simp [Function.comp_def]

/-- Multiplication on the right by `q ^ k` converts a sum with powers `q ^ (n - k)` into one with
powers `q ^ n`. -/
theorem hasSum_mul_zpow_natCast_sub_iff {K : Type*} [DivisionSemiring K] [TopologicalSpace K]
    [ContinuousConstSMul Kᵐᵒᵖ K] {L : SummationFilter ℕ} {a : ℕ → K} {q s : K}
    (hq : q ≠ 0) (k : ℤ) :
    HasSum (fun n : ℕ ↦ a n * q ^ ((n : ℤ) - k)) s L ↔
      HasSum (fun n : ℕ ↦ a n * q ^ n) (s * q ^ k) L := by
  have hpow (n : ℕ) : a n * q ^ ((n : ℤ) - k) * q ^ k = a n * q ^ n := by
    rw [mul_assoc, ← zpow_add₀ hq, sub_add_cancel, zpow_natCast]
  have hu : IsUnit (q ^ k) := isUnit_iff_ne_zero.mpr (zpow_ne_zero k hq)
  rw [← hu.hasSum_mul_right_iff]
  simp only [hpow]

/-- A sequence has conditional product `a` exactly when its partial products `∏_{n < N} f n` tend
to `a`. -/
@[to_additive /-- A sequence has conditional sum `a` exactly when its partial sums `∑_{n < N} f n`
tend to `a`. -/]
theorem hasProd_conditional_nat_iff {α : Type*} [CommMonoid α] [TopologicalSpace α]
    {f : ℕ → α} {a : α} : HasProd f a (SummationFilter.conditional ℕ) ↔
      Filter.Tendsto (fun N ↦ ∏ n ∈ Finset.range N, f n) Filter.atTop (nhds a) := by
  rw [HasProd, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff,
    Function.comp_def]

/-- A sequence is conditionally multipliable exactly when its partial products `∏_{n < N} f n`
converge. -/
@[to_additive /-- A sequence is conditionally summable exactly when its partial sums
`∑_{n < N} f n` converge. -/]
theorem multipliable_conditional_nat_iff {α : Type*} [CommMonoid α] [TopologicalSpace α]
    {f : ℕ → α} : Multipliable f (SummationFilter.conditional ℕ) ↔
      ∃ a, Filter.Tendsto (fun N ↦ ∏ n ∈ Finset.range N, f n) Filter.atTop (nhds a) :=
  exists_congr fun _ ↦ hasProd_conditional_nat_iff

/-- In a commutative group with separately continuous multiplication, a sequence is conditionally
multipliable if and only if its tail starting at `k` is conditionally multipliable. -/
@[to_additive /-- In an additive commutative group with separately continuous addition, a sequence
is conditionally summable if and only if its tail starting at `k` is conditionally summable. -/]
theorem multipliable_conditional_nat_add_iff {G : Type*} [CommGroup G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {f : ℕ → G} (k : ℕ) :
    Multipliable (fun n ↦ f (n + k)) (SummationFilter.conditional ℕ) ↔
      Multipliable f (SummationFilter.conditional ℕ) := by
  have hprod (n : ℕ) : (∏ i ∈ Finset.range n, f (i + k)) =
      (∏ i ∈ Finset.range (n + k), f i) / ∏ i ∈ Finset.range k, f i := by
    simpa only [Nat.add_comm k] using (Finset.prod_range_add_div_prod_range f k n).symm
  simp_rw [multipliable_conditional_nat_iff, hprod]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v * ∏ i ∈ Finset.range k, f i, (Filter.tendsto_add_atTop_iff_nat k).mp ?_⟩
    simpa only [div_mul_cancel] using hv.mul_const (∏ i ∈ Finset.range k, f i)
  · rintro ⟨v, hv⟩
    refine ⟨v / ∏ i ∈ Finset.range k, f i, ?_⟩
    simpa only [div_eq_mul_inv] using
      ((Filter.tendsto_add_atTop_iff_nat k).mpr hv).mul_const (∏ i ∈ Finset.range k, f i)⁻¹

open Filter Topology in
/-- If the partial products of a sequence in a topological commutative group converge, then
its factors tend to `1`. -/
@[to_additive /-- If the partial sums of a sequence in a topological additive commutative group
converge, then its terms tend to `0`. -/]
theorem _root_.Multipliable.tendsto_atTop_one_of_conditional {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] {f : ℕ → G}
    (h : Multipliable f (SummationFilter.conditional ℕ)) : Tendsto f atTop (𝓝 1) := by
  obtain ⟨a, ha⟩ := multipliable_conditional_nat_iff.mp h
  simpa only [div_self', Function.comp_apply, Finset.prod_range_succ_div_prod] using
    (ha.comp (tendsto_add_atTop_nat 1)).div' ha

/-- A product over the natural numbers greater than `n` is the product of the family shifted by
`n + 1`. -/
@[to_additive /-- A sum over the natural numbers greater than `n` is the sum of the family shifted
by `n + 1`. -/]
theorem tprod_Ioi_eq_tprod_nat_add {α : Type*} [CommMonoid α] [TopologicalSpace α]
    (f : ℕ → α) (n : ℕ) : ∏' m : Set.Ioi n, f m = ∏' j, f (j + (n + 1)) := by
  have hrange : Set.range (fun j : ℕ ↦ j + (n + 1)) = Set.Ioi n := by
    simpa [Set.Ici_add_one_eq_Ioi] using Set.range_add_eq_image_Ici (f := id) (k := n + 1)
  rw [← hrange, tprod_range f (add_left_injective (n + 1))]

end TauCeti

/-- A multipliable family over `ℕ` with `f 0 = 1`, split after `N`:
`∏ f = (∏_{1 ≤ n ≤ N} f n) * ∏ₖ f (k + N + 1)`. -/
@[to_additive /-- A summable family over `ℕ` with `f 0 = 0`, split after `N`:
`∑ f = ∑_{1 ≤ n ≤ N} f n + ∑ₖ f (k + N + 1)`. -/]
theorem Multipliable.prod_Icc_mul_tprod_nat_add {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {f : ℕ → G} (hf : Multipliable f) (hf₀ : f 0 = 1)
    (N : ℕ) : (∏ n ∈ Finset.Icc 1 N, f n) * ∏' k, f (k + (N + 1)) = ∏' n, f n := by
  rw [← hf.prod_mul_tprod_nat_add (N + 1), Finset.range_eq_Ico,
    Finset.prod_eq_prod_Ico_succ_bot (Nat.succ_pos N), hf₀, one_mul, zero_add,
    Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]

section ResidueClasses

/-- **A product over the integers grouped into blocks of `M` consecutive factors**: if `f` has
product `a`, then so does the family of block products `q ↦ ∏_{r < M} f (q * M + r)`. -/
@[to_additive sum_fin_mul_add /-- **A sum over the integers grouped into blocks of `M` consecutive
terms**: if `f` has sum `a`, then so does the family of block sums
`q ↦ ∑_{r < M} f (q * M + r)`. -/]
theorem HasProd.prod_fin_mul_add {E : Type*} [CommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (hf : HasProd f a) (M : ℕ) [NeZero M] :
    HasProd (fun q : ℤ ↦ ∏ r : Fin M, f (q * M + r)) a := by
  simpa [Function.comp_def] using
    ((Int.divModEquiv M).symm.hasProd_iff.mpr hf).prod_fiberwise_of_fintype

/-- **A product over the natural numbers grouped into blocks of `M` consecutive factors**: if `f`
has product `a`, then so does the family of block products `n ↦ ∏_{r < M} f (n * M + r)`. -/
@[to_additive sum_fin_mul_add_nat /-- **A sum over the natural numbers grouped into blocks of `M`
consecutive terms**: if `f` has sum `a`, then so does the family of block sums
`n ↦ ∑_{r < M} f (n * M + r)`. -/]
theorem HasProd.prod_fin_mul_add_nat {E : Type*} [CommMonoid E] [TopologicalSpace E]
    {f : ℕ → E} {a : E} (hf : HasProd f a) (M : ℕ) [NeZero M] :
    HasProd (fun n : ℕ ↦ ∏ r : Fin M, f (n * M + r)) a := by
  simpa [Function.comp_def] using
    ((Nat.divModEquiv M).symm.hasProd_iff.mpr hf).prod_fiberwise_of_fintype

/-- **A product over the integers grouped into blocks of `N` consecutive factors**: if `f` has
product `a`, then so does the family of block products `y ↦ ∏_r f (r - N * y)`, where `r` runs
over the least nonnegative representatives of the residues modulo `N`. -/
@[to_additive /-- **A sum over the integers grouped into blocks of `N` consecutive
terms**: if `f` has sum `a`, then so does the family of block sums `y ↦ ∑_r f (r - N * y)`, where
`r` runs over the least nonnegative representatives of the residues modulo `N`. -/]
theorem HasProd.prod_zmod_val_sub {E : Type*} [CommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (hf : HasProd f a) (N : ℕ) [NeZero N] :
    HasProd (fun y : ℤ ↦ ∏ r : ZMod N, f ((r.val : ℤ) - N * y)) a := by
  refine ((Equiv.neg ℤ).hasProd_iff.mpr (hf.prod_fin_mul_add N)).congr_fun fun y ↦ ?_
  rw [Function.comp_apply, Equiv.neg_apply, ← (ZMod.finEquiv N).toEquiv.prod_comp]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp [ZMod.val_natCast_of_lt r.isLt, sub_eq_neg_add, mul_comm]

/-- **Reassembling a product over the integers from its residue classes modulo `M`**: if each
residue class `q ↦ f (q * M + r)` has product `g r`, then `f` has product `∏ r : Fin M, g r`. -/
@[to_additive hasSum_int_of_fin_mul_add /-- **Reassembling a sum over the integers from its residue
classes modulo `M`**: if each residue class `q ↦ f (q * M + r)` has sum `g r`, then `f` has sum
`∑ r : Fin M, g r`. -/]
theorem TauCeti.hasProd_int_of_fin_mul_add {E : Type*} [CommMonoid E] [TopologicalSpace E]
    [ContinuousMul E] {f : ℤ → E} {M : ℕ} [NeZero M] {g : Fin M → E}
    (hf : ∀ r : Fin M, HasProd (fun q : ℤ ↦ f (q * M + r)) (g r)) :
    HasProd f (∏ r : Fin M, g r) := by
  rw [← (Int.divModEquiv M).symm.hasProd_iff]
  have hfiber (r : Fin M) :
      HasProd (fun p : ℤ × Fin M ↦ if p.2 = r then f (p.1 * M + p.2) else 1) (g r) := by
    have hoff : ∀ p ∉ Set.range (fun q : ℤ ↦ (q, r)),
        (if p.2 = r then f (p.1 * M + p.2) else 1) = 1 := by
      rw [← Set.preimage_snd_singleton_eq_range]
      exact fun p hp ↦ ite_eq_right hp
    exact ((Prod.mk_left_injective r).hasProd_iff hoff).1 (by simpa [Function.comp_def] using hf r)
  convert hasProd_prod (s := Finset.univ) fun r _ ↦ hfiber r using 1
  ext ⟨q, r⟩
  simp

/-- Reassemble a product over the integers from prescribed products on the residue classes
`q ↦ q * M + r.val`, without assuming uniqueness of limits. -/
@[to_additive hasSum_int_of_zmod_mul_add /-- Reassemble a sum over the integers from prescribed
sums on the residue classes `q ↦ q * M + r.val`, without assuming uniqueness of limits. -/]
theorem TauCeti.hasProd_int_of_zmod_mul_add {E : Type*} [CommMonoid E] [TopologicalSpace E]
    [ContinuousMul E] {f : ℤ → E} {M : ℕ} [NeZero M] {g : ZMod M → E}
    (hf : ∀ r : ZMod M, HasProd (fun q : ℤ ↦ f (q * M + r.val)) (g r)) :
    HasProd f (∏ r : ZMod M, g r) := by
  rw [← (ZMod.finEquiv M).toEquiv.prod_comp]
  apply TauCeti.hasProd_int_of_fin_mul_add
  intro r
  simpa [ZMod.val_natCast_of_lt r.isLt] using hf (ZMod.finEquiv M r)

/-- **A product over the integers splits into its residue classes modulo `M`**: if each residue
class `q ↦ f (q * M + r)` is multipliable, then
`∏' n, f n = ∏ r : Fin M, ∏' q, f (q * M + r)`. -/
@[to_additive /-- **A sum over the integers splits into its residue classes modulo `M`**: if each
residue class `q ↦ f (q * M + r)` is summable, then
`∑' n, f n = ∑ r : Fin M, ∑' q, f (q * M + r)`. -/]
theorem TauCeti.tprod_int_eq_prod_fin_tprod {E : Type*} [CommMonoid E] [TopologicalSpace E]
    [ContinuousMul E] [T2Space E] {f : ℤ → E} {M : ℕ} [NeZero M]
    (hf : ∀ r : Fin M, Multipliable fun q : ℤ ↦ f (q * M + r)) :
    ∏' n, f n = ∏ r : Fin M, ∏' q : ℤ, f (q * M + r) :=
  (hasProd_int_of_fin_mul_add fun r ↦ (hf r).hasProd).tprod_eq

/-- A product over the integers whose residue classes modulo `M` are each multipliable splits into
products over `ZMod M`, sampled at `q * M + r.val`. -/
@[to_additive /-- A series over the integers whose residue classes modulo `M` are each summable
splits into sums over `ZMod M`, sampled at `q * M + r.val`. -/]
theorem TauCeti.tprod_int_eq_prod_zmod_tprod {E : Type*} [CommMonoid E] [TopologicalSpace E]
    [ContinuousMul E] [T2Space E] {f : ℤ → E} {M : ℕ} [NeZero M]
    (hf : ∀ r : ZMod M, Multipliable fun q : ℤ ↦ f (q * M + r.val)) :
    ∏' n, f n = ∏ r : ZMod M, ∏' q : ℤ, f (q * M + r.val) :=
  (hasProd_int_of_zmod_mul_add fun r ↦ (hf r).hasProd).tprod_eq

/-- **A product over the integers splits into its residue classes modulo `M`**: for a multipliable
family in a complete uniform group, `∏' n, f n = ∏_{r < M} ∏' q, f (q * M + r)`. -/
@[to_additive /-- **A sum over the integers splits into its residue classes modulo `M`**: for a
summable family in a complete uniform group, `∑' n, f n = ∑_{r < M} ∑' q, f (q * M + r)`. -/]
theorem Multipliable.tprod_int_eq_prod_fin_tprod {E : Type*} [CommGroup E] [UniformSpace E]
    [IsUniformGroup E] [CompleteSpace E] [T0Space E] {f : ℤ → E} (hf : Multipliable f) (M : ℕ)
    [NeZero M] :
    ∏' n, f n = ∏ r : Fin M, ∏' q : ℤ, f (q * M + r) :=
  TauCeti.tprod_int_eq_prod_fin_tprod fun _ ↦
    hf.comp_injective fun _ _ h ↦ by simpa [NeZero.ne M] using h

/-- A multipliable integer-indexed product in a complete uniform group splits into products over
the classes of `ZMod M`, sampled at `q * M + r.val` for each residue `r`. -/
@[to_additive /-- A summable integer-indexed series in a complete uniform group splits into sums
over the classes of `ZMod M`, sampled at `q * M + r.val` for each residue `r`. -/]
theorem Multipliable.tprod_int_eq_prod_zmod_tprod {E : Type*} [CommGroup E] [UniformSpace E]
    [IsUniformGroup E] [CompleteSpace E] [T0Space E] {f : ℤ → E} (hf : Multipliable f) (M : ℕ)
    [NeZero M] :
    ∏' n, f n = ∏ r : ZMod M, ∏' q : ℤ, f (q * M + r.val) :=
  TauCeti.tprod_int_eq_prod_zmod_tprod fun _ ↦
    hf.comp_injective fun _ _ h ↦ by simpa [NeZero.ne M] using h

end ResidueClasses

section PartialSums

open Filter Topology

/-- **Partial products over left-infinite integer intervals.** The partial products
`∏_{a < j ≤ c} f j` converge to `w` as `a → -∞` if and only if the partial products
`∏_{k < n} f (c - k)` converge to `w` as `n → ∞`. -/
@[to_additive /-- **Partial sums over left-infinite integer intervals.** The partial sums
`∑_{a < j ≤ c} f j` converge to `w` as `a → -∞` if and only if the partial sums
`∑_{k < n} f (c - k)` converge to `w` as `n → ∞`. -/]
theorem TauCeti.tendsto_prod_Ioc_atBot_iff {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : ℤ → M} {c : ℤ} {w : M} :
    Tendsto (fun a : ℤ ↦ ∏ j ∈ Finset.Ioc a c, f j) atBot (𝓝 w) ↔
      Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, f (c - k)) atTop (𝓝 w) := by
  rw [← (OrderIso.addLeft c).map_atBot, ← map_neg_atTop, ← Nat.map_cast_int_atTop,
    Filter.map_map, Filter.map_map, tendsto_map'_iff]
  simp only [Function.comp_def, OrderIso.addLeft_apply, ← sub_eq_add_neg,
    Finset.prod_Ioc_sub_eq_prod_range]

/-- **Partial products over right-infinite integer intervals.** The partial products
`∏_{c < j ≤ b} f j` converge to `w` as `b → ∞` if and only if the partial products
`∏_{k < n} f (c + k + 1)` converge to `w` as `n → ∞`. -/
@[to_additive /-- **Partial sums over right-infinite integer intervals.** The partial sums
`∑_{c < j ≤ b} f j` converge to `w` as `b → ∞` if and only if the partial sums
`∑_{k < n} f (c + k + 1)` converge to `w` as `n → ∞`. -/]
theorem TauCeti.tendsto_prod_Ioc_atTop_iff {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : ℤ → M} {c : ℤ} {w : M} :
    Tendsto (fun b : ℤ ↦ ∏ j ∈ Finset.Ioc c b, f j) atTop (𝓝 w) ↔
      Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, f (c + k + 1)) atTop (𝓝 w) := by
  rw [← (OrderIso.addLeft c).map_atTop, ← Nat.map_cast_int_atTop, Filter.map_map,
    tendsto_map'_iff]
  simp only [Function.comp_def, OrderIso.addLeft_apply, Finset.prod_Ioc_add_eq_prod_range]

/-- **Partial products over left-infinite integer intervals from an infinite product.** If
`∏ₖ f (c - k)` converges to `w` over `k ∈ ℕ`, then the partial products `∏_{a < j ≤ c} f j`
converge to `w` as `a → -∞`. -/
@[to_additive /-- **Partial sums over left-infinite integer intervals from an infinite sum.** If
`∑ₖ f (c - k)` converges to `w` over `k ∈ ℕ`, then the partial sums `∑_{a < j ≤ c} f j` converge
to `w` as `a → -∞`. -/]
theorem HasProd.tendsto_prod_Ioc_atBot {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : ℤ → M} {c : ℤ} {w : M} (hf : HasProd (fun k : ℕ ↦ f (c - k)) w) :
    Tendsto (fun a : ℤ ↦ ∏ j ∈ Finset.Ioc a c, f j) atBot (𝓝 w) :=
  TauCeti.tendsto_prod_Ioc_atBot_iff.2 hf.tendsto_prod_nat

/-- **Partial products over right-infinite integer intervals from an infinite product.** If
`∏ₖ f (c + k + 1)` converges to `w` over `k ∈ ℕ`, then the partial products `∏_{c < j ≤ b} f j`
converge to `w` as `b → ∞`. -/
@[to_additive /-- **Partial sums over right-infinite integer intervals from an infinite sum.** If
`∑ₖ f (c + k + 1)` converges to `w` over `k ∈ ℕ`, then the partial sums `∑_{c < j ≤ b} f j`
converge to `w` as `b → ∞`. -/]
theorem HasProd.tendsto_prod_Ioc_atTop {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : ℤ → M} {c : ℤ} {w : M} (hf : HasProd (fun k : ℕ ↦ f (c + k + 1)) w) :
    Tendsto (fun b : ℤ ↦ ∏ j ∈ Finset.Ioc c b, f j) atTop (𝓝 w) :=
  TauCeti.tendsto_prod_Ioc_atTop_iff.2 hf.tendsto_prod_nat

/-- **A finite window of a product over past times.** The product of `f j` over `a < j ≤ c` is at
most the infinite product of `f (c - k)` over `k ∈ ℕ`, when the factors at times `c - k ≤ a` are
at least `1`. -/
@[to_additive /-- **A finite window of a sum over past times.** The sum of `f j` over `a < j ≤ c`
is at most the infinite sum of `f (c - k)` over `k ∈ ℕ`, when the terms at times `c - k ≤ a` are
nonnegative. -/]
theorem TauCeti.prod_Ioc_le_tprod_sub {M : Type*} [CommMonoid M] [Preorder M]
    [IsOrderedMonoid M] [TopologicalSpace M] [OrderClosedTopology M] {f : ℤ → M} {a c : ℤ}
    (hf : ∀ k : ℕ, c - k ≤ a → 1 ≤ f (c - k)) (hm : Multipliable fun k : ℕ ↦ f (c - k)) :
    ∏ j ∈ Finset.Ioc a c, f j ≤ ∏' k : ℕ, f (c - k) := by
  rw [show Finset.Ioc a c = Finset.Ioc (c - ((c - a).toNat : ℕ)) c by ext; simp; omega,
    Finset.prod_Ioc_sub_eq_prod_range]
  exact hm.prod_le_tprod _ fun k hk ↦ hf k (by simp only [Finset.mem_range] at hk; omega)

end PartialSums

section PairedPartialSums

open Filter Topology

/-- **Partial products from paired factors.** If the partial products of consecutive pairs
`f (2 n) * f (2 n + 1)` tend to `a` and the even factors `f (2 n)` tend to `1`, then the partial
products `∏_{k < N} f k` tend to `a`. The family `f` itself need not be multipliable.

Adapted from `tendsto_of_tendsto_even_odd` in `DLMF/Gamma/RationalSeries.lean` of B. Braams,
`lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>. -/
@[to_additive /-- **Partial sums from paired terms.** If the partial sums of consecutive pairs
`f (2 n) + f (2 n + 1)` tend to `a` and the even terms `f (2 n)` tend to `0`, then the partial
sums `∑_{k < N} f k` tend to `a`. The family `f` itself need not be summable, as for an
alternating series.

Adapted from `tendsto_of_tendsto_even_odd` in `DLMF/Gamma/RationalSeries.lean` of B. Braams,
`lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>. -/]
theorem Filter.Tendsto.prod_range_of_even_mul_odd {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] {f : ℕ → M} {a : M}
    (h : Tendsto (fun n ↦ ∏ m ∈ Finset.range n, (f (2 * m) * f (2 * m + 1))) atTop (𝓝 a))
    (hf : Tendsto (fun n ↦ f (2 * n)) atTop (𝓝 1)) :
    Tendsto (fun N ↦ ∏ k ∈ Finset.range N, f k) atTop (𝓝 a) := by
  have h0 : Tendsto (fun n ↦ ∏ k ∈ Finset.range (2 * n), f k) atTop (𝓝 a) := by
    simpa only [Finset.prod_range_two_mul, Finset.prod_mul_distrib] using h
  have h1 : Tendsto (fun n ↦ ∏ k ∈ Finset.range (2 * n + 1), f k) atTop (𝓝 a) := by
    simpa only [Finset.prod_range_succ, mul_one] using h0.mul hf
  exact TauCeti.tendsto_of_tendsto_two_mul_of_tendsto_two_mul_add_one h0 h1

end PairedPartialSums

section OddTerms

/-- **The odd terms of a series with the factor `(-1)ᵐ - 1`.** The factor vanishes at even `m`
and equals `-2` at odd `m`, so if `∑ₘ ((-1)ᵐ - 1) • aₘ = L`, then `∑ₖ a_{2k+1} = -⅟2 • L`. -/
theorem HasSum.odd_of_neg_one_pow_sub_one_smul {R E : Type*} [Ring R]
    [Invertible (2 : R)] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [ContinuousConstSMul R E] {a : ℕ → E} {L : E}
    (h : HasSum (fun m ↦ ((-1 : R) ^ m - 1) • a m) L) :
    HasSum (fun k : ℕ ↦ a (2 * k + 1)) (-(⅟2 : R) • L) := by
  have hinj : Function.Injective fun k : ℕ ↦ 2 * k + 1 := fun i j hij ↦ by simpa using hij
  have h' := (hinj.hasSum_iff (f := fun m ↦ ((-1 : R) ^ m - 1) • a m) fun m hm ↦ ?_).2 h
  · refine (h'.const_smul (-(⅟2 : R))).congr_fun fun k ↦ ?_
    rw [Function.comp_apply, smul_smul, (odd_two_mul_add_one k).neg_one_pow,
      show (-1 : R) - 1 = -2 by norm_num, neg_mul_neg, invOf_mul_self, one_smul]
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · simp [pow_mul]
    · exact absurd ⟨k, rfl⟩ hm

end OddTerms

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

/-- If `u` is summable, then the family on `ℤ × ℤ` with the values `u m` at
`(m, m ± 1)` and `0` elsewhere is summable. -/
theorem Summable.ite_adjacent {G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] {u : ℤ → G} (hu : Summable u) :
    Summable fun p : ℤ × ℤ ↦ if p.1 = p.2 + 1 ∨ p.2 = p.1 + 1 then u p.1 else 0 := by
  have h (k : ℤ) : Summable fun p : ℤ × ℤ ↦ if p.2 = p.1 + k then u p.1 else 0 := by
    have hinj : Function.Injective fun m : ℤ ↦ (m, m + k) := fun m n h ↦ congrArg Prod.fst h
    refine (hinj.summable_iff fun p hp ↦ ite_eq_right fun h ↦ hp ⟨p.1, Prod.ext rfl h.symm⟩).1 ?_
    simpa [Function.comp_def] using hu
  refine ((h 1).add (h (-1))).congr fun p ↦ ?_
  split_ifs <;> first | omega | simp
