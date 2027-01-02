/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.PowerSeries.Order
-- Proof-only: truncation split and multivariate order-Cauchy limit.
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Self-multiplication cancellation and orders of power series

A formal power series fixed by multiplication with a series of zero constant coefficient is zero:
if `constantCoeff g = 0`, then `f = g * f` in `R⟦X⟧` holds exactly when `f = 0`.

This is the uniqueness engine for recursively defined power series: two solutions of the same
recurrence have a difference `f` satisfying exactly such a fixed-point equation, with the `g`
coming from the recurrence and having no constant term.

Multiplication on either side works, and neither form needs commutativity.

An injective map of coefficient semirings preserves the order of a power series: it sends
nonzero coefficients to nonzero coefficients. Mathlib records only the inequality
`PowerSeries.le_order_map`. Along any semiring homomorphism `φ : R →+* S`, a ring endomorphism of
`R⟦X⟧` that sends constant series in `ker φ` into `ker (map φ)` and sends `X` to a series whose
constant coefficient vanishes under `φ` cannot lower the order of images under `map φ`. Applied to
an automorphism and its inverse, it shows that such automorphisms preserve the order of the
reduction, the Weierstrass degree over a complete local ring.

Power series constructed degree by degree are limits of approximations whose consecutive terms
agree in more and more low degrees; `PowerSeries.exists_forall_le_order_sub` supplies the limit.

Multiplying by `X ^ k` raises the order by exactly `k`, over any semiring. If `f` has order at
least `n`, the coefficient of `X ^ (n * k)` in `f ^ k` is the `k`-th power of that of `X ^ n` in
`f`.

The order of a polynomial is its least exponent. If a product `g * f` is a polynomial `P ≠ 0` and
the constant coefficient `g₀` of `g` is not a left zero divisor, then the first nonzero coefficient
of `f` is the one at the least exponent of `P`, and the product of `g₀` and this coefficient is the
trailing coefficient of `P`.

## Main results

* `PowerSeries.X_pow_sub_natDegree_dvd_of_X_pow_dvd_mul`: if `X^k ∣ c g` for a nonzero polynomial
  `c`, then `X^{k - deg c} ∣ g`.
* `PowerSeries.X_pow_dvd_iff_le_order`: `X ^ n` divides `f` exactly when `n ≤ f.order`.
* `PowerSeries.X_pow_dvd_C_mul_iff`: a constant factor which is not a zero divisor does not affect
  divisibility by `X ^ n`.
* `PowerSeries.X_pow_succ_dvd_pow_sub_pow`: raising to a power `k ≥ 2` improves the `X`-adic
  distance of two series without constant term.
* `PowerSeries.right_eq_mul_iff_eq_zero`: if `constantCoeff g = 0`, then `f = g * f ↔ f = 0`.
* `PowerSeries.left_eq_mul_iff_eq_zero`: the same for `f = f * g`.
* `PowerSeries.order_map_of_injective`: injective coefficient maps preserve orders.
* `PowerSeries.span_coeff_le_ker_iff`: a ring homomorphism vanishes on the coefficients below
  degree `N` iff the mapped series has order at least `N`.
* `PowerSeries.exists_forall_le_order_sub`: a sequence whose consecutive terms agree below degree
  `n` has a limit agreeing with its `n`-th term below degree `n`.
* `PowerSeries.order_X_pow_mul`: `X ^ k * f` has order `k + order f`.
* `PowerSeries.order_map_le_order_map_apply`: an endomorphism of `R⟦X⟧` that sends constant series
  in `ker φ` into `ker (map φ)` and sends `X` to a series whose constant coefficient vanishes
  under `φ` does not lower the order of images under `map φ`.
* `PowerSeries.coeff_pow_mul_of_le_order`: the coefficient of `X ^ (n * k)` in `f ^ k` is
  `(coeff n f) ^ k` when `f` has order at least `n`.
* `PowerSeries.coeff_mul_eq_constantCoeff_mul_coeff_of_le_order`: the coefficient of `X ^ n` in
  `g * f` is `constantCoeff g * coeff n f` when `f` has order at least `n`.
* `PowerSeries.order_mul_of_constantCoeff_mem_nonZeroDivisorsLeft`: `g * f` and `f` have the same
  order when `constantCoeff g` is not a left zero divisor.
* `PowerSeries.order_eq_nat_iff_isLeast`: `f` has order `n` exactly when `n` is the least index of a
  nonzero coefficient of `f`.
* `Polynomial.order_coe_eq_trailingDegree`: the order of a polynomial is its trailing degree.
* `PowerSeries.order_eq_trailingDegree_of_mul_eq_coe`: if `g * f` is the polynomial `P` and
  `constantCoeff g` is not a left zero divisor, then the order of `f` is the trailing degree of `P`.
* `PowerSeries.isLeast_coeff_ne_zero_natTrailingDegree` and
  `PowerSeries.constantCoeff_mul_coeff_natTrailingDegree`: the index and the value of the first
  nonzero coefficient of such an `f`.
* `PowerSeries.order_eq_zero_iff_constantCoeff_ne_zero`: `f` has order `0` exactly when its
  constant coefficient is nonzero.
* `PowerSeries.coeff_sum_prod_of_le_order`: over a commutative semiring, if each `f i` has order at
  least `n i`, the coefficient of `∏ i ∈ s, f i` in degree `∑ i ∈ s, n i` is the product of the
  coefficients `coeff (n i) (f i)`.
* `PowerSeries.order_prod_of_prod_coeff_ne_zero`: if moreover this product of coefficients is
  nonzero, then `∏ i ∈ s, f i` has order `∑ i ∈ s, n i`. Zero divisors are allowed.
* `PowerSeries.order_eq_one_iff`: `f` has order `1` exactly when `coeff 1 f ≠ 0` and
  `constantCoeff f = 0`.
* `PowerSeries.coeff_pow_eq_zero_of_lt`: if `constantCoeff g = 0` and `n < k`, then
  `coeff n (g ^ k) = 0`.
* `PowerSeries.coeff_eval_eq_sum_range`: evaluating a polynomial over `R⟦X⟧` at a series without
  constant term only uses terms of degree at most `k` for the `k`-th coefficient.

## Provenance

Ported from the AINTLIB `HasseWeil` project (Apache-2.0), revision `513e83879e2f`, file
`HasseWeil/PowerSeriesHelpers.lean`, declarations `eq_zero_of_self_eq_mul_self` and
`eq_zero_of_self_eq_self_mul`, here strengthened to the equivalences `right_eq_mul_iff_eq_zero` and
`left_eq_mul_iff_eq_zero`. The source states the second over a `CommSemiring`, deriving it from the
first by `mul_comm`; that hypothesis is unnecessary, and both are stated here over a `Semiring`.

`PowerSeries.isLeast_coeff_ne_zero_natTrailingDegree` and
`PowerSeries.constantCoeff_mul_coeff_natTrailingDegree` generalise Corollary 4.2.4 (i) of
R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., p. 541 of the author's version. Their
statements are adapted from AxiomMath/EnumerativeCombinatorics (Colin Defant,
Apache 2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
`EnumerativeCombinatorics/RationalSeries/RecurrenceSymmetry.lean`, declaration
`isLeast_apply_ne_zero_natTrailingDegree`, where they are over a field, for `constantCoeff g = 1`.
-/

public section

/-- The order of a polynomial, as a power series, is its trailing degree. Both are `⊤` for the zero
polynomial. -/
@[simp]
theorem Polynomial.order_coe_eq_trailingDegree {R : Type*} [Semiring R] (P : Polynomial R) :
    (P : PowerSeries R).order = P.trailingDegree := by
  obtain rfl | hP := eq_or_ne P 0
  · simp
  rw [trailingDegree_eq_natTrailingDegree hP]
  exact PowerSeries.order_eq_nat.2 ⟨by simpa using hP, fun i hi ↦ by
    simpa using coeff_eq_zero_of_lt_natTrailingDegree hi⟩

namespace PowerSeries

variable {R : Type*} [Semiring R]

/-- A power series whose order is not raised by adding one is zero: in `ℕ∞` only `⊤` satisfies
`order f + 1 ≤ order f`. -/
private theorem eq_zero_of_order_add_one_le {f : R⟦X⟧} (h : f.order + 1 ≤ f.order) : f = 0 := by
  by_contra hf
  exact absurd ((ENat.add_one_le_iff <| order_eq_top.not.mpr hf).mp h) (lt_irrefl _)

/-- **Self-multiplication cancellation.** If `g` has zero constant coefficient, then `f = g * f`
holds in `R⟦X⟧` only for `f = 0`. -/
theorem right_eq_mul_iff_eq_zero {f g : R⟦X⟧} (hg : constantCoeff g = 0) : f = g * f ↔ f = 0 := by
  refine ⟨fun h ↦ eq_zero_of_order_add_one_le ?_, fun h ↦ by simp [h]⟩
  -- `order g ≥ 1`, so the order of `g * f` strictly exceeds that of `f` unless `f = 0`.
  have hgorder : (1 : ℕ∞) ≤ g.order := one_le_order_iff_constCoeff_eq_zero.mpr hg
  calc f.order + 1 = 1 + f.order := by rw [add_comm]
    _ ≤ g.order + f.order := by gcongr
    _ ≤ (g * f).order := le_order_mul g f
    _ = f.order := (congrArg _ h).symm

/-- **Self-multiplication cancellation, other side.** If `g` has zero constant coefficient, then
`f = f * g` holds in `R⟦X⟧` only for `f = 0`.

No commutativity is needed: `order f + order g ≤ order (f * g)` holds with the factors in either
order, so this runs the same argument as `right_eq_mul_iff_eq_zero`. -/
theorem left_eq_mul_iff_eq_zero {f g : R⟦X⟧} (hg : constantCoeff g = 0) : f = f * g ↔ f = 0 := by
  refine ⟨fun h ↦ eq_zero_of_order_add_one_le ?_, fun h ↦ by simp [h]⟩
  have hgorder : (1 : ℕ∞) ≤ g.order := one_le_order_iff_constCoeff_eq_zero.mpr hg
  calc f.order + 1 ≤ f.order + g.order := by gcongr
    _ ≤ (f * g).order := le_order_mul f g
    _ = f.order := (congrArg _ h).symm

/-- An injective map of coefficient semirings preserves the order of a power series. -/
@[simp]
theorem order_map_of_injective {S : Type*} [Semiring S] {φ : R →+* S}
    (hφ : Function.Injective φ) (f : R⟦X⟧) : (map φ f).order = f.order := by
  refine le_antisymm ?_ (le_order_map φ)
  by_cases hf : f = 0
  · simp [hf]
  calc (map φ f).order ≤ f.order.toNat :=
        order_le _ (by simpa [coeff_map] using (map_ne_zero_iff φ hφ).mpr (coeff_order hf))
    _ = f.order := ENat.natCast_toNat (order_eq_top.not.mpr hf)

/-- A ring homomorphism `φ : R →+* S` vanishes on the ideal generated by the coefficients of a
power series `f` in degrees below `N` if and only if `map φ f` has order at least `N`. -/
theorem span_coeff_le_ker_iff {S : Type*} [Semiring S] (φ : R →+* S) (f : R⟦X⟧) (N : ℕ) :
    Ideal.span ((fun k ↦ coeff k f) '' Set.Iio N) ≤ RingHom.ker φ ↔
      (N : ℕ∞) ≤ (map φ f).order := by
  rw [Ideal.span_le, Set.image_subset_iff, nat_le_order_iff]
  simp [Set.subset_def]

/-- Multiplying a power series by `X ^ k` raises its order by exactly `k`. -/
@[simp]
theorem order_X_pow_mul (k : ℕ) (f : R⟦X⟧) : (X ^ k * f).order = k + f.order := by
  have hX : (k : ℕ∞) ≤ (X ^ k : R⟦X⟧).order :=
    nat_le_order _ _ fun i hi ↦ by simp [coeff_X_pow, hi.ne]
  refine le_antisymm ?_ ((add_le_add_left hX _).trans (le_order_mul _ _))
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  calc (X ^ k * f).order ≤ ((f.order.toNat + k : ℕ) : ℕ∞) :=
        order_le _ (by rw [coeff_X_pow_mul]; exact coeff_order hf)
    _ = k + f.order := by rw [Nat.cast_add, coe_toNat_order hf, add_comm]

/-- A power series is divisible by `X ^ n` exactly when its order is at least `n`. -/
theorem X_pow_dvd_iff_le_order {n : ℕ} {f : R⟦X⟧} : X ^ n ∣ f ↔ (n : ℕ∞) ≤ f.order := by
  rw [X_pow_dvd_iff, nat_le_order_iff]

/-- If `X ^ n` divides the difference of two power series without constant term, then `X ^ (n + 1)`
divides the difference of their `k`-th powers, for every `k ≥ 2`. -/
theorem X_pow_succ_dvd_pow_sub_pow {S : Type*} [Ring S] {a b : S⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    (h : X ^ n ∣ a - b) : X ^ (n + 1) ∣ a ^ k - b ^ k := by
  rw [X_pow_dvd_iff_le_order, order_eq_order] at h ⊢
  rw [constantCoeff_eq] at ha hb
  exact (add_le_add_left h 1).trans
    (MvPowerSeries.order_sub_add_one_le_order_pow_sub_pow ha hb hk)

/-- A constant left factor `a` such that `a * b = 0` only for `b = 0` does not affect divisibility
by `X ^ n`. -/
theorem X_pow_dvd_C_mul_iff {a : R} (ha : a ∈ nonZeroDivisorsLeft R) {n : ℕ} {f : R⟦X⟧} :
    X ^ n ∣ C a * f ↔ X ^ n ∣ f := by
  simp only [X_pow_dvd_iff, coeff_C_mul, mul_left_mem_nonZeroDivisorsLeft_eq_zero_iff ha]

/-- A nonzero polynomial factor `c` takes away at most `deg c` powers of `X`: if `X^k` divides
`c g` in the power series ring, then `X^{k - deg c}` divides `g`. -/
theorem X_pow_sub_natDegree_dvd_of_X_pow_dvd_mul [NoZeroDivisors R]
    {c : Polynomial R} (hc : c ≠ 0) {g : PowerSeries R}
    {k : ℕ} (h : X ^ k ∣ (c : PowerSeries R) * g) : X ^ (k - c.natDegree) ∣ g := by
  rw [X_pow_dvd_iff_le_order, order_mul] at h
  rw [X_pow_dvd_iff_le_order]
  -- The order of `c` is at most its degree, the index of its leading coefficient.
  have hc' : order (c : PowerSeries R) ≤ c.natDegree :=
    order_le _ (by rwa [Polynomial.coeff_coe, Polynomial.coeff_natDegree,
      Ne, Polynomial.leadingCoeff_eq_zero])
  rw [ENat.natCast_sub, tsub_le_iff_left]
  exact h.trans (add_le_add hc' le_rfl)

/-- **Endomorphisms preserving `ker φ` on constants do not lower the mapped order.** Let
`φ : R →+* S` be a semiring homomorphism, and let `σ` be a ring endomorphism of `R⟦X⟧` that sends
`C r` into `ker (map φ)` whenever `φ r = 0` and sends `X` to a series whose constant coefficient
vanishes under `φ`. Then `(map φ f).order ≤ (map φ (σ f)).order`. -/
theorem order_map_le_order_map_apply {S : Type*} [Semiring S] {φ : R →+* S}
    {σ : R⟦X⟧ →+* R⟦X⟧} (hC : ∀ r, φ r = 0 → map φ (σ (C r)) = 0)
    (hX : φ (constantCoeff (σ X)) = 0) (f : R⟦X⟧) :
    (map φ f).order ≤ (map φ (σ f)).order := by
  refine ENat.forall_natCast_le_iff_le.mp fun m hm ↦ ?_
  have hP : map φ (σ (f.trunc m : R⟦X⟧)) = 0 := by
    rw [← Polynomial.eval₂_C_X_eq_coe, eval₂_trunc_eq_sum_range]
    simp only [map_sum, map_mul, map_pow]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : φ (coeff i f) = 0 := by
      simpa [coeff_map] using coeff_of_lt_order i
        ((Nat.cast_lt.mpr (Finset.mem_range.mp hi)).trans_le hm)
    simp [hC _ hi']
  have hX' : constantCoeff (map φ (σ X)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hX]
  rw [f.eq_X_pow_mul_shift_add_trunc m, map_add, map_add, hP, add_zero, map_mul, map_mul,
    map_pow, map_pow]
  exact (le_order_pow_of_constantCoeff_eq_zero m hX').trans
    (le_self_add.trans (le_order_mul _ _))

section Ring

variable {R : Type*} [Ring R]

/-- **Limits of `X`-adic Cauchy sequences.** If consecutive terms of a sequence of power series
agree below degree `n`, then there is a power series agreeing with its `n`-th term below degree `n`
for every `n`. -/
theorem exists_forall_le_order_sub {f : ℕ → R⟦X⟧}
    (hf : ∀ n : ℕ, (n : ℕ∞) ≤ (f (n + 1) - f n).order) :
    ∃ g : R⟦X⟧, ∀ n : ℕ, (n : ℕ∞) ≤ (g - f n).order := by
  simpa only [order_eq_order] using MvPowerSeries.exists_forall_le_order_sub (σ := Unit) (f := f)
    (by simpa only [order_eq_order] using hf)

end Ring

/-- If `f` has order at least `n`, the coefficient of `X ^ (n * k)` in `f ^ k` is the `k`-th
power of the coefficient of `X ^ n` in `f`. -/
theorem coeff_pow_mul_of_le_order {f : R⟦X⟧} {n : ℕ} (hn : n ≤ f.order) (k : ℕ) :
    coeff (n * k) (f ^ k) = coeff n f ^ k := by
  obtain ⟨u, rfl⟩ := X_pow_dvd_iff.mpr fun m hm ↦
    coeff_of_lt_order m ((Nat.cast_lt.mpr hm).trans_le hn)
  rw [(commute_X_pow u n).symm.mul_pow k, ← pow_mul]
  simp [coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply]

/-- If `f` has order at least `n`, then multiplying `f` on the left by `g` scales the coefficient of
`X ^ n` by the constant coefficient of `g`. -/
theorem coeff_mul_eq_constantCoeff_mul_coeff_of_le_order {f : R⟦X⟧} {n : ℕ} (hf : n ≤ f.order)
    (g : R⟦X⟧) : coeff n (g * f) = constantCoeff g * coeff n f := by
  obtain ⟨u, rfl⟩ := X_pow_dvd_iff.mpr fun m hm ↦
    coeff_of_lt_order m ((Nat.cast_lt.mpr hm).trans_le hf)
  rw [(commute_X_pow g n).left_comm]
  simp [coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply]

/-- Multiplication on the left by a power series whose constant coefficient is not a left zero
divisor preserves the order. -/
theorem order_mul_of_constantCoeff_mem_nonZeroDivisorsLeft {f g : R⟦X⟧}
    (hg : constantCoeff g ∈ nonZeroDivisorsLeft R) : (g * f).order = f.order := by
  refine le_antisymm ?_ (le_add_self.trans (le_order_mul g f))
  obtain rfl | hf := eq_or_ne f 0
  · simp
  have hn := coe_toNat_order hf
  rw [← hn]
  refine order_le _ ?_
  rw [coeff_mul_eq_constantCoeff_mul_coeff_of_le_order hn.le, Ne,
    mul_left_mem_nonZeroDivisorsLeft_eq_zero_iff hg]
  exact coeff_order hf

/-- A power series has order `n` if and only if `n` is the least index of a nonzero coefficient. -/
theorem order_eq_nat_iff_isLeast {f : R⟦X⟧} {n : ℕ} :
    f.order = n ↔ IsLeast {i | coeff i f ≠ 0} n := by
  rw [order_eq_nat, IsLeast, mem_lowerBounds]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by
    simpa using (not_imp_comm (a := coeff i f = 0) (b := n ≤ i)).symm

section MulEqCoe

variable {P : Polynomial R} {f g : R⟦X⟧}

/-- If the constant coefficient of `g` is not a left zero divisor and `g * f` is the polynomial `P`,
then the order of `f` is the trailing degree of `P`. Both are `⊤` if `P = 0`. -/
theorem order_eq_trailingDegree_of_mul_eq_coe (h : g * f = P)
    (hg : constantCoeff g ∈ nonZeroDivisorsLeft R) : f.order = P.trailingDegree := by
  rw [← order_mul_of_constantCoeff_mem_nonZeroDivisorsLeft hg, h, P.order_coe_eq_trailingDegree]

/-- If the constant coefficient `g₀` of `g` is not a left zero divisor and `g * f` is the polynomial
`P`, then the product of `g₀` and the coefficient of `f` at `P.natTrailingDegree` is the trailing
coefficient of `P`. The index is the least exponent of `P` if `P ≠ 0`, and `0` if `P = 0`. -/
theorem constantCoeff_mul_coeff_natTrailingDegree (h : g * f = P)
    (hg : constantCoeff g ∈ nonZeroDivisorsLeft R) :
    constantCoeff g * coeff P.natTrailingDegree f = P.trailingCoeff := by
  rw [← coeff_mul_eq_constantCoeff_mul_coeff_of_le_order, h, Polynomial.coeff_coe,
    Polynomial.trailingCoeff]
  exact Polynomial.natTrailingDegree_le_trailingDegree.trans
    (order_eq_trailingDegree_of_mul_eq_coe h hg).ge

/-- If the constant coefficient of `g` is not a left zero divisor and `g * f` is the polynomial
`P ≠ 0`, then the least index of a nonzero coefficient of `f` is the least exponent of `P`. -/
theorem isLeast_coeff_ne_zero_natTrailingDegree (h : g * f = P)
    (hg : constantCoeff g ∈ nonZeroDivisorsLeft R) (hP : P ≠ 0) :
    IsLeast {n | coeff n f ≠ 0} P.natTrailingDegree :=
  order_eq_nat_iff_isLeast.1 <| (order_eq_trailingDegree_of_mul_eq_coe h hg).trans
    (Polynomial.trailingDegree_eq_natTrailingDegree hP)

end MulEqCoe

/-- A power series has order `0` if and only if its constant coefficient is nonzero. -/
theorem order_eq_zero_iff_constantCoeff_ne_zero {f : R⟦X⟧} :
    f.order = 0 ↔ constantCoeff f ≠ 0 := by
  simpa only [ne_eq, not_not] using order_ne_zero_iff_constCoeff_eq_zero.not

section Products

variable {R ι : Type*} [CommSemiring R] {s : Finset ι} {f : ι → R⟦X⟧} {n : ι → ℕ}

/-- If each `f i`, `i ∈ s`, has order at least `n i`, the coefficient of `∏ i ∈ s, f i` in degree
`∑ i ∈ s, n i` is the product of the coefficients `coeff (n i) (f i)`. -/
theorem coeff_sum_prod_of_le_order (hn : ∀ i ∈ s, n i ≤ (f i).order) :
    coeff (∑ i ∈ s, n i) (∏ i ∈ s, f i) = ∏ i ∈ s, coeff (n i) (f i) := by
  choose! g hg using fun i hi ↦ X_pow_dvd_iff_le_order.mpr (hn i hi)
  rw [Finset.prod_congr rfl hg, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [coeff_X_pow_mul', le_rfl, ↓reduceIte, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_prod]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [hg i hi, coeff_X_pow_mul']

/-- If each `f i`, `i ∈ s`, has order at least `n i`, and the product of the coefficients
`coeff (n i) (f i)` is nonzero, then `∏ i ∈ s, f i` has order `∑ i ∈ s, n i`. The coefficient
semiring can have zero divisors, in contrast to `PowerSeries.order_prod`. -/
theorem order_prod_of_prod_coeff_ne_zero (hn : ∀ i ∈ s, n i ≤ (f i).order)
    (hf : ∏ i ∈ s, coeff (n i) (f i) ≠ 0) :
    (∏ i ∈ s, f i).order = ∑ i ∈ s, n i := by
  refine le_antisymm (order_le _ (by rwa [coeff_sum_prod_of_le_order hn])) ?_
  rw [Nat.cast_sum]
  exact (Finset.sum_le_sum hn).trans (le_order_prod f s)

end Products

/-- A power series has order one if and only if its linear coefficient is nonzero and its constant
coefficient vanishes. -/
theorem order_eq_one_iff {f : R⟦X⟧} : f.order = 1 ↔ coeff 1 f ≠ 0 ∧ constantCoeff f = 0 := by
  rw [← Nat.cast_one, order_eq_nat]
  simp

/-- If `g` has zero constant coefficient, the `n`-th coefficient of `g ^ k` vanishes whenever
`n < k`. -/
@[grind =]
theorem coeff_pow_eq_zero_of_lt {g : R⟦X⟧} (hg : constantCoeff g = 0) {n k : ℕ} (h : n < k) :
    coeff n (g ^ k) = 0 :=
  coeff_of_lt_order _ ((Nat.cast_lt.mpr h).trans_le (le_order_pow_of_constantCoeff_eq_zero k hg))

/-- Evaluating a polynomial over `R⟦X⟧` at a series `g` without constant term only uses terms of
degree at most `k` for the `k`-th coefficient. -/
theorem coeff_eval_eq_sum_range (p : Polynomial R⟦X⟧) {g : R⟦X⟧}
    (hg : constantCoeff g = 0) (k : ℕ) :
    coeff k (p.eval g) = ∑ n ∈ Finset.range (k + 1), coeff k (p.coeff n * g ^ n) := by
  rw [Polynomial.eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ (k + 1))),
    map_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun n _ hn ↦ ?_
  have hlt : k < n := by simp only [Finset.mem_range, not_lt] at hn; omega
  exact coeff_of_lt_order k
    ((Nat.cast_lt.mpr hlt).trans_le
      ((le_order_pow_of_constantCoeff_eq_zero n hg).trans
        (le_add_self.trans (le_order_mul (p.coeff n) (g ^ n)))))

end PowerSeries
