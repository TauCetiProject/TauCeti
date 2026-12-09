/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Ring.Finset

/-!
# Coefficients of finite products of power series

A power series with vanishing constant coefficient is a multiple of `X`, so a product of `n` such
series is a multiple of `X ^ n`, and its coefficient in degree `n` is the product of the linear
coefficients of the factors. This file records that computation, with an extra factor `g` in
front whose constant coefficient comes along:

`coeff |s| (g * ∏_{i ∈ s} f i) = g(0) * ∏_{i ∈ s} f i'(0)`

whenever every `f i` has zero constant coefficient. It is the "leading term" extraction behind
limit arguments such as the Weyl dimension formula, where a product of `|Φ⁺|` factors each of
order one is divided by another such product.

The coefficient of degree one of any finite product is the sum, over the factors, of the linear
coefficient of that factor times the constant coefficients of the others.

A product over a disjoint union `σ ⊕ τ`, whose factors come from two rings through coefficient
maps, has its coefficients given by a convolution over the antidiagonal.

Multiplying by a linear factor `X - a` shifts the coefficients: the coefficient of `(X - a) * q`
in degree `m + 1` is `coeff m q - a * coeff (m + 1) q`, and its constant coefficient is
`-(a * coeff 0 q)`.

Factors congruent to `1` modulo `X ^ (n + 1)` do not change the coefficient of degree `n`.
This also gives a finite-cutoff formula for products with many such factors.
When every factor is congruent to `1` modulo `X ^ n` with `n ≠ 0`, the coefficient of degree
`n` of the product is the sum of those of the factors.

Substituting `t = 1 - X` into `(1 - t ^ d) / (1 - t) = ∑_{j < d} t ^ j` gives a series with constant
coefficient `d` and twice its linear coefficient `-d (d - 1)`, which computes twice the linear
coefficient of a product of such factors. Doubling avoids dividing by `2`, so this holds over any
commutative ring.

## Main results

* `PowerSeries.coeff_card_mul_prod_of_constantCoeff_eq_zero`: the coefficient of
  `g * ∏_{i ∈ s} f i` in degree `|s|` is `constantCoeff g * ∏_{i ∈ s} coeff 1 (f i)` when each
  `f i` has zero constant coefficient.
* `PowerSeries.coeff_one_prod`: the linear coefficient of a finite product, a sum over the factors
  of the linear coefficient of one factor times the constant coefficients of the others.
* `PowerSeries.coeff_succ_X_sub_C_mul` and `PowerSeries.coeff_zero_X_sub_C_mul`: the coefficients
  of `(X - a) * q`.
* `PowerSeries.X_pow_dvd_prod_sub_one`: a finite product of factors congruent to `1` modulo
  `X ^ n` is congruent to `1` modulo `X ^ n`.
* `PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one`: factors congruent to `1` modulo
  `X ^ (n + 1)` do not affect the `n`-th coefficient of a finite product.
* `PowerSeries.coeff_prod_of_X_pow_dvd_sub_one`: when every factor is congruent to `1` modulo
  `X ^ n`, `n ≠ 0`, the `n`-th coefficient of a finite product is the sum of those of the factors.
* `PowerSeries.coeff_prod_one_sub_C_mul_X_pow_eq`: factors `1 - a X ^ e i` with `n < e i` do not
  affect the `n`-th coefficient of a finite product.
* `PowerSeries.prodOneSubCMulXPow`: the finite product of Euler denominators, with constant
  coefficient one and positive coefficients computed by `PowerSeries.coeff_prodOneSubCMulXPow`
  using the cutoff recursion `PowerSeries.prodOneSubCMulXPow_succ`.
* `PowerSeries.coeff_mul_prod_one_add_X_pow_of_lt`: multiplying by a finite product of factors
  `1 + X ^ d i` with `k < d i` does not change the `k`-th coefficient.
* `PowerSeries.coeff_prod_sum_type`: the coefficients of a product over `σ ⊕ τ` of mapped factors
  are a convolution over the antidiagonal.
* `PowerSeries.coeff_prod_eq_sum_sym`: the `n`-th coefficient of a finite product `∏ i ∈ s, f i`
  expressed as a sum over `s.sym n`.
* `PowerSeries.coeff_one_prod_sum_one_sub_X_pow_mul_two`: twice the linear coefficient of
  `∏_{i ∈ s} ∑_{j < dᵢ} (1 - X) ^ j` is `-(∏ dᵢ) ∑ (dᵢ - 1)`.
-/

public section

namespace PowerSeries

open Finset

variable {R : Type*} [CommSemiring R] {ι : Type*}

/-- **The lowest coefficient of a product of power series without constant term.** If each
`f i`, `i ∈ s`, has zero constant coefficient, then `g * ∏_{i ∈ s} f i` has order at least `|s|`,
and its coefficient in degree `|s|` is the constant coefficient of `g` times the product of the
linear coefficients of the `f i`. -/
theorem coeff_card_mul_prod_of_constantCoeff_eq_zero (s : Finset ι) {f : ι → R⟦X⟧}
    (hf : ∀ i ∈ s, constantCoeff (f i) = 0) (g : R⟦X⟧) :
    coeff s.card (g * ∏ i ∈ s, f i) = constantCoeff g * ∏ i ∈ s, coeff 1 (f i) := by
  -- Each factor is `f i = X * q i`, so the product is `X ^ |s| * (g * ∏ q i)`.
  choose! q hq using fun i hi ↦ X_dvd_iff.mpr (hf i hi)
  rw [prod_congr rfl hq, prod_mul_distrib, prod_const, mul_left_comm, coeff_X_pow_mul']
  simp only [le_rfl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul,
    map_prod]
  -- The linear coefficient of `f i = X * q i` is the constant coefficient of `q i`.
  exact congrArg _ <| prod_congr rfl fun i hi ↦ by
    rw [hq i hi, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]

/-- **The linear coefficient of a finite product.** The coefficient of `X` in `∏_{i ∈ s} f i` is
the sum over `i ∈ s` of the linear coefficient of `f i` times the constant coefficients of the
other factors. -/
theorem coeff_one_prod [DecidableEq ι] (s : Finset ι) (f : ι → R⟦X⟧) :
    coeff 1 (∏ i ∈ s, f i) = ∑ i ∈ s, coeff 1 (f i) * ∏ j ∈ s.erase i, constantCoeff (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a s ha ih =>
    rw [prod_insert ha, coeff_one_mul, ih, sum_insert ha, erase_insert ha, map_prod, sum_mul]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
      prod_insert fun h ↦ ha (mem_of_mem_erase h)]
    ring

/-- **The coefficients of a product over a disjoint union.** If the factors of a product over
`σ ⊕ τ` are the images of power series `f i` and `g j` under coefficient maps `φ` and `ψ`, then
the coefficient of `Xⁿ` is the convolution over the antidiagonal of the coefficients of
`∏ i, f i` and of `∏ j, g j`. -/
theorem coeff_prod_sum_type {A B : Type*} [CommSemiring A] [CommSemiring B] {σ τ : Type*}
    [Fintype σ] [Fintype τ] (φ : A →+* R) (ψ : B →+* R) (f : σ → A⟦X⟧) (g : τ → B⟦X⟧)
    (h : σ ⊕ τ → R⟦X⟧) (hf : ∀ i, h (.inl i) = map φ (f i)) (hg : ∀ j, h (.inr j) = map ψ (g j))
    (n : ℕ) :
    coeff n (∏ k, h k) = ∑ p ∈ antidiagonal n,
      φ (coeff p.1 (∏ i, f i)) * ψ (coeff p.2 (∏ j, g j)) := by
  simp only [Fintype.prod_sum_type, hf, hg, ← map_prod, coeff_mul, coeff_map]

/-- **Symmetric-power expansion of a product coefficient.** The `n`-th coefficient of a finite
product `∏ i ∈ s, f i` is the sum over `k ∈ s.sym n` of the product of the `Multiset.count i k`-th
coefficients of the factors `f i`. -/
theorem coeff_prod_eq_sum_sym [DecidableEq ι] (s : Finset ι) (f : ι → R⟦X⟧) (n : ℕ) :
    coeff n (∏ i ∈ s, f i) =
      ∑ k ∈ s.sym n, ∏ i ∈ s, coeff (Multiset.count i (k : Multiset ι)) (f i) := by
  have hs : ((univ : Finset s).map (Function.Embedding.subtype (· ∈ s))).sym n = s.sym n := by
    congr 1
    ext a
    simp
  rw [coeff_prod, ← hs, Finset.sym_map, Finset.sym_univ, Finset.sum_map,
    ← Finset.sum_coe_sort (s.finsuppAntidiag n)]
  refine (Equiv.sum_comp (s.finsuppAntidiagEquiv n).symm
    (fun l : s.finsuppAntidiag n ↦ ∏ i ∈ s, coeff (l.val i) (f i))).symm.trans ?_
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.prod_attach s, ← Finset.prod_attach s]
  refine prod_congr rfl fun i _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [Finset.finsuppAntidiagEquiv_symm_apply_apply, Sym.coe_map]
  congr 2
  exact (Multiset.count_map_eq_count' _ _
    (Function.Embedding.subtype (· ∈ s)).injective i).symm

/-- Multiplying a power series by a finite product of factors `1 + X ^ d i` with `k < d i`
does not change the `k`-th coefficient. -/
theorem coeff_mul_prod_one_add_X_pow_of_lt {k : ℕ} {t : Finset ι} {d : ι → ℕ}
    (ht : ∀ i ∈ t, k < d i) (f : R⟦X⟧) :
    coeff k (f * ∏ i ∈ t, (1 + (X : R⟦X⟧) ^ d i)) = coeff k f := by
  classical
  induction t using Finset.induction_on generalizing f with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc, ih (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)),
      mul_add, mul_one, map_add, coeff_mul_X_pow',
      ite_eq_right (Nat.not_le.mpr (ht a (Finset.mem_insert_self a t))), add_zero]

section Ring

variable {R : Type*} [Ring R]

/-- The coefficients of `(X - a) * q` in positive degree. This is the power series counterpart of
`Polynomial.coeff_X_sub_C_mul`. -/
@[simp]
theorem coeff_succ_X_sub_C_mul (a : R) (q : R⟦X⟧) (m : ℕ) :
    coeff (m + 1) ((X - C a) * q) = coeff m q - a * coeff (m + 1) q := by
  rw [sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul]

/-- The constant coefficient of `(X - a) * q`. It is not a `simp` lemma, since `simp` rewrites
`coeff 0` to `constantCoeff`. -/
theorem coeff_zero_X_sub_C_mul (a : R) (q : R⟦X⟧) :
    coeff 0 ((X - C a) * q) = -(a * coeff 0 q) := by
  rw [sub_mul, map_sub, coeff_zero_X_mul, coeff_C_mul, zero_sub]

end Ring

section CommRing

variable {R : Type*} [CommRing R] {ι : Type*}

/-- A finite product of power series congruent to `1` modulo `X ^ n` is congruent to `1` modulo
`X ^ n`. -/
theorem X_pow_dvd_prod_sub_one {s : Finset ι} {g : ι → R⟦X⟧} {n : ℕ}
    (h : ∀ i ∈ s, X ^ n ∣ g i - 1) : X ^ n ∣ ∏ i ∈ s, g i - 1 := by
  refine prod_induction g (fun a ↦ X ^ n ∣ a - 1) (fun a b ha hb ↦ ?_) (by simp) h
  have := dvd_add (dvd_mul_of_dvd_right hb a) ha
  rwa [mul_sub_one, sub_add_sub_cancel] at this

/-- **Finite cutoff.** Factors congruent to `1` modulo `X ^ (n + 1)` do not change the `n`-th
coefficient of a finite product. -/
theorem coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one [DecidableEq ι] {s t : Finset ι}
    (hts : t ⊆ s) {g : ι → R⟦X⟧} {n : ℕ} (h : ∀ i ∈ s \ t, X ^ (n + 1) ∣ g i - 1) :
    coeff n (∏ i ∈ s, g i) = coeff n (∏ i ∈ t, g i) := by
  obtain ⟨q, hq⟩ := X_pow_dvd_prod_sub_one h
  rw [← prod_sdiff hts, sub_eq_iff_eq_add.1 hq, add_mul, one_mul, map_add, mul_assoc,
    coeff_X_pow_mul']
  simp

/-- **Congruent factors add up.** If every factor of a finite product is congruent to `1` modulo
`X ^ n` with `n ≠ 0`, the `n`-th coefficient of the product is the sum of the `n`-th coefficients
of the factors. -/
theorem coeff_prod_of_X_pow_dvd_sub_one {s : Finset ι} {g : ι → R⟦X⟧} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ i ∈ s, X ^ n ∣ g i - 1) :
    coeff n (∏ i ∈ s, g i) = ∑ i ∈ s, coeff n (g i) := by
  obtain ⟨f, hf⟩ := Finset.sq_dvd_prod_sub_one_sub_sum_add_card s h
  have hc := congrArg (coeff n) hf
  rw [← pow_mul, mul_two, coeff_X_pow_mul', ← map_natCast (C (R := R)), map_add, coeff_C] at hc
  simpa [coeff_one, hn, sub_eq_zero] using hc

/-- Factors `1 - a X ^ e i` with `n < e i` do not change the `n`-th coefficient of a finite product
of such factors. -/
theorem coeff_prod_one_sub_C_mul_X_pow_eq [DecidableEq ι] (a : R) (e : ι → ℕ) {n : ℕ}
    {s t : Finset ι} (hts : t ⊆ s) (h : ∀ i ∈ s \ t, n < e i) :
    coeff n (∏ i ∈ s, (1 - C a * X ^ e i)) = coeff n (∏ i ∈ t, (1 - C a * X ^ e i)) := by
  refine coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one hts fun i hi ↦ ?_
  rw [sub_sub_cancel_left, dvd_neg]
  exact (pow_dvd_pow X (h i hi)).mul_left _

/-- The product of the Euler denominators `1 - C (a d) * X ^ d` for `1 ≤ d ≤ N`. -/
noncomputable def prodOneSubCMulXPow (N : ℕ) (a : ℕ → R) : R⟦X⟧ :=
  ∏ d ∈ Ioc 0 N, (1 - C (a d) * X ^ d)

/-- The finite Euler denominator product is the product over the positive indices up to `N`. -/
theorem prodOneSubCMulXPow_eq_prod (N : ℕ) (a : ℕ → R) :
    prodOneSubCMulXPow N a = ∏ d ∈ Ioc 0 N, (1 - C (a d) * X ^ d) := by
  rw [prodOneSubCMulXPow]

/-- At cutoff zero the Euler denominator product is empty. -/
@[simp] theorem prodOneSubCMulXPow_zero (a : ℕ → R) : prodOneSubCMulXPow 0 a = 1 := by
  rw [prodOneSubCMulXPow_eq_prod, Ioc_self, prod_empty]

/-- Increasing the cutoff appends the Euler denominator at the new index. -/
theorem prodOneSubCMulXPow_succ (n : ℕ) (a : ℕ → R) :
    prodOneSubCMulXPow (n + 1) a =
      (1 - C (a (n + 1)) * X ^ (n + 1)) * prodOneSubCMulXPow n a := by
  simp only [prodOneSubCMulXPow_eq_prod, prod_Ioc_succ_top (Nat.zero_le n), mul_comm]

-- Prefer specialized simp rules, such as the constant coefficient computation below.
/-- Mapping a finite Euler denominator product sends each denominator through the map. -/
@[simp low] theorem map_prodOneSubCMulXPow {S F : Type*} [CommMonoid S]
    [FunLike F R⟦X⟧ S] [MonoidHomClass F R⟦X⟧ S] (f : F) (N : ℕ) (a : ℕ → R) :
    f (prodOneSubCMulXPow N a) = ∏ d ∈ Ioc 0 N, f (1 - C (a d) * X ^ d) := by
  rw [prodOneSubCMulXPow_eq_prod, map_prod]

/-- The Euler denominator product `prodOneSubCMulXPow N a` has constant coefficient one. -/
@[simp] theorem constantCoeff_prodOneSubCMulXPow (N : ℕ) (a : ℕ → R) :
    constantCoeff (prodOneSubCMulXPow N a) = 1 := by
  rw [map_prodOneSubCMulXPow]
  exact prod_eq_one fun d hd ↦ by simp [(mem_Ioc.mp hd).1.ne']

/-- Euler denominator factors above degree `n` do not affect the coefficient of degree `n`. -/
theorem coeff_prodOneSubCMulXPow_cutoff {N n : ℕ} (hN : n ≤ N) (a : ℕ → R) :
    coeff n (prodOneSubCMulXPow N a) = coeff n (prodOneSubCMulXPow n a) := by
  simp only [prodOneSubCMulXPow_eq_prod]
  apply coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Ioc_subset_Ioc_right hN)
  intro d hd
  have hd' : n + 1 ≤ d := by grind
  simpa using (pow_dvd_pow (X : R⟦X⟧) hd').mul_left (C (a d))

/-- At a positive index `n ≤ N`, the coefficient of `prodOneSubCMulXPow N a` is the contribution
from indices strictly below `n` minus the coordinate `a n`. -/
theorem coeff_prodOneSubCMulXPow (N n : ℕ) (hn : 0 < n) (hN : n ≤ N) (a : ℕ → R) :
    coeff n (prodOneSubCMulXPow N a) = coeff n (prodOneSubCMulXPow (n - 1) a) - a n := by
  rw [coeff_prodOneSubCMulXPow_cutoff hN]
  have hprod := prodOneSubCMulXPow_succ (n - 1) a
  rw [Nat.sub_add_cancel hn] at hprod
  rw [hprod, sub_mul, map_sub]
  have hterm : C (a n) * X ^ n * prodOneSubCMulXPow (n - 1) a =
      (C (a n) * prodOneSubCMulXPow (n - 1) a) * X ^ n := by ac_rfl
  rw [hterm]
  simp [coeff_mul_X_pow', coeff_zero_eq_constantCoeff]

/-- The Euler denominator product depends only on the coordinates in `Finset.Ioc 0 N`. -/
theorem prodOneSubCMulXPow_congr (N : ℕ) {a b : ℕ → R}
    (h : ∀ d ∈ Ioc 0 N, a d = b d) : prodOneSubCMulXPow N a = prodOneSubCMulXPow N b :=
  prod_congr rfl fun d hd ↦ by rw [h d hd]

/-- The coefficientwise product of the Euler denominators `1 - C (a d) * X ^ d`, over
all positive integers `d`. Each coefficient is computed by a finite product. -/
noncomputable def eulerDenominator (a : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff n (prodOneSubCMulXPow n a)

/-- The coefficient of degree `n` in the Euler denominator product is computed by any
partial product with cutoff at least `n`. -/
theorem coeff_eulerDenominator {N n : ℕ} (hN : n ≤ N) (a : ℕ → R) :
    coeff n (eulerDenominator a) = coeff n (prodOneSubCMulXPow N a) := by
  rw [eulerDenominator, coeff_mk, coeff_prodOneSubCMulXPow_cutoff hN]

/-- The Euler denominator product has constant coefficient one. -/
@[simp] theorem constantCoeff_eulerDenominator (a : ℕ → R) :
    constantCoeff (eulerDenominator a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_eulerDenominator (N := 0) le_rfl,
    coeff_zero_eq_constantCoeff, constantCoeff_prodOneSubCMulXPow]

/-- Applying a ring map to an Euler denominator product maps each coordinate. -/
@[simp] theorem map_eulerDenominator {S : Type*} [CommRing S] (f : R →+* S) (a : ℕ → R) :
    PowerSeries.map f (eulerDenominator a) = eulerDenominator (f ∘ a) := by
  ext n
  rw [coeff_map, coeff_eulerDenominator le_rfl, coeff_eulerDenominator le_rfl, ← coeff_map,
    map_prodOneSubCMulXPow, prodOneSubCMulXPow_eq_prod]
  simp

/-- Substitution `X ↦ X ^ p` moves each Euler denominator to the index multiplied by `p`. -/
theorem expand_eulerDenominator {p : ℕ} (hp : p ≠ 0) (a : ℕ → R) :
    expand p hp (eulerDenominator a) =
      eulerDenominator (fun d ↦ if p ∣ d then a (d / p) else 0) := by
  have hp₀ := Nat.pos_of_ne_zero hp
  apply PowerSeries.ext
  intro n
  have hcoeff : coeff n (expand p hp (eulerDenominator a)) =
      coeff n (expand p hp (prodOneSubCMulXPow (n / p) a)) := by
    simp only [coeff_expand, coeff_eulerDenominator le_rfl]
  rw [hcoeff, coeff_eulerDenominator le_rfl]
  congr 1
  simp only [prodOneSubCMulXPow_eq_prod, map_prod, map_sub, map_one, map_mul, map_pow,
    expand_C, expand_X, ← pow_mul]
  have himage : (Ioc 0 (n / p)).image (p * ·) = (Ioc 0 n).filter (p ∣ ·) := by
    ext d
    simp only [mem_image, mem_Ioc, mem_filter]
    constructor
    · rintro ⟨e, ⟨he, hen⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hp₀ he, by simpa [Nat.mul_comm] using
        (Nat.le_div_iff_mul_le hp₀).mp hen⟩, dvd_mul_right p e⟩
    · rintro ⟨⟨hd, hdn⟩, e, rfl⟩
      exact ⟨e, ⟨Nat.pos_of_mul_pos_left hd, (Nat.le_div_iff_mul_le hp₀).mpr
        (by simpa [Nat.mul_comm] using hdn)⟩, rfl⟩
  rw [← prod_filter_of_ne (s := Ioc 0 n)
    (f := fun d ↦ 1 - C (if p ∣ d then a (d / p) else 0) * X ^ d) (p := (p ∣ ·)) (by
    intro d _ hd
    by_contra hn
    simp [hn] at hd), ← himage, prod_image (fun d _ e _ h ↦ Nat.eq_of_mul_eq_mul_left hp₀ h)]
  exact prod_congr rfl fun d _ ↦ by
    simp [Nat.mul_div_cancel_left _ hp₀]

/-- After the substitution `t = 1 - X`, the factor `(1 - t ^ d) / (1 - t) = ∑_{j < d} t ^ j` has
constant coefficient `d` and twice its linear coefficient is `-d (d - 1)`, so twice the linear
coefficient of the product of these factors is `-(∏ dᵢ) ∑ (dᵢ - 1)`. Doubling avoids dividing by
`2`, so this holds over any commutative ring. -/
theorem coeff_one_prod_sum_one_sub_X_pow_mul_two (s : Finset ι) (d : ι → ℕ) :
    coeff 1 (∏ i ∈ s, ∑ j ∈ range (d i), (1 - X : R⟦X⟧) ^ j) * 2 =
      -((∏ i ∈ s, (d i : R)) * ∑ i ∈ s, ((d i : R) - 1)) := by
  classical
  have hc (k : ℕ) : constantCoeff (∑ j ∈ range k, (1 - X : R⟦X⟧) ^ j) = k := by simp
  rw [coeff_one_prod, sum_mul, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [hc, map_sum, coeff_one_pow, map_sub, coeff_one, coeff_one_X, map_one,
    constantCoeff_X, sub_zero, one_pow, one_ne_zero, ite_false, zero_sub, mul_neg, mul_one,
    sum_neg_distrib]
  rw [← mul_prod_erase s (fun j ↦ (d j : R)) hi]
  linear_combination (-(∏ j ∈ s.erase i, (d j : R))) * sum_range_natCast_mul_two (R := R) (d i)

end CommRing

end PowerSeries
