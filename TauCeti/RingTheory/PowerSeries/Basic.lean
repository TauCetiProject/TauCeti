/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.LinearCombination

import Mathlib.Algebra.CharP.Algebra

/-!
# Complements on power series

Mathlib's `PowerSeries.constantCoeff` is the constant coefficient `S⟦X⟧ → S` as a ring
homomorphism. This file records it as a homomorphism of `A`-algebras for any commutative semiring
`A` over which `S` is an algebra: evaluation at `X = 0`. Since `C : R →+* R⟦X⟧` is injective,
`R⟦X⟧` also inherits characteristic `p` and characteristic zero from `R`. It also records how a
change of coefficients `map f` acts on the constant coefficient.

## Main definitions

* `PowerSeries.constantCoeffAlgHom A`: the constant coefficient `S⟦X⟧ →ₐ[A] S`.

## Main results

* `TauCeti.surjective_sum_mul_map_of_surjective_constantCoeff` lifts solvability of
  a finite sum of coefficient maps from the constant coefficient to the full power series.
* `TauCeti.eq_of_eq_add_C_mul_X_pow_mul`: for `d > 0`, the equation `D = B + a X ^ d D` has at
  most one solution `D`.
* `PowerSeries.constantCoeffAlgHom_comp_toAlgHom`: evaluation at `X = 0` is a retraction of the
  inclusion of constants.
* `PowerSeries.instCharP`, `PowerSeries.instCharZero`: `R⟦X⟧` inherits characteristic from `R`.
* `PowerSeries.constantCoeff_map`: a change of coefficients `map f` acts on the constant
  coefficient by `f`, as `MvPowerSeries.constantCoeff_map` does for multivariate power series.
* `PowerSeries.map_symm_map`, `PowerSeries.map_map_symm`: coefficientwise ring equivalences
  `map σ` and `map σ.symm` are mutually inverse.
* `PowerSeries.mk_mul_one_sub_X_eq`: if `b d + a (d + 1) = a d + c (d + 1)` for all integers `d`
  and `a`, `b` vanish at `d₀ - 1`, then the series of `a`, `b`, `c` from degree `d₀` satisfy
  `(1 - X) H_a = H_c - X H_b`.
* `PowerSeries.coeff_mul_of_ne_zero`: for `k ≠ 0`, the `Xᵏ`-coefficient of `f * g` is
  `f₀ * gₖ + fₖ * g₀ + Σ_{0 < i < k} fᵢ * g_{k - i}`.
* `PowerSeries.coeff_succ_mul_eq_add_sum`: the `Xⁿ⁺¹`-coefficient of `f * g` is
  `f₀ * gₙ₊₁ + Σ_{j ≤ n} fₙ₊₁₋ⱼ * gⱼ`.
* `PowerSeries.exists_degree_lt_coe_eq`: a power series whose coefficients vanish from `d₀` on is a
  polynomial of degree less than `d₀`.
* `PowerSeries.coeff_neg_X_pow_mul`: the `Xᵏ`-coefficient of `(-X) ^ n * f` is
  `(-1) ^ n * coeff (k - n) f` for `n ≤ k` and `0` otherwise.
* `PowerSeries.algebraMap_polynomial_powerSeries`: `algebraMap R[X] R⟦X⟧` is the canonical
  polynomial-to-power-series coercion.
* `Polynomial.coeff_coe_eq_zero_of_degree_lt`: a polynomial of degree less than `s`, viewed as a
  power series, has zero coefficients from `s` on.
* `Polynomial.coe_sum`, `Polynomial.smul_eq_coe_mul`, `Polynomial.coe_eq_sum_one_add_X_pow`:
  viewing polynomials as power series commutes with finite sums, a polynomial acts on power
  series by multiplication, and a polynomial expands in powers of `1 + X`.
-/

public section

open scoped PowerSeries

namespace TauCeti

open Finset Function

/-- A finite sum of coefficientwise ring endomorphisms with power-series multipliers is
surjective if its reduction on constant coefficients is surjective. -/
theorem surjective_sum_mul_map_of_surjective_constantCoeff {R ι : Type*} [Ring R]
    (s : Finset ι) (a : ι → R⟦X⟧) (τ : ι → R →+* R)
    (hlead : Surjective (fun x => ∑ i ∈ s, PowerSeries.constantCoeff (a i) * τ i x)) :
    Surjective (fun x => ∑ i ∈ s, a i * PowerSeries.map (τ i) x) := by
  classical
  intro b
  let lower (n : ℕ) (c : ℕ → R) : R :=
    ∑ i ∈ s, ∑ j ∈ range n, PowerSeries.coeff (n - j) (a i) * τ i (c j)
  let solve (n : ℕ) (c : ℕ → R) := surjInv hlead (PowerSeries.coeff n b - lower n c)
  let step (n : ℕ) (prev : ∀ j < n, R) : R :=
    solve n (fun j => if h : j < n then prev j h else 0)
  let c : ℕ → R := fun n => Nat.strongRecOn n step
  have hc_step (n : ℕ) : c n = solve n (fun j => if j < n then c j else 0) := by
    simpa only [c, step, dite_eq_ite] using Nat.strongRecOn_eq step n
  have hc (n : ℕ) : ∑ i ∈ s, PowerSeries.constantCoeff (a i) * τ i (c n) =
      PowerSeries.coeff n b - lower n c := by
    rw [hc_step]
    have h : lower n (fun j => if j < n then c j else 0) = lower n c := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
      simp [mem_range.mp hj]
    simpa only [solve, h] using
      rightInverse_surjInv hlead (PowerSeries.coeff n b - lower n c)
  refine ⟨PowerSeries.mk c, PowerSeries.ext fun n => ?_⟩
  have hmul (i : ι) :
      PowerSeries.coeff n (a i * PowerSeries.map (τ i) (PowerSeries.mk c)) =
        (∑ j ∈ range n, PowerSeries.coeff (n - j) (a i) * τ i (c j)) +
          PowerSeries.constantCoeff (a i) * τ i (c n) := by
    rw [PowerSeries.coeff_mul, ← Nat.sum_antidiagonal_swap,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [map_sum, hmul, sum_add_distrib, hc, lower]
  abel

/-- For `d > 0`, a power series `D` with `D = B + a X ^ d D` is determined by `B`, since the
coefficient of `X ^ n` in `a X ^ d D` uses only the coefficients of `D` below `n`. -/
theorem eq_of_eq_add_C_mul_X_pow_mul {R : Type*} [Semiring R] {B D₁ D₂ : R⟦X⟧} {a : R} {d : ℕ}
    (hd : 0 < d) (h₁ : D₁ = B + PowerSeries.C a * PowerSeries.X ^ d * D₁)
    (h₂ : D₂ = B + PowerSeries.C a * PowerSeries.X ^ d * D₂) : D₁ = D₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h₁, h₂]
    simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hdn
    · rw [ih (n - d) (by omega)]
    · rfl

end TauCeti

namespace PowerSeries

section ConstantCoeff

variable (A : Type*) {S : Type*} [CommSemiring A] [Semiring S] [Algebra A S]

/-- The constant coefficient `S⟦X⟧ → S`, that is, evaluation at `X = 0`, as a homomorphism of
`A`-algebras. -/
noncomputable def constantCoeffAlgHom : S⟦X⟧ →ₐ[A] S where
  toRingHom := constantCoeff
  commutes' a := by rw [RingHom.toFun_eq_coe, algebraMap_apply, constantCoeff_C]

variable {A}

@[simp]
theorem constantCoeffAlgHom_apply (f : S⟦X⟧) : constantCoeffAlgHom A f = constantCoeff f := (rfl)

/-- As a ring homomorphism, `PowerSeries.constantCoeffAlgHom` is `PowerSeries.constantCoeff`. -/
@[simp]
theorem constantCoeffAlgHom_toRingHom :
    (constantCoeffAlgHom A (S := S) : S⟦X⟧ →+* S) = constantCoeff :=
  (rfl)

/-- Evaluation at `X = 0` is a retraction of the inclusion of constants. -/
@[simp]
theorem constantCoeffAlgHom_comp_toAlgHom {S : Type*} [CommSemiring S] [Algebra A S] :
    (constantCoeffAlgHom A).comp (IsScalarTower.toAlgHom A S S⟦X⟧) = AlgHom.id A S :=
  AlgHom.ext fun s ↦ by simp

end ConstantCoeff

section Characteristic

variable {R : Type*} [Semiring R]

/-- Power series over a semiring of characteristic `p` have characteristic `p`. -/
instance instCharP (p : ℕ) [CharP R p] : CharP R⟦X⟧ p :=
  charP_of_injective_ringHom C_injective p

/-- Power series over a characteristic-zero semiring have characteristic zero. -/
instance instCharZero [CharZero R] : CharZero R⟦X⟧ :=
  charZero_of_injective_ringHom C_injective

end Characteristic

section Map

variable {R S : Type*} [Semiring R] [Semiring S]

/-- A change of coefficients `map f` acts on the constant coefficient by `f`. -/
@[simp]
theorem constantCoeff_map (f : R →+* S) (φ : R⟦X⟧) :
    constantCoeff (map f φ) = f (constantCoeff φ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

/-- Mapping by `σ.symm` after mapping by `σ` recovers the original power series. -/
@[simp]
theorem map_symm_map (σ : R ≃+* S) (f : R⟦X⟧) :
    map (σ.symm : S →+* R) (map (σ : R →+* S) f) = f :=
  ext fun n ↦ by simp

/-- Mapping by `σ` after mapping by `σ.symm` recovers the original power series. -/
@[simp]
theorem map_map_symm (σ : R ≃+* S) (f : S⟦X⟧) :
    map (σ : R →+* S) (map (σ.symm : S →+* R) f) = f :=
  ext fun n ↦ by simp

end Map

section OneSubX

variable {R : Type*} [CommRing R]

/-- If `b d + a (d + 1) = a d + c (d + 1)` for every integer `d`, and `a` and `b` vanish at
`d₀ - 1`, then the series of `a`, `b` and `c` starting in degree `d₀` satisfy
`(1 - X) H_a = H_c - X H_b`. This is the identity of Hilbert series obtained from exact sequences
`0 → K_d → M_d → M_{d+1} → C_{d+1} → 0`. -/
theorem mk_mul_one_sub_X_eq {a b c : ℤ → R} {d₀ : ℤ}
    (h : ∀ d, b d + a (d + 1) = a d + c (d + 1)) (ha : a (d₀ - 1) = 0) (hb : b (d₀ - 1) = 0) :
    mk (fun n : ℕ ↦ a (d₀ + n)) * (1 - X) =
      mk (fun n : ℕ ↦ c (d₀ + n)) - X * mk (fun n : ℕ ↦ b (d₀ + n)) := by
  ext n
  rw [mul_sub, mul_one, map_sub, map_sub]
  rcases n with _ | n
  · have h₀ := h (d₀ - 1)
    rw [sub_add_cancel, ha, hb] at h₀
    simp only [coeff_zero_mul_X, coeff_zero_X_mul, coeff_mk, Nat.cast_zero, add_zero]
    linear_combination h₀
  · have hn := h (d₀ + n)
    simp only [coeff_succ_mul_X, coeff_succ_X_mul, coeff_mk, Nat.cast_succ, ← add_assoc]
    linear_combination hn

end OneSubX

section Coeff

variable {R : Type*} [Semiring R]

/-- For `k ≠ 0`, the `Xᵏ`-coefficient of `f * g` splits into the two end terms `f₀ * gₖ` and
`fₖ * g₀` and the terms `fᵢ * g_{k - i}` with `0 < i < k`. -/
theorem coeff_mul_of_ne_zero (f g : R⟦X⟧) {k : ℕ} (hk : k ≠ 0) :
    coeff k (f * g) = constantCoeff f * coeff k g + coeff k f * constantCoeff g +
      ∑ i ∈ Finset.Ioo 0 k, coeff i f * coeff (k - i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ (Nat.pos_of_ne_zero hk), ← Finset.Ico_add_one_left_eq_Ioo]
  simp [add_right_comm]

/-- The `Xⁿ⁺¹`-coefficient of `f * g`, with the term `f₀ * gₙ₊₁` of the constant coefficient of
`f` split off: it is `f₀ * gₙ₊₁ + Σ_{j ≤ n} fₙ₊₁₋ⱼ * gⱼ`. -/
theorem coeff_succ_mul_eq_add_sum (f g : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (f * g) = coeff 0 f * coeff (n + 1) g +
      ∑ j ∈ Finset.range (n + 1), coeff (n + 1 - j) f * coeff j g := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff j f * coeff i g),
    Finset.sum_range_succ, Nat.sub_self, add_comm]

/-- A power series whose coefficients vanish from `d₀` on is a polynomial of degree less than `d₀`
(the zero polynomial if `d₀ = 0`). -/
theorem exists_degree_lt_coe_eq (f : R⟦X⟧) {d₀ : ℕ} (h : ∀ d ≥ d₀, coeff d f = 0) :
    ∃ p : Polynomial R, p.degree < d₀ ∧ (p : R⟦X⟧) = f := by
  refine ⟨trunc d₀ f, degree_trunc_lt _ _, ?_⟩
  ext d
  rw [Polynomial.coeff_coe, coeff_trunc]
  split_ifs with hd
  · rfl
  · exact (h d (not_lt.1 hd)).symm

end Coeff

section CoeffRing

variable {R : Type*} [Ring R]

/-- Coefficient of `(-X) ^ n * f` at degree `k`. -/
theorem coeff_neg_X_pow_mul (k n : ℕ) (f : R⟦X⟧) :
    coeff k ((-X : R⟦X⟧) ^ n * f) = (-1) ^ n * if n ≤ k then coeff (k - n) f else 0 := by
  rw [neg_eq_neg_one_mul, (Commute.one_left (X : R⟦X⟧)).neg_left.mul_pow, mul_assoc,
    ← map_one C, ← map_neg, ← map_pow, coeff_C_mul, coeff_X_pow_mul']

end CoeffRing

/-- Rewriting `algebraMap R[X] R⟦X⟧` as the canonical polynomial-to-power-series coercion. -/
@[simp]
theorem algebraMap_polynomial_powerSeries {R : Type*} [CommSemiring R] (p : Polynomial R) :
    algebraMap (Polynomial R) R⟦X⟧ p = (p : R⟦X⟧) := by
  simp [PowerSeries.algebraMap_apply']

end PowerSeries

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- A polynomial of degree less than `s`, viewed as a power series, has zero coefficients from
`s` on. -/
theorem coeff_coe_eq_zero_of_degree_lt {s : ℕ} {p : Polynomial R} {m : ℕ} (hp : p.degree < s)
    (hm : s ≤ m) : (p : PowerSeries R).coeff m = 0 := by
  rw [coeff_coe]
  exact coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast hm))

/-- A finite sum of polynomials, viewed as a power series, is the sum of the polynomials viewed as
power series. -/
@[simp, norm_cast]
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    ((∑ i ∈ s, f i : R[X]) : R⟦X⟧) = ∑ i ∈ s, (f i : R⟦X⟧) :=
  map_sum coeToPowerSeries.ringHom f s

/-- A polynomial acts on a power series by multiplication with the polynomial viewed as a power
series. -/
@[simp]
theorem smul_eq_coe_mul {R : Type*} [CommSemiring R] (p : R[X]) (φ : R⟦X⟧) :
    p • φ = (p : R⟦X⟧) * φ := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id,
    id_eq]

/-- Expanding a polynomial `P ∈ R[X]` in powers of `1 + X` inside `R⟦X⟧`, via `P.comp (X - 1)`. -/
theorem coe_eq_sum_one_add_X_pow {R : Type*} [CommRing R] (P : R[X]) :
    (P : R⟦X⟧) =
      ∑ n ∈ (P.comp (X - 1)).support,
        (P.comp (X - 1)).coeff n • (1 + PowerSeries.X : R⟦X⟧) ^ n := by
  have hP : P = (P.comp (X - 1)).comp (1 + X) := by
    rw [comp_assoc]
    simp [sub_comp]
  conv_lhs => rw [hP, (P.comp (X - 1)).as_sum_support_C_mul_X_pow]
  rw [sum_comp, coe_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [PowerSeries.smul_eq_C_mul]

end Polynomial
