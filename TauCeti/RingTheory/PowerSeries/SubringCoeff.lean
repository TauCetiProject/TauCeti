/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.Algebra.Ring.TruncatedBinomial
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Power series with coefficients in a subring: division, expansion, and recurrences

Let `R` be a subring of a ring `S`, and let `D` be a power series over `S` with coefficients in
`R` whose first nonzero coefficient, in degree `m`, is `1`; that is, `D = Xᵐ u` with `u(0) = 1`.
If `F * D` has coefficients in `R`, then so does `F` (`PowerSeries.coeff_mem_of_coeff_mul_mem`):
the coefficients of `F` are solved for recursively from those of `F * D`.

This is how integrality of `q`-expansions passes through division by a modular form such as the
discriminant `Δ = q + ⋯`, whose `q`-expansion has integer coefficients.

A power series lies in the image of `PowerSeries.map f` exactly when each of its coefficients
lies in the range of `f` (`PowerSeries.mem_map_range`), so the same division statement applies
to images of power series over another ring.

Substituting `Xᵖ` for `X` (`PowerSeries.expand`) only spreads the coefficients out and inserts
zeros, so it neither creates nor destroys coefficients in `R`
(`PowerSeries.forall_coeff_expand_mem_iff`). This is how integrality of a `q`-expansion is
unchanged when it is read in a power of `q`, for instance at a multiple of the cusp width.

Taking roots behaves the same way once the exponent is invertible: if `g` has constant coefficient
`1`, `m` is a unit of `R`, and `g ^ m` has coefficients in `R`, then so does `g`
(`PowerSeries.coeff_mem_of_coeff_pow_mem`). For instance, the binomial `m`-th root of an integral
series with constant coefficient `1` has coefficients in `ℤ[1/m]`.

Similarly, if a power series `u ∈ S⟦X⟧` satisfies a polynomial recurrence `u = X * P(X, u)`
for a bivariate polynomial `P ∈ S[X][Y]` whose coefficients all lie in `R`, then every coefficient
of `u` lies in `R` (`PowerSeries.coeff_mem_subring_of_eq_X_mul_aeval`).

## Main results

* `PowerSeries.mem_map_range`: the range of `PowerSeries.map f` consists of the power series whose
  coefficients all lie in the range of `f`.
* `PowerSeries.coeff_map_mul_mem`: if the coefficients of `f` lie in a submodule over `R`, so do
  those of the product of `f` with a power series over `R`.
* `PowerSeries.coeff_mem_of_coeff_mul_mem`: if `F * D` and `D = Xᵐ u`, `u(0) = 1`, have
  coefficients in `R`, then so does `F`.
* `PowerSeries.forall_coeff_X_mul_mem_iff`: `X * φ` has coefficients in `R` if and only if `φ` does.
* `PowerSeries.forall_coeff_expand_mem_iff`: `expand p φ` has coefficients in `R` if and only if
  `φ` does.
* `PowerSeries.coeff_pow_mem_of_forall_lt`, `PowerSeries.coeff_pow_mem_of_two_le`: below degree
  `n`, and for `Y` without constant term in degree `n` from the square on, the coefficients of
  the powers of `Y` lie in `R` when those of `Y` below degree `n` do.
* `PowerSeries.coeff_mem_of_coeff_pow_mem`: if `g(0) = 1`, `m` is invertible in `R` and `g ^ m`
  has coefficients in `R`, then so does `g`.
* `PowerSeries.coeff_mem_subring_of_eq_X_mul_aeval`: if `u = X * P(X, u)` with `P` having
  coefficients in a subring `R`, then all coefficients of `u` lie in `R`.
* `PowerSeries.coeff_mem_of_coeff_add_sum_C_mul_pow_mem`: if `Y` has no constant term and
  `Y + ∑ aᵢ Y^(i + 2)` has coefficients in a subring containing every `aᵢ`, then so does `Y`.
* `PowerSeries.coeff_mem_of_one_add_pow_mul_pow_eq`: if `Y` has no constant term and
  `(1 + n ^ (j + 1) Y) ^ n = 1 + n ^ (j + 2) g` with `g` having coefficients in `R`, then so
  does `Y`.
-/

public section

namespace PowerSeries

/-- Multiplication by a power series over `R` preserves power series over an `R`-algebra whose
coefficients all lie in an `R`-submodule. This is `MvPowerSeries.coeff_map_mul_mem` in one
variable. -/
theorem coeff_map_mul_mem {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (g : R⟦X⟧)
    {f : A⟦X⟧} {S : Submodule R A} (hf : ∀ n, coeff n f ∈ S) (n : ℕ) :
    coeff n (map (algebraMap R A) g * f) ∈ S := by
  rw [coeff_def (Finsupp.single_eq_same (a := ()))]
  -- `PowerSeries.map` is `MvPowerSeries.map` for the index type `Unit` by definition
  exact MvPowerSeries.coeff_map_mul_mem g (fun α ↦ coeff_def (R := A) rfl ▸ hf (α ())) _

section Ring

variable {S : Type*} [Ring S] {R : Subring S}

/-- The range of `PowerSeries.map f` consists of the power series whose coefficients all lie in
the range of `f`. -/
theorem mem_map_range {T : Type*} [Ring T] (f : T →+* S) {p : S⟦X⟧} :
    p ∈ (map f).range ↔ ∀ n, coeff n p ∈ f.range := by
  refine ⟨fun ⟨q, hq⟩ n ↦ ⟨coeff n q, by rw [← hq, coeff_map]⟩, fun h ↦ ?_⟩
  choose g hg using h
  exact ⟨mk g, by ext n; simp [hg]⟩

/-- Multiplication by `X` preserves and reflects coefficients in a subring: it only shifts the
coefficients. -/
@[simp]
theorem forall_coeff_X_mul_mem_iff {φ : S⟦X⟧} :
    (∀ n, coeff n (X * φ) ∈ R) ↔ ∀ n, coeff n φ ∈ R := by
  refine ⟨fun h n ↦ by simpa [coeff_succ_X_mul] using h (n + 1), fun h n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul]; exact h n

/-- **Division by `Xᵐ u` with `u(0) = 1` preserves coefficients in a subring.** If `D` has
coefficients in `R`, vanishes below degree `m` and has coefficient `1` in degree `m`, and `F * D`
has coefficients in `R`, then `F` has coefficients in `R`. -/
theorem coeff_mem_of_coeff_mul_mem {m : ℕ} {F D : S⟦X⟧} (hD : ∀ i < m, coeff i D = 0)
    (hDm : coeff m D = 1) (hDR : ∀ i, coeff i D ∈ R) (hFD : ∀ n, coeff n (F * D) ∈ R) (n : ℕ) :
    coeff n F ∈ R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hmem : (n, m) ∈ Finset.antidiagonal (n + m) := Finset.mem_antidiagonal.mpr rfl
  have h := hFD (n + m)
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem, hDm, mul_one] at h
  -- every other term involves an earlier coefficient of `F` or a vanishing coefficient of `D`
  refine (add_mem_cancel_right (R.sum_mem fun p hp ↦ ?_)).mp h
  obtain ⟨hpne, hp⟩ := Finset.mem_erase.mp hp
  have hsum : p.1 + p.2 = n + m := Finset.mem_antidiagonal.mp hp
  rcases lt_trichotomy p.1 n with hlt | heq | hgt
  · exact R.mul_mem (ih _ hlt) (hDR _)
  · exact absurd (Prod.ext heq (by omega)) hpne
  · rw [hD _ (by omega), mul_zero]
    exact R.zero_mem

end Ring

/-- **Expansion preserves and reflects coefficients in a subring.** The coefficients of
`expand p φ`, the power series `φ` with `Xᵖ` substituted for `X`, all lie in a subring `R` if and
only if those of `φ` do. -/
@[simp]
theorem forall_coeff_expand_mem_iff {S : Type*} [CommRing S] {R : Subring S} {p : ℕ}
    (hp : p ≠ 0) {φ : S⟦X⟧} : (∀ n, coeff n (expand p hp φ) ∈ R) ↔ ∀ n, coeff n φ ∈ R := by
  refine ⟨fun h n ↦ by simpa using h (p * n), fun h n ↦ ?_⟩
  rw [coeff_expand]
  split_ifs
  · exact h _
  · exact R.zero_mem

/-- If the coefficients of `Y` below degree `n` lie in a subring `A`, so do those of every power
of `Y`. -/
theorem coeff_pow_mem_of_forall_lt {S : Type*} [CommRing S] {A : Subring S} {Y : S⟦X⟧} {n : ℕ}
    (hY : ∀ j < n, coeff j Y ∈ A) (k : ℕ) {i : ℕ} (hi : i < n) :
    coeff i (Y ^ k) ∈ A := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    refine A.sum_mem fun x hx ↦ A.mul_mem (ih ?_) (hY _ ?_)
    · have := Finset.mem_antidiagonal.mp hx
      omega
    · have := Finset.mem_antidiagonal.mp hx
      omega

/-- **Roots of principal units keep their coefficients in a subring where the exponent is a
unit.** If `g` has constant coefficient `1`, the natural number `m` has an inverse `r` in a
subring `R`, and `g ^ m` has coefficients in `R`, then so does `g`. In degree `n ≥ 1` the
coefficient of `g ^ m` is `m` times that of `g` plus a polynomial in the coefficients of `g`
below degree `n`, so the coefficients of `g` are solved for recursively. -/
theorem coeff_mem_of_coeff_pow_mem {S : Type*} [CommRing S] {R : Subring S} {g : S⟦X⟧}
    (hg : constantCoeff g = 1) {m : ℕ} {r : S} (hr : r ∈ R) (hrm : r * m = 1)
    (h : ∀ n, coeff n (g ^ m) ∈ R) (n : ℕ) : coeff n g ∈ R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases eq_or_ne n 0 with rfl | hn
  · rw [coeff_zero_eq_constantCoeff_apply, hg]
    exact R.one_mem
  set t : S⟦X⟧ := ((trunc n g : Polynomial S) : S⟦X⟧)
  have ht : ∀ j < n + 1, coeff j t ∈ R := fun j _ ↦ by
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hj
    exacts [ih j hj, R.zero_mem]
  have hc : coeff n g = r * (coeff n (g ^ m) - coeff n (t ^ m)) := by
    rw [coeff_pow_eq_coeff_trunc_pow_add g hn m, hg]
    linear_combination (-coeff n g) * hrm
  rw [hc]
  exact R.mul_mem hr (R.sub_mem (h n) (coeff_pow_mem_of_forall_lt ht m (Nat.lt_succ_self n)))

/-- If `Y` has no constant term and its coefficients below degree `n` lie in a subring `A`, then
for `k ≥ 2` the coefficient of `Y ^ k` in degree `n` lies in `A`: it only involves coefficients of
`Y` below degree `n`. -/
theorem coeff_pow_mem_of_two_le {S : Type*} [CommRing S] {A : Subring S} {Y : S⟦X⟧} {n : ℕ}
    (hY₀ : constantCoeff Y = 0) (hY : ∀ j < n, coeff j Y ∈ A)
    {k : ℕ} (hk : 2 ≤ k) : coeff n (Y ^ k) ∈ A := by
  rw [show k = (k - 1) + 1 by omega, pow_succ, coeff_mul]
  refine A.sum_mem fun x hx ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hx
  rcases Nat.eq_zero_or_pos x.2 with h2 | h2
  · rw [h2, coeff_zero_eq_constantCoeff_apply, hY₀, mul_zero]
    exact A.zero_mem
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, coeff_pow_eq_zero_of_lt hY₀ (by omega : 0 < k - 1), zero_mul]
    exact A.zero_mem
  exact A.mul_mem (coeff_pow_mem_of_forall_lt hY _ (by omega)) (hY _ (by omega))

/-- If `Y` has no constant term and `Y + ∑_{i ∈ s} aᵢ Y^(i + 2)`, with every `aᵢ` in a subring
`A`, has coefficients in `A`, then so does `Y`: the coefficient of `Y` in degree `n` is that of the
sum minus a combination of coefficients of powers `Y^(i + 2)` in degree `n`, which only involve
coefficients of `Y` below degree `n`. -/
theorem coeff_mem_of_coeff_add_sum_C_mul_pow_mem {S : Type*} [CommRing S] {A : Subring S}
    {Y : S⟦X⟧} (hY₀ : constantCoeff Y = 0) {s : Finset ℕ} {a : ℕ → S} (ha : ∀ i ∈ s, a i ∈ A)
    (h : ∀ n, coeff n (Y + ∑ i ∈ s, C (a i) * Y ^ (i + 2)) ∈ A) (n : ℕ) : coeff n Y ∈ A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hc : coeff n Y = coeff n (Y + ∑ i ∈ s, C (a i) * Y ^ (i + 2)) -
      ∑ i ∈ s, a i * coeff n (Y ^ (i + 2)) := by
    simp [coeff_C_mul]
  rw [hc]
  exact A.sub_mem (h n) (A.sum_mem fun i hi ↦
    A.mul_mem (ha i hi) (coeff_pow_mem_of_two_le hY₀ ih (by omega)))

/-- **Integrality of an `n`-th root of `1 + n ^ (j + 2) g`.** Let `Y` have no constant term and
satisfy `(1 + n ^ (j + 1) Y) ^ n = 1 + n ^ (j + 2) g`, where multiplication by `n` is injective.
If `g` has coefficients in a subring `R`, then so does `Y`: dividing the binomial expansion
`TauCeti.one_add_pow_mul_pow_eq` by `n ^ (j + 2)` gives
`Y + ∑_{i < n - 1} C(n, i + 2) n ^ (i (j + 1) + j) Y ^ (i + 2) = g`, which determines the
coefficients of `Y` recursively without any division. -/
theorem coeff_mem_of_one_add_pow_mul_pow_eq {S : Type*} [CommRing S] {R : Subring S} {n j : ℕ}
    (hn : IsLeftRegular (n : S⟦X⟧)) {Y g : S⟦X⟧} (hY₀ : constantCoeff Y = 0)
    (h : (1 + (n : S⟦X⟧) ^ (j + 1) * Y) ^ n = 1 + (n : S⟦X⟧) ^ (j + 2) * g)
    (hg : ∀ k, coeff k g ∈ R) (k : ℕ) : coeff k Y ∈ R := by
  rw [TauCeti.one_add_pow_mul_pow_eq] at h
  have hsum := hn.pow (j + 2) (add_left_cancel h)
  refine coeff_mem_of_coeff_add_sum_C_mul_pow_mem hY₀ (s := Finset.range (n - 1))
    (a := fun i ↦ ((n.choose (i + 2) * n ^ (i * (j + 1) + j) : ℕ) : S))
    (fun i _ ↦ natCast_mem R _) (fun m ↦ ?_) k
  simp only [map_natCast]
  exact hsum ▸ hg m

/-- If `u ∈ S⟦X⟧` satisfies `u = X * P(X, u)` for a bivariate polynomial `P ∈ S[X][Y]` whose
coefficients all lie in a subring `R ⊆ S`, then every coefficient of `u` lies in `R`. -/
theorem coeff_mem_subring_of_eq_X_mul_aeval {S : Type*} [CommRing S] {R : Subring S}
    {u : S⟦X⟧} {P : Polynomial (Polynomial S)} (hu : u = X * Polynomial.aeval u P)
    (hP : ∀ j i, (P.coeff j).coeff i ∈ R) (n : ℕ) : coeff n u ∈ R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · rw [hu, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
      exact R.zero_mem
    · have hcoeff := congrArg (coeff (m + 1)) hu
      rw [coeff_succ_X_mul, Polynomial.aeval_eq_sum_range, map_sum] at hcoeff
      rw [hcoeff]
      refine R.sum_mem fun j _ ↦ ?_
      rw [Algebra.smul_def, algebraMap_polynomial_powerSeries, coeff_mul]
      refine R.sum_mem fun p hp ↦ ?_
      rw [Polynomial.coeff_coe]
      exact R.mul_mem (hP j p.1)
        (coeff_pow_mem_of_forall_lt ih j
          (Nat.lt_succ_of_le (Finset.HasAntidiagonal.antidiagonal.snd_le hp)))

end PowerSeries
