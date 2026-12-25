/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPowerSeries.Substitution
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.RingTheory.MvPowerSeries.Rescale

/-!
# Integral `q`-shifts of the variables of a multivariate power series

For a unit `q` of a commutative semiring `R` and an integer vector `a`, the *`q`-shift* `σ^a` is the
ring endomorphism of `R⟦t⟧` that multiplies each variable `t i` by `q ^ a i`. Entries of `a` may be
negative, so `a ↦ σ^a` is an action of the additive group `σ → ℤ`. On coefficients `σ^a` multiplies
the coefficient of `t ^ n` by `q ^ (∑ i, a i * n i)`.

The `q`-shifts are the operators in which linear `q`-difference equations are written. The file
proves the uniqueness statement for the systems `f - σ_j f = c_j t_j σ^{a_j} f`, one equation for
each variable: if no `1 - q ^ n` with `n > 0` is a zero divisor, a solution is determined by its
constant coefficient.

## Main definitions

* `MvPowerSeries.torusScale q a`: the ring endomorphism `t i ↦ q ^ a i * t i`.

## Main results

* `MvPowerSeries.coeff_torusScale`, `MvPowerSeries.coeff_torusScale_eq_zpow_dotProduct`: the action
  on coefficients.
* `MvPowerSeries.torusScale_zero`, `MvPowerSeries.torusScale_torusScale`: the action of the
  additive group of integer vectors.
* `MvPowerSeries.sub_torusScale_single_eq_iff`: a first order `q`-difference equation as a recursion
  for the coefficients.
* `MvPowerSeries.eq_of_sub_torusScale_single_eq`: a solution of a first order `q`-difference
  system is determined by its constant coefficient.
-/

public section

namespace MvPowerSeries

open Finsupp

section CommSemiring

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The `q`-shift by an integer vector `a`: the ring endomorphism of the power series ring that
multiplies the variable `X i` by `q ^ a i`, for a unit `q`. -/
noncomputable def torusScale (q : Rˣ) (a : σ → ℤ) : MvPowerSeries σ R →+* MvPowerSeries σ R :=
  rescale fun i ↦ ((q ^ a i : Rˣ) : R)

theorem torusScale_def (q : Rˣ) (a : σ → ℤ) :
    torusScale q a = rescale fun i ↦ ((q ^ a i : Rˣ) : R) :=
  (rfl)

/-- The `q`-shift by `a` multiplies the coefficient of `X ^ n` by `q ^ (∑ i, a i * n i)`. -/
@[simp]
theorem coeff_torusScale (q : Rˣ) (a : σ → ℤ) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (torusScale q a f) = ((q ^ n.sum fun i m ↦ a i * m : Rˣ) : R) * coeff n f := by
  have h : q ^ (n.sum fun i m ↦ a i * m) = n.prod fun i m ↦ (q ^ a i) ^ m := by
    simp only [Finsupp.sum, Finsupp.prod, ← Finset.prod_zpow_eq_zpow_sum, zpow_mul, zpow_natCast]
  rw [torusScale_def, coeff_rescale, h]
  simp [Finsupp.prod, Units.coe_prod]

/-- In finitely many variables, the `q`-shift by `a` multiplies the coefficient of `X ^ n` by
`q ^ (a ⬝ᵥ n)`. -/
theorem coeff_torusScale_eq_zpow_dotProduct [Fintype σ] (q : Rˣ) (a : σ → ℤ)
    (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (torusScale q a f) = ((q ^ (a ⬝ᵥ fun i ↦ (n i : ℤ)) : Rˣ) : R) * coeff n f := by
  rw [coeff_torusScale, Finsupp.sum_fintype _ _ (by simp), dotProduct]

@[simp]
theorem constantCoeff_torusScale (q : Rˣ) (a : σ → ℤ) (f : MvPowerSeries σ R) :
    constantCoeff (torusScale q a f) = constantCoeff f :=
  constantCoeff_rescale _ f

@[simp]
theorem torusScale_C (q : Rˣ) (a : σ → ℤ) (r : R) : torusScale q a (C r) = C r :=
  rescale_C _ r

@[simp]
theorem torusScale_X (q : Rˣ) (a : σ → ℤ) (i : σ) :
    torusScale q a (X i) = C ((q ^ a i : Rˣ) : R) * X i :=
  rescale_X _ i

/-- The `q`-shift by the zero vector is the identity. -/
@[simp]
theorem torusScale_zero (q : Rˣ) : torusScale q (0 : σ → ℤ) = RingHom.id (MvPowerSeries σ R) := by
  ext
  simp

/-- Two `q`-shifts compose to the shift by the sum of the vectors. -/
@[simp]
theorem torusScale_torusScale (q : Rˣ) (a b : σ → ℤ) (f : MvPowerSeries σ R) :
    torusScale q a (torusScale q b f) = torusScale q (a + b) f := by
  ext n
  simp [add_mul, Finsupp.sum_add, zpow_add, mul_assoc]

/-- The `q⁻¹`-shift by `a` is the `q`-shift by `-a`. -/
theorem torusScale_inv_left (q : Rˣ) (a : σ → ℤ) :
    torusScale q⁻¹ a = (torusScale q (-a) : MvPowerSeries σ R →+* MvPowerSeries σ R) := by
  simp [torusScale_def]

/-- The `q`-shifts are natural in the coefficient ring. -/
theorem map_torusScale (φ : R →+* S) (q : Rˣ) (a : σ → ℤ) (f : MvPowerSeries σ R) :
    map φ (torusScale q a f) = torusScale (Units.map (φ : R →* S) q) a (map φ f) := by
  ext n
  simp [← map_zpow]

/-- The shift of the single variable `X j` multiplies the coefficient of `X ^ n` by `q ^ n j`. -/
theorem coeff_torusScale_single [DecidableEq σ] (q : Rˣ) (j : σ) (f : MvPowerSeries σ R)
    (n : σ →₀ ℕ) : coeff n (torusScale q (Pi.single j 1) f) = (q : R) ^ n j * coeff n f := by
  have h : (n.sum fun i m ↦ (Pi.single j 1 : σ → ℤ) i * m) = n j := by
    rw [Finsupp.sum, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  rw [coeff_torusScale, h, zpow_natCast, Units.val_pow_eq_pow_val]

end CommSemiring

section CommRing

variable {σ R : Type*} [CommRing R]

/-- The coefficients of the left hand side `f - σ_j f` of a first order `q`-difference equation. -/
theorem coeff_sub_torusScale_single [DecidableEq σ] (q : Rˣ) (j : σ) (f : MvPowerSeries σ R)
    (n : σ →₀ ℕ) :
    coeff n (f - torusScale q (Pi.single j 1) f) = (1 - (q : R) ^ n j) * coeff n f := by
  rw [map_sub, coeff_torusScale_single, sub_mul, one_mul]

/-- The first order `q`-difference equation `f - σ_j f = c X_j σ^a f` is a recursion for the
coefficients of `f` in the direction of the variable `X_j`. -/
theorem sub_torusScale_single_eq_iff [DecidableEq σ] {q : Rˣ} {j : σ} {c : R} {a : σ → ℤ}
    {f : MvPowerSeries σ R} :
    f - torusScale q (Pi.single j 1) f = C c * X j * torusScale q a f ↔
      ∀ m : σ →₀ ℕ, (1 - (q : R) ^ (m j + 1)) * coeff (single j 1 + m) f =
        c * coeff m (torusScale q a f) := by
  have hr (m : σ →₀ ℕ) : coeff (single j 1 + m) (C c * X j * torusScale q a f) =
      c * coeff m (torusScale q a f) := by
    rw [mul_assoc, coeff_C_mul, X_def, coeff_add_monomial_mul, one_mul]
  have hl (m : σ →₀ ℕ) : coeff (single j 1 + m) (f - torusScale q (Pi.single j 1) f) =
      (1 - (q : R) ^ (m j + 1)) * coeff (single j 1 + m) f := by
    simp [coeff_sub_torusScale_single, add_comm 1]
  refine ⟨fun h m ↦ by rw [← hl, h, hr], fun h ↦ ?_⟩
  ext n
  by_cases hj : n j = 0
  · -- Both sides vanish in the degrees that do not involve `X j`.
    have h0 : coeff n (C c * X j * torusScale q a f) = 0 :=
      X_dvd_iff.1 ((dvd_mul_left _ _).mul_right _) n hj
    simp [coeff_sub_torusScale_single, hj, h0]
  · obtain ⟨m, rfl⟩ : ∃ m, n = single j 1 + m :=
      le_iff_exists_add.1 (single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))
    rw [hl, hr, h]

/-- **Uniqueness for first order `q`-difference systems.** Suppose that no `1 - q ^ n` with `n > 0`
is a zero divisor. Then two solutions of the system `f - σ_j f = c_j X_j σ^{a_j} f`, one equation
for each variable `X_j`, are equal if they have the same constant coefficient. -/
theorem eq_of_sub_torusScale_single_eq [DecidableEq σ] {q : Rˣ}
    (hq : ∀ n, IsRegular (1 - (q : R) ^ (n + 1))) {c : σ → R} {a : σ → σ → ℤ}
    {f g : MvPowerSeries σ R}
    (hf : ∀ j, f - torusScale q (Pi.single j 1) f = C (c j) * X j * torusScale q (a j) f)
    (hg : ∀ j, g - torusScale q (Pi.single j 1) g = C (c j) * X j * torusScale q (a j) g)
    (h : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction hd : n.degree generalizing n with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff n).1 hd
    simpa using h
  | succ d ih =>
    -- The equation of a variable `X j` dividing `X ^ n` expresses the coefficient of `X ^ n`
    -- through the coefficient of `X ^ m`, where `n = m + single j 1`.
    obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
      by_contra! h0
      simp [show n = 0 from Finsupp.ext h0] at hd
    obtain ⟨m, rfl⟩ : ∃ m, n = single j 1 + m :=
      le_iff_exists_add.1 (single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))
    have hm : coeff m f = coeff m g := ih m (by simpa [add_comm 1] using hd)
    refine (hq (m j)).left ((sub_torusScale_single_eq_iff.1 (hf j) m).trans
      (Eq.trans ?_ (sub_torusScale_single_eq_iff.1 (hg j) m).symm))
    rw [coeff_torusScale, coeff_torusScale, hm]

end CommRing

end MvPowerSeries
