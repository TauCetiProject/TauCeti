/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The solution of the formal Lagrange equation

For every power series `φ` over a commutative ring, `PowerSeries.lagrangeSolution φ` is the
unique solution of `f = X * φ.subst f`. No invertibility or characteristic hypothesis is needed.
The solution is defined coefficientwise by iteration from zero: the coefficient of degree `n`
stabilizes after `n + 1` steps, because multiplication by `X` raises the precision of a
substitution congruence by one.

The solution commutes with coefficient ring homomorphisms. When `φ * ψ = 1`, it is the
compositional inverse of `X * ψ`, connecting implicit equations to series reversion.

## References

* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, Theorem 1.2.4.
* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), Theorem 2.1.1.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The solution of `f = X * φ.subst f`, obtained by iterating from zero and taking the
stabilized coefficient in each degree. -/
noncomputable def lagrangeSolution (φ : R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ coeff n ((fun f : R⟦X⟧ ↦ X * φ.subst f)^[n + 1] 0)

/-- The degree-`n` coefficient of the solution is already determined by `n + 1` iterations. -/
theorem coeff_lagrangeSolution (φ : R⟦X⟧) (n : ℕ) :
    coeff n (lagrangeSolution φ) =
      coeff n ((fun f : R⟦X⟧ ↦ X * φ.subst f)^[n + 1] 0) := by
  simp [lagrangeSolution]

-- A proof-local name for the very same iterates used in `coeff_lagrangeSolution`.
private noncomputable def lagrangeIterate (φ : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  (fun f : R⟦X⟧ ↦ X * φ.subst f)^[n] 0

private theorem coeff_lagrangeSolution_iterate (φ : R⟦X⟧) (n : ℕ) :
    coeff n (lagrangeSolution φ) = coeff n (lagrangeIterate φ (n + 1)) := by
  simpa only [lagrangeIterate] using coeff_lagrangeSolution φ n

private theorem lagrangeIterate_succ (φ : R⟦X⟧) (n : ℕ) :
    lagrangeIterate φ (n + 1) = X * φ.subst (lagrangeIterate φ n) := by
  simp [lagrangeIterate, Function.iterate_succ_apply']

private theorem constantCoeff_lagrangeIterate (φ : R⟦X⟧) (n : ℕ) :
    constantCoeff (lagrangeIterate φ n) = 0 := by
  cases n with
  | zero => simp [lagrangeIterate]
  | succ n => simp [lagrangeIterate_succ]

-- One step of the Lagrange iteration raises the precision of a congruence by one.
private theorem X_pow_succ_dvd_X_mul_subst_sub {φ f g : R⟦X⟧} {n : ℕ}
    (hf : constantCoeff f = 0) (h : X ^ n ∣ f - g) :
    X ^ (n + 1) ∣ X * φ.subst f - X * φ.subst g := by
  rw [← mul_sub, pow_succ']
  exact mul_dvd_mul_left X (X_pow_dvd_subst_sub_subst hf h φ)

private theorem lagrangeIterate_stable (φ : R⟦X⟧) (n i j : ℕ) (hi : n ≤ i) (hj : n ≤ j) :
    X ^ n ∣ lagrangeIterate φ i - lagrangeIterate φ j := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : j ≠ 0)
    rw [lagrangeIterate_succ, lagrangeIterate_succ]
    exact X_pow_succ_dvd_X_mul_subst_sub
      (constantCoeff_lagrangeIterate φ i) (ih i j (by omega) (by omega))

private theorem lagrangeSolution_approx (φ : R⟦X⟧) (n : ℕ) :
    X ^ n ∣ lagrangeSolution φ - lagrangeIterate φ n := by
  refine X_pow_dvd_iff.mpr fun m hm ↦ ?_
  rw [map_sub, coeff_lagrangeSolution_iterate, sub_eq_zero]
  exact coeff_eq_of_X_pow_dvd_sub
    (lagrangeIterate_stable φ (m + 1) (m + 1) n le_rfl (by omega)) (by omega)

/-- The Lagrange solution has constant coefficient zero. -/
@[simp]
theorem constantCoeff_lagrangeSolution (φ : R⟦X⟧) :
    constantCoeff (lagrangeSolution φ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lagrangeSolution]
  simp

/-- The Lagrange solution satisfies its defining implicit equation. -/
theorem lagrangeSolution_eq (φ : R⟦X⟧) :
    lagrangeSolution φ = X * φ.subst (lagrangeSolution φ) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    have h := X_pow_succ_dvd_X_mul_subst_sub (φ := φ)
      (constantCoeff_lagrangeSolution φ) (lagrangeSolution_approx φ (n + 1))
    have hc := coeff_eq_of_X_pow_dvd_sub h (Nat.lt_succ_self (n + 1))
    rw [← lagrangeIterate_succ] at hc
    rw [coeff_lagrangeSolution_iterate]
    exact hc.symm

/-- Every solution of the Lagrange equation equals `lagrangeSolution φ`.
The equation itself forces its constant coefficient to vanish. -/
theorem eq_lagrangeSolution {φ f : R⟦X⟧} (h : f = X * φ.subst f) :
    f = lagrangeSolution φ := by
  have hf : constantCoeff f = 0 := by simpa using congrArg constantCoeff h
  have hdvd : ∀ n, X ^ n ∣ f - lagrangeIterate φ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [lagrangeIterate_succ]
      conv_rhs => lhs; rw [h]
      exact X_pow_succ_dvd_X_mul_subst_sub hf ih
  ext n
  rw [coeff_lagrangeSolution_iterate]
  exact coeff_eq_of_X_pow_dvd_sub (hdvd (n + 1)) n.lt_succ_self

/-- A series is the Lagrange solution precisely when it satisfies the implicit equation. -/
theorem eq_lagrangeSolution_iff (φ f : R⟦X⟧) :
    f = lagrangeSolution φ ↔ f = X * φ.subst f := by
  constructor
  · rintro rfl
    exact lagrangeSolution_eq φ
  · exact eq_lagrangeSolution

/-- The linear coefficient of the solution is the constant coefficient of `φ`. -/
@[simp]
theorem coeff_one_lagrangeSolution (φ : R⟦X⟧) :
    coeff 1 (lagrangeSolution φ) = constantCoeff φ := by
  conv_lhs => rw [lagrangeSolution_eq]
  rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_subst_of_constantCoeff_zero' (constantCoeff_lagrangeSolution φ)]
  simp

/-- A constant kernel `c` has solution `c * X`. -/
@[simp]
theorem lagrangeSolution_C (c : R) : lagrangeSolution (C c) = C c * X := by
  symm
  apply eq_lagrangeSolution
  rw [subst_C, ← C_apply, mul_comm]

/-- The zero kernel has zero Lagrange solution. -/
@[simp]
theorem lagrangeSolution_zero : lagrangeSolution (0 : R⟦X⟧) = 0 := by
  simpa using lagrangeSolution_C (0 : R)

/-- The unit kernel has Lagrange solution `X`. -/
@[simp]
theorem lagrangeSolution_one : lagrangeSolution (1 : R⟦X⟧) = X := by
  simpa using lagrangeSolution_C (1 : R)

/-- A numeral kernel `n` has Lagrange solution `n * X`. -/
@[simp]
theorem lagrangeSolution_ofNat (n : ℕ) [n.AtLeastTwo] :
    lagrangeSolution (ofNat(n) : R⟦X⟧) = ofNat(n) * X := by
  simpa only [map_ofNat] using lagrangeSolution_C (ofNat(n) : R)

/-- The Lagrange solution commutes with every coefficient ring homomorphism. -/
@[simp]
theorem map_lagrangeSolution {S : Type*} [CommRing S] (g : R →+* S) (φ : R⟦X⟧) :
    map g (lagrangeSolution φ) = lagrangeSolution (map g φ) := by
  apply eq_lagrangeSolution
  have h := congrArg (map g) (lagrangeSolution_eq φ)
  rw [map_mul, map_X] at h
  exact h.trans (congrArg (fun f : S⟦X⟧ ↦ X * f)
    (map_subst (h := g) (.of_constantCoeff_zero' (constantCoeff_lagrangeSolution φ)) φ))

/-- If `φ * ψ = 1`, the Lagrange solution is the compositional inverse of `X * ψ`. -/
theorem lagrangeSolution_eq_substInvOfIsUnit {φ ψ : R⟦X⟧} (h : φ * ψ = 1) :
    lagrangeSolution φ = substInvOfIsUnit (X * ψ) (by
      simpa only [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] using
        isUnit_constantCoeff ψ (.of_mul_eq_one_right φ h)) := by
  have hs : HasSubst (lagrangeSolution φ) :=
    .of_constantCoeff_zero' (constantCoeff_lagrangeSolution φ)
  apply eq_substInvOfIsUnit_of_subst_eq_X (X * ψ) (by simp) _ hs
  rw [subst_mul hs, subst_X hs]
  conv_lhs => lhs; rw [lagrangeSolution_eq]
  rw [mul_assoc, ← subst_mul hs, h, subst_one, mul_one]

end PowerSeries
