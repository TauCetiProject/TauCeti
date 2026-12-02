/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Primitive
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Autonomous differential equations for formal power series

For an autonomous equation `y' = g(y)` with `y(0) = 0`, each successive coefficient of `y`
is determined by the lower ones. Over a `ℚ`-algebra the recurrence also gives existence,
without requiring the constant coefficient of `g` to be a unit.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- Over an additively torsion-free ring, two zero-constant solutions of `y' = g(y)` agree. -/
theorem eq_of_derivative_eq_subst [HasUniqueDiv R] {f g h : R⟦X⟧}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hdf : derivative f = h.subst f) (hdg : derivative g = h.subst g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp only [coeff_zero_eq_constantCoeff_apply, hf, hg]
    have he : X ^ (n + 1) ∣ f - g := X_pow_dvd_iff.mpr fun k hk ↦ by
      rw [map_sub, ih k hk, sub_self]
    have hz := X_pow_dvd_iff.mp (X_pow_dvd_subst_sub_subst hf he h) n n.lt_succ_self
    rw [map_sub, ← hdf, ← hdg, sub_eq_zero, coeff_derivative, coeff_derivative] at hz
    apply nsmul_right_injective (Nat.succ_ne_zero n)
    simpa only [nsmul_eq_mul, Nat.cast_succ, mul_comm ((n : R) + 1)] using hz

/-- Coefficients of the zero-constant solution of `y' = g(y)`: the coefficient at `n+1`
is computed using only the coefficients through degree `n`. -/
private noncomputable def odeCoeff [Algebra ℚ R] (g : R⟦X⟧) : ℕ → R
  | 0 => 0
  | n + 1 => coeff (n + 1) (primitive (g.subst
      (∑ i : Fin (n + 1), monomial (i : ℕ) (odeCoeff g i))))
termination_by n => n

/-- The autonomous differential equation `y' = g(y)` has a unique formal solution
with `y(0) = 0` over a commutative `ℚ`-algebra. -/
theorem existsUnique_zero_constant_derivative_eq_subst [Algebra ℚ R] (g : R⟦X⟧) :
    ∃! y : R⟦X⟧, constantCoeff y = 0 ∧ derivative y = g.subst y := by
  let y : R⟦X⟧ := mk (odeCoeff g)
  have hy : constantCoeff y = 0 := by simp [y, ← coeff_zero_eq_constantCoeff_apply, odeCoeff]
  have hfix : y = primitive (g.subst y) := by
    ext n
    rcases n with _ | n
    · simp [hy]
    let t : R⟦X⟧ := ∑ i : Fin (n + 1), monomial (i : ℕ) (odeCoeff g i)
    -- Substitution in degree `n` depends only on the truncation through degree `n`.
    have ht : X ^ (n + 1) ∣ y - t := X_pow_dvd_iff.mpr fun k hk ↦ by
      simp only [t, map_sub, sub_eq_zero, map_sum]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (n + 1))]
      · simp [y]
      · intro i _ hi
        rw [coeff_monomial, ite_eq_right (fun he ↦ hi (Fin.ext he.symm))]
      · simp
    have h := X_pow_dvd_iff.mp (X_pow_dvd_subst_sub_subst hy ht g) n n.lt_succ_self
    rw [map_sub, sub_eq_zero] at h
    have he : coeff (n + 1) y = coeff (n + 1) (primitive (g.subst t)) := by
      simp only [y, coeff_mk, odeCoeff, t]
    simpa only [coeff_succ_primitive, h] using he
  have hdy : derivative y = g.subst y := (eq_primitive_iff.mp hfix).1
  let : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  exact ⟨y, ⟨hy, hdy⟩, fun z hz ↦ eq_of_derivative_eq_subst hz.1 hy hz.2 hdy⟩

end PowerSeries
