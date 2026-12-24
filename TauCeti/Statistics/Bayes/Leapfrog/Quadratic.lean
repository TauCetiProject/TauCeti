/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import TauCeti.Statistics.Bayes.Leapfrog
import Mathlib.Tactic.Module

/-!
# The leapfrog step for a quadratic potential

For a symmetric operator `A` of a real inner product space, the potential `U q = ⟪q, A q⟫ / 2` has
gradient `A`. The leapfrog step `leapfrogStep A h` does not conserve the Hamiltonian
`U q + ‖p‖² / 2`, but it conserves exactly the **modified energy**

  `‖p‖² / 2 + ⟪q, A q⟫ / 2 - h² / 8 * ‖A q‖²`,

for every step size `h`. So the energy error after any number of steps is `h² / 8` times the change
of `‖A q‖²`; it does not accumulate.

## Main definitions

* `TauCeti.quadraticModifiedEnergy A h`: the modified energy of the leapfrog step with step size `h`
  for the operator `A`.

## Main results

* `TauCeti.quadraticModifiedEnergy_leapfrogStep`,
  `TauCeti.quadraticModifiedEnergy_iterate_leapfrogStep`: the modified energy is conserved by
  leapfrog steps when `A` is symmetric.
* `TauCeti.hamiltonian_iterate_leapfrogStep_sub`: the energy error of `n` leapfrog steps.

## References

* N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo
  method*, Acta Numerica 27 (2018), Proposition 4.1. For the harmonic oscillator on `ℝ` the level
  sets of the modified energy are the invariant ellipses (4.10), stated there for stable step sizes.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **modified energy** `‖p‖² / 2 + ⟪q, A q⟫ / 2 - h² / 8 * ‖A q‖²` of the leapfrog step with
step size `h` for a linear operator `A`: the Hamiltonian of the potential `⟪q, A q⟫ / 2`, corrected
by a term of order `h²`. -/
def quadraticModifiedEnergy (A : E →ₗ[ℝ] E) (h : ℝ) (z : E × E) : ℝ :=
  hamiltonian (fun q ↦ ⟪q, A q⟫_ℝ / 2) z - h ^ 2 / 8 * ‖A z.1‖ ^ 2

theorem quadraticModifiedEnergy_def (A : E →ₗ[ℝ] E) (h : ℝ) (z : E × E) :
    quadraticModifiedEnergy A h z =
      hamiltonian (fun q ↦ ⟪q, A q⟫_ℝ / 2) z - h ^ 2 / 8 * ‖A z.1‖ ^ 2 := (rfl)

theorem quadraticModifiedEnergy_apply (A : E →ₗ[ℝ] E) (h : ℝ) (z : E × E) :
    quadraticModifiedEnergy A h z =
      ‖z.2‖ ^ 2 / 2 + ⟪z.1, A z.1⟫_ℝ / 2 - h ^ 2 / 8 * ‖A z.1‖ ^ 2 := by
  rw [quadraticModifiedEnergy_def, hamiltonian_apply, add_comm (‖z.2‖ ^ 2 / 2)]

/-- For step size `0` the modified energy is the Hamiltonian. -/
@[simp]
theorem quadraticModifiedEnergy_zero (A : E →ₗ[ℝ] E) :
    quadraticModifiedEnergy A 0 = hamiltonian fun q ↦ ⟪q, A q⟫_ℝ / 2 := by
  ext z
  simp [quadraticModifiedEnergy_def]

/-- Reversing the sign of the step size does not change the modified energy. -/
@[simp]
theorem quadraticModifiedEnergy_neg (A : E →ₗ[ℝ] E) (h : ℝ) :
    quadraticModifiedEnergy A (-h) = quadraticModifiedEnergy A h := by
  ext z
  simp [quadraticModifiedEnergy_def]

/-- Flipping the momentum does not change the modified energy. -/
theorem quadraticModifiedEnergy_momentumFlip (A : E →ₗ[ℝ] E) (h : ℝ) (z : E × E) :
    quadraticModifiedEnergy A h (momentumFlip z) = quadraticModifiedEnergy A h z := by
  simp [quadraticModifiedEnergy_def]

/-- The modified energy at the momentum `r + (h / 2) • A q`, in terms of `r`. The leapfrog step uses
it at both of its end points with the same `r`, the momentum between the two half kicks. -/
private theorem quadraticModifiedEnergy_add_smul (A : E →ₗ[ℝ] E) (h : ℝ) (q r : E) :
    quadraticModifiedEnergy A h (q, r + (h / 2) • A q) =
      ‖r‖ ^ 2 / 2 + h / 2 * ⟪r, A q⟫_ℝ + ⟪q, A q⟫_ℝ / 2 := by
  rw [quadraticModifiedEnergy_apply, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

/-- **The leapfrog step conserves the modified energy** of a symmetric operator `A`, for every step
size. -/
theorem quadraticModifiedEnergy_leapfrogStep {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (h : ℝ)
    (z : E × E) :
    quadraticModifiedEnergy A h (leapfrogStep A h z) = quadraticModifiedEnergy A h z := by
  obtain ⟨q, p⟩ := z
  -- `r` is the momentum after the first half kick.
  obtain ⟨r, rfl⟩ : ∃ r, p = r + (h / 2) • A q := ⟨p - (h / 2) • A q, by module⟩
  have hstep : leapfrogStep A h (q, r + (h / 2) • A q) =
      (q + h • r, r + (-h / 2) • A (q + h • r)) := by
    simp only [leapfrogStep_apply, add_sub_cancel_right, Prod.mk.injEq, true_and]
    module
  rw [hstep, ← quadraticModifiedEnergy_neg, quadraticModifiedEnergy_add_smul,
    quadraticModifiedEnergy_neg, quadraticModifiedEnergy_add_smul]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    inner_smul_right, ← hA q r, real_inner_comm r (A q)]
  ring

/-- Any number of leapfrog steps conserves the modified energy of a symmetric operator. -/
theorem quadraticModifiedEnergy_iterate_leapfrogStep {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (h : ℝ)
    (n : ℕ) (z : E × E) :
    quadraticModifiedEnergy A h ((leapfrogStep A h)^[n] z) = quadraticModifiedEnergy A h z := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', quadraticModifiedEnergy_leapfrogStep hA, ih]

/-- **The energy error of the leapfrog method for a quadratic potential.** After `n` leapfrog steps
the Hamiltonian has changed by `h² / 8` times the change of `‖A q‖²`. -/
theorem hamiltonian_iterate_leapfrogStep_sub {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (h : ℝ) (n : ℕ)
    (z : E × E) :
    hamiltonian (fun q ↦ ⟪q, A q⟫_ℝ / 2) ((leapfrogStep A h)^[n] z) -
        hamiltonian (fun q ↦ ⟪q, A q⟫_ℝ / 2) z =
      h ^ 2 / 8 * (‖A ((leapfrogStep A h)^[n] z).1‖ ^ 2 - ‖A z.1‖ ^ 2) := by
  have := quadraticModifiedEnergy_iterate_leapfrogStep hA h n z
  simp only [quadraticModifiedEnergy_def] at this
  linarith

/-- The energy error of one leapfrog step for a quadratic potential. -/
theorem hamiltonian_leapfrogStep_sub {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (h : ℝ) (z : E × E) :
    hamiltonian (fun q ↦ ⟪q, A q⟫_ℝ / 2) (leapfrogStep A h z) -
        hamiltonian (fun q ↦ ⟪q, A q⟫_ℝ / 2) z =
      h ^ 2 / 8 * (‖A (leapfrogStep A h z).1‖ ^ 2 - ‖A z.1‖ ^ 2) :=
  hamiltonian_iterate_leapfrogStep_sub hA h 1 z

end TauCeti
