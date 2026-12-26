/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.ExponentialSpecialization
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization

/-!
# The exponential specialization on the completion of the symmetric functions

Let `R` be a commutative `ℚ`-algebra. The exponential specialization `ex : Λ_R →ₐ[R] R⟦t⟧`
sends a symmetric function with homogeneous components `fₙ` to `∑ₙ sf(fₙ) tⁿ / n!`, where `sf(fₙ)`
is the squarefree coefficient of `fₙ`, its coefficient at `x₀ x₁ ⋯ x_{n-1}`. This formula makes
sense for infinitely many nonzero components, and it defines an algebra homomorphism on the
completion `Λ̂_R`, the ring of formal sums `Σₙ fₙ` with `fₙ` of degree `n`. The extension applies
to generating series: the series `Ω = Σₙ hₙ` and `ω Ω = Σₙ eₙ` both go to `exp(t)`.

## Main definitions

* `TauCeti.CompletedSymmetricFunction.exponentialSpecialization R`: the exponential specialization
  `Λ̂_R →ₐ[R] R⟦t⟧`.

## Main results

* `TauCeti.CompletedSymmetricFunction.coeff_exponentialSpecialization`: the coefficient of `tⁿ` in
  `ex(Σₙ fₙ)` is `sf(fₙ) / n!`.
* `TauCeti.CompletedSymmetricFunction.exponentialSpecialization_toGradedCompletion`: `ex` on `Λ̂_R`
  extends `ex` on `Λ_R`.
* `TauCeti.CompletedSymmetricFunction.exponentialSpecialization_hsymmSum`,
  `TauCeti.CompletedSymmetricFunction.exponentialSpecialization_esymmSum`:
  `ex(Σₙ hₙ) = ex(Σₙ eₙ) = exp(t)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Section 7.8, Proposition 7.8.4 and (7.25):
  the exponential specialization on `Λ̂` and its formula in squarefree coefficients.
* The statements that `ex` is an algebra homomorphism on `Λ̂` and is given by squarefree
  coefficients are `EnumerativeCombinatorics.expSpecialization_spec` and
  `EnumerativeCombinatorics.expSpecialization_eq` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  file `EnumerativeCombinatorics/SymmetricFunction/Specialization/Exponential.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0), by Colin Defant.
-/

public section

open DirectSum

namespace TauCeti

namespace CompletedSymmetricFunction

variable {R : Type*} [CommRing R] [Algebra ℚ R]

variable (R) in
/-- **The exponential specialization on the completion** `ex : Λ̂_R →ₐ[R] R⟦t⟧` over a `ℚ`-algebra
`R`: `ex(Σₙ fₙ) = ∑ₙ sf(fₙ) tⁿ / n!`, with `sf(fₙ)` the squarefree coefficient of `fₙ`
(`TauCeti.CompletedSymmetricFunction.coeff_exponentialSpecialization`). It extends the exponential
specialization of `Λ_R`
(`TauCeti.CompletedSymmetricFunction.exponentialSpecialization_toGradedCompletion`). -/
noncomputable def exponentialSpecialization : CompletedSymmetricFunction R →ₐ[R] PowerSeries R :=
  -- Apply to each component the value of `ex` at `t = 1`: the specialization with `p₁ ↦ 1` and
  -- `pₙ ↦ 0` for `n ≥ 2`.
  (PowerSeries.mapAlgHom (SymmetricFunction.liftPsum R (Pi.single 0 1))).comp
    (gradedCompletion _).val

/-- The coefficient of `tⁿ` in `ex(Σₙ fₙ)` is the value at `fₙ` of the specialization with `p₁ ↦ 1`
and `pₙ ↦ 0` for `n ≥ 2`. -/
private theorem coeff_exponentialSpecialization_eq_liftPsum (n : ℕ)
    (f : CompletedSymmetricFunction R) :
    PowerSeries.coeff n (exponentialSpecialization R f) =
      SymmetricFunction.liftPsum R (Pi.single 0 1) (PowerSeries.coeff n (f : PowerSeries _)) := by
  simp [exponentialSpecialization, PowerSeries.mapAlgHom_apply]

/-- **The exponential specialization of the completion extends that of `Λ_R`.** -/
@[simp]
theorem exponentialSpecialization_toGradedCompletion (x : SymmetricFunction R) :
    exponentialSpecialization R (toGradedCompletion _ x) =
      SymmetricFunction.exponentialSpecialization R x := by
  suffices h : (exponentialSpecialization R).comp (toGradedCompletion _) =
      SymmetricFunction.exponentialSpecialization R from DFunLike.congr_fun h x
  -- The composite takes the values of `ex` at the power sums.
  have hp (r : ℕ) : exponentialSpecialization R (toGradedCompletion _
      (of _ (r + 1) (stablePsum R r.succ_ne_zero))) =
        PowerSeries.monomial (r + 1) ((Pi.single 0 1 : ℕ → R) r) := by
    rw [exponentialSpecialization, AlgHom.comp_apply, Subalgebra.val_apply,
      coe_toGradedCompletion_apply, gradedComponentSeries_of_mem _ (of_mem_summand _ _),
      PowerSeries.mapAlgHom_apply]
    -- `PowerSeries.map` and `PowerSeries.monomial` are the one-variable cases of the
    -- multivariate maps, for which Mathlib has `map_monomial`.
    simp [PowerSeries.map, PowerSeries.monomial, MvPowerSeries.map_monomial]
  refine SymmetricFunction.eq_exponentialSpecialization ?_ fun {n} hn h1 => ?_
  · simpa [PowerSeries.X_eq] using hp 0
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simpa [show r ≠ 0 by omega] using hp r

/-- **The coefficients of the exponential specialization**: the coefficient of `tⁿ` in
`ex(Σₙ fₙ)` is `sf(fₙ) / n!`. -/
@[simp]
theorem coeff_exponentialSpecialization (n : ℕ) (f : CompletedSymmetricFunction R) :
    PowerSeries.coeff n (exponentialSpecialization R f) =
      (n.factorial : ℚ)⁻¹ • SymmetricFunction.squarefreeCoeff R n
        (PowerSeries.coeff n (f : PowerSeries (SymmetricFunction R))) := by
  -- Both sides only depend on `fₙ`, so this is the formula for `ex` on `Λ_R`.
  rw [← SymmetricFunction.coeff_exponentialSpecialization,
    ← exponentialSpecialization_toGradedCompletion]
  simp only [coeff_exponentialSpecialization_eq_liftPsum, coeff_toGradedCompletion]
  rw [decompose_of_mem_same _ ((mem_gradedCompletion_iff _).mp f.property n)]

/-- **The exponential specialization of a formal sum**: `ex(Σₙ fₙ) = ∑ₙ sf(fₙ) tⁿ / n!`. -/
@[simp]
theorem exponentialSpecialization_mk (f : ∀ n, stableSymmetricSubmodule R n) :
    exponentialSpecialization R (mk f) = PowerSeries.mk fun n =>
      (n.factorial : ℚ)⁻¹ • SymmetricFunction.squarefreeCoeff R n (of _ n (f n)) := by
  ext n
  simp

/-- **The exponential specialization of `Ω = Σₙ hₙ` is `exp(t)`.** -/
@[simp]
theorem exponentialSpecialization_hsymmSum :
    exponentialSpecialization R (hsymmSum R) = PowerSeries.exp R := by
  ext n
  simp [PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one]

/-- **The exponential specialization of `Σₙ eₙ` is `exp(t)`.** This series is `ω Ω`
(`TauCeti.CompletedSymmetricFunction.omega_hsymmSum`). -/
@[simp]
theorem exponentialSpecialization_esymmSum :
    exponentialSpecialization R (esymmSum R) = PowerSeries.exp R := by
  ext n
  simp [PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one]

end CompletedSymmetricFunction

end TauCeti
