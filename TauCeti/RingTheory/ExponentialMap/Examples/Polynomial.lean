/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.Degree
import TauCeti.Algebra.Polynomial.Bivariate.Basic

/-!
# Translation on the polynomial ring

On `R[X]`, the translation `f(x) ↦ f(x + t)` is an exponential map whose components are the
Hasse derivatives `Polynomial.hasseDeriv n`, so `Dₙ (x ^ m) = (m choose n) x ^ (m - n)`. Its degree
function is the usual degree of polynomials, and its invariants are the constants.

By contrast, `R[X²]` is not the ring of invariants of any exponential map on `R[X]` when `R` is a
domain, because it is not factorially closed.

## Main definitions

* `TauCeti.ExponentialMap.translate`: the exponential map `f(x) ↦ f(x + t)` on `R[X]`.

## Main results

* `TauCeti.ExponentialMap.coeff_translate`: the components of the translation are the Hasse
  derivatives.
* `TauCeti.ExponentialMap.translate_apply`, `TauCeti.ExponentialMap.translate_X`: the translation
  sends `f(x)` to `f(x + t)`, and `x` to `x + t`.
* `TauCeti.ExponentialMap.degree_translate`, `TauCeti.ExponentialMap.leadingCoeff_translate`: the
  degree and leading coefficient with respect to the translation are those of polynomials.
* `TauCeti.ExponentialMap.invariants_translate`: the invariants of the translation are the
  constants.
* `TauCeti.ExponentialMap.invariants_toSubring_ne_adjoin_X_sq`: `R[X²]` is not a ring of invariants.
-/

public section

open Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti

namespace ExponentialMap

variable (R : Type*) [CommRing R]

/-- **Translation on `R[X]`**: the exponential map `f(x) ↦ f(x + t)`, whose components are the
Hasse derivatives (`TauCeti.ExponentialMap.coeff_translate`). -/
noncomputable def translate : ExponentialMap R R[X] :=
  ofHasseSchmidtDerivation (HasseSchmidtDerivation.hasseDeriv R) <|
    (HasseSchmidtDerivation.coe_hasseDeriv R).symm ▸ AdditiveGroup.isDividedPowerFamily_hasseDeriv

variable {R}

@[simp]
theorem coeff_translate (n : ℕ) : (translate R).coeff n = hasseDeriv n :=
  LinearMap.ext fun f ↦ by simp [translate]

/-- Translation on `R[X]` sends `f(x)` to `f(x + t)`, where in `R[X][Y]` the variable `x` is `X`
and `t` is `Y`. -/
theorem translate_apply (f : R[X]) : translate R f = aeval (C X + Y : R[X][Y]) f :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
    rw [← coeff_apply, coeff_translate, coeff_aeval_C_X_add_Y]

@[simp]
theorem translate_X : translate R (X : R[X]) = C X + Y := by
  rw [translate_apply, aeval_X]

/-- The translation is the Taylor expansion at `x` of `f`, with coefficients regarded as
constants in `R[x]`. -/
theorem translate_eq_taylor (f : R[X]) : translate R f = taylor X (f.map C) := by
  rw [translate_apply, ← aeval_map_algebraMap R[X], algebraMap_eq, taylor_apply, comp_eq_aeval,
    add_comm]

@[simp]
theorem degree_translate (f : R[X]) : (translate R).degree f = f.degree := by
  rw [degree_def, translate_eq_taylor, degree_taylor, degree_map_eq_of_injective C_injective]

@[simp]
theorem natDegree_translate (f : R[X]) : (translate R).natDegree f = f.natDegree := by
  rw [natDegree_def, translate_eq_taylor, natDegree_taylor,
    natDegree_map_eq_of_injective C_injective]

@[simp]
theorem leadingCoeff_translate (f : R[X]) :
    (translate R).leadingCoeff f = C f.leadingCoeff := by
  rw [leadingCoeff_def, translate_eq_taylor, leadingCoeff_taylor,
    leadingCoeff_map_of_injective C_injective]

/-- The invariants of the translation on `R[X]` are the constants. -/
@[simp]
theorem invariants_translate : (translate R).invariants = ⊥ := by
  ext f
  rw [← natDegree_eq_zero_iff, natDegree_translate, Polynomial.natDegree_eq_zero,
    Algebra.mem_bot, Set.mem_range, algebraMap_eq]

/-- If `k` is a domain, `k[x²]` is not the ring of invariants of any exponential map on `k[x]`,
over any ring of scalars `R`. -/
theorem invariants_toSubring_ne_adjoin_X_sq {k R : Type*} [CommRing k] [IsDomain k] [CommRing R]
    [Algebra R k[X]] (φ : ExponentialMap R k[X]) :
    φ.invariants.toSubring ≠ (Algebra.adjoin k {(X : k[X]) ^ 2}).toSubring := fun h ↦
  TauCeti.Polynomial.not_isFactoriallyClosed_adjoin_X_sq (h ▸ φ.isFactoriallyClosed_invariants)

end ExponentialMap

end TauCeti
