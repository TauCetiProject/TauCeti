/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.Basic
import TauCeti.Algebra.Polynomial.Bivariate.Basic

/-!
# Translation on the polynomial ring

On `R[X]`, the translation `f(x) ↦ f(x + t)` is an exponential map whose components are the
Hasse derivatives `Polynomial.hasseDeriv n`, so `Dₙ (x ^ m) = (m choose n) x ^ (m - n)`.

## Main definitions

* `TauCeti.ExponentialMap.translate`: the exponential map `f(x) ↦ f(x + t)` on `R[X]`.

## Main results

* `TauCeti.ExponentialMap.coeff_translate`: the components of the translation are the Hasse
  derivatives.
* `TauCeti.ExponentialMap.translate_apply`, `TauCeti.ExponentialMap.translate_X`: the translation
  sends `f(x)` to `f(x + t)`, and `x` to `x + t`.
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
  ofHasseSchmidtDerivation (HasseSchmidtDerivation.hasseDeriv R) <| by
    -- The components of `HasseSchmidtDerivation.hasseDeriv R` are `Polynomial.hasseDeriv` by
    -- definition, which is not exposed outside its module.
    convert AdditiveGroup.isDividedPowerFamily_hasseDeriv (R := R) using 1
    exact funext fun n ↦ LinearMap.ext (HasseSchmidtDerivation.hasseDeriv_apply n)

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

end ExponentialMap

end TauCeti
