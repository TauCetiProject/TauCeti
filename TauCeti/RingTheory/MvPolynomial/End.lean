/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Endomorphisms commuting with polynomial multiplication

An endomorphism of a multivariate polynomial module that commutes with multiplication by
each variable is multiplication by its value at one. This characterizes the centralizer of
the variable multiplication operators without any finiteness assumption on the variables.
-/

public section

namespace LinearMap

open MvPolynomial

variable {R σ : Type*} [CommSemiring R]

/-- An endomorphism commutes with all variable multiplications precisely when it is
multiplication by its value at one. -/
theorem commute_mulLeft_X_iff (f : Module.End R (MvPolynomial σ R)) :
    (∀ i, Commute f (mulLeft R (X i))) ↔ f = mulLeft R (f 1) := by
  constructor
  · intro h
    apply LinearMap.ext
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      simpa only [smul_eq_C_mul, mul_one, one_mul, mulLeft_apply, mul_comm] using
        f.map_smul r (1 : MvPolynomial σ R)
    | add p q hp hq => simpa [map_add, mul_add] using congrArg₂ (· + ·) hp hq
    | mul_X p i hp =>
      have hi := congrArg (fun g : Module.End R (MvPolynomial σ R) => g p) (h i).eq
      simpa only [mul_apply_eq_comp, mulLeft_apply, mul_comm (X i), hp,
        mul_assoc, mul_left_comm] using hi
  · intro hf i
    rw [hf]
    apply LinearMap.ext
    intro p
    simp [mul_left_comm]

end LinearMap
