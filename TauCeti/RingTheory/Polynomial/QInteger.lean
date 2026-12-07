/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import TauCeti.Algebra.Ring.QInteger
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow

/-!
# `q`-integers of polynomials

For a prime `p`, the `q`-integer `[p]_X = 1 + X + ⋯ + X ^ (p - 1)` is the cyclotomic polynomial
`Φ_p`, so `[p]_{1 + X} = Φ_p(X + 1)`. The shifted cyclotomic polynomial is distinguished at every
ideal containing `p` (`Polynomial.cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt`), hence
so is `[p]_{1 + X}`.

## Main results

* `TauCeti.qInteger_X_ne_zero`: `[m]_X ≠ 0` for `m ≠ 0`, over every nontrivial semiring.
* `TauCeti.qInteger_X_eq_cyclotomic`: `[p]_X = Φ_p`.
* `TauCeti.qInteger_one_add_X_eq_cyclotomic_comp_X_add_one`: `[p]_{1 + X} = Φ_p(X + 1)`.
* `TauCeti.isDistinguishedAt_qInteger_one_add_X`: `[p]_{1 + X}` is distinguished at every ideal
  containing `p`.
-/

public section

open Polynomial

namespace TauCeti

variable {R : Type*} (p : ℕ) [Fact p.Prime]

section Ring

variable [Ring R]

/-- For a prime `p`, the `q`-integer `[p]_X` is the cyclotomic polynomial `Φ_p`. -/
theorem qInteger_X_eq_cyclotomic : QCrys.qInteger (X : R[X]) p = cyclotomic p R := by
  rw [cyclotomic_prime, QCrys.qInteger_eq_sum]

/-- For a prime `p`, the `q`-integer `[p]_{1 + X}` is the shifted cyclotomic polynomial
`Φ_p(X + 1)`. -/
theorem qInteger_one_add_X_eq_cyclotomic_comp_X_add_one :
    QCrys.qInteger (1 + X : R[X]) p = (cyclotomic p R).comp (X + 1) := by
  rw [cyclotomic_prime, QCrys.qInteger_eq_sum, sum_comp]
  simp [add_comm]

end Ring

/-- For `m ≠ 0` the `q`-integer `[m]_X = 1 + X + ⋯ + X ^ (m - 1)` is a nonzero polynomial over
every nontrivial semiring: its constant coefficient is `1`. -/
theorem qInteger_X_ne_zero [Semiring R] [Nontrivial R] {m : ℕ} (hm : m ≠ 0) :
    QCrys.qInteger (X : R[X]) m ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  intro h
  simpa [QCrys.qInteger_eq_sum, coeff_X_pow] using congrArg (fun f : R[X] => f.coeff 0) h

/-- The polynomial `[p]_{1 + X}` is distinguished at every ideal containing `p`: it is
`Φ_p(X + 1)`. -/
theorem isDistinguishedAt_qInteger_one_add_X [CommRing R] {I : Ideal R} (hI : (p : R) ∈ I) :
    (QCrys.qInteger (1 + X : R[X]) p).IsDistinguishedAt I := by
  simpa [qInteger_one_add_X_eq_cyclotomic_comp_X_add_one] using
    cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p hI 1

end TauCeti
