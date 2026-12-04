/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
import TauCeti.Algebra.Ring.Frobenius.Factorization
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.RingTheory.Jacobson.LiftingTheExponent

/-!
# Jacobson-radical Frobenius factorizations of `x ^ n - 1`

Jacobson-radical specializations of the iterated Frobenius factorizations in
`TauCeti.Algebra.Ring.Frobenius.Factorization` and the congruence divisibility lemmas in
`TauCeti.LinearAlgebra.SModEq.Basic`. In the Kisin-module period-matrix basis construction, these
results relate cyclotomic periods `[ε] ^ n - 1` to Frobenius iterates of the chart Eisenstein
element `E` and yield divisibility from congruences among those factors:

* `RingHom.associated_pow_sub_one_mul_prod_of_mem_jacobson`: specializes
  `RingHom.associated_pow_sub_one_mul_prod_of_isUnit_geom_sum` by deriving the geometric-sum unit
  hypothesis from `x ^ p ^ padicValNat p n - 1 ∈ Ring.jacobson R` and
  `IsUnit ((n.divMaxPow p : ℕ) : R)`.
* `RingHom.exists_mul_pow_add_mul_eq_mul_pow_sub_one`: combines
  `RingHom.associated_pow_sub_one_mul_prod_of_mem_jacobson` with
  `TauCeti.exists_mul_pow_add_mul_eq_mul` to obtain `τ * e * (c ^ padicValNat p n + β * z) =
  α * (x ^ n - 1)` from congruences `z ∣ φ^[b + 1] e - c` for `b < padicValNat p n`.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  file `src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean`
  (`New.Lift.Chart.associated_teichmuller_pow_sub_one`,
  `New.Lift.Chart.exists_tau_mul_E_eq_mul_epsTilt_pow_sub_one`).
-/

public section

namespace RingHom

variable {R : Type*} [CommRing R]

/-- Jacobson-radical form of `RingHom.associated_pow_sub_one_mul_prod_of_isUnit_geom_sum`: under
the same endomorphism and initial association hypotheses (`φ x = x ^ p`, `φ τ = x - 1`,
`Associated (x - 1) (τ * e)`), the conditions `x ^ p ^ padicValNat p n - 1 ∈ Ring.jacobson R` and
`IsUnit ((n.divMaxPow p : ℕ) : R)` replace the geometric-sum unit hypothesis. -/
theorem associated_pow_sub_one_mul_prod_of_mem_jacobson (φ : R →+* R) {p n : ℕ} {x τ e : R}
    (hφx : φ x = x ^ p) (hφτ : φ τ = x - 1) (hassoc : Associated (x - 1) (τ * e))
    (hx : x ^ p ^ padicValNat p n - 1 ∈ Ring.jacobson R)
    (hm : IsUnit ((n.divMaxPow p : ℕ) : R)) :
    Associated (x ^ n - 1) (τ * ∏ b ∈ Finset.range (padicValNat p n + 1), φ^[b] e) :=
  φ.associated_pow_sub_one_mul_prod_of_isUnit_geom_sum hφx hφτ hassoc
    (TauCeti.isUnit_geom_sum_of_sub_one_mem_jacobson hx hm)

/-- Combined Jacobson factorization and principal-divisor congruence: under `φ x = x ^ p`,
`φ τ = x - 1`, `Associated (x - 1) (τ * e)`, `x ^ p ^ v - 1 ∈ Ring.jacobson R`,
`IsUnit (n.divMaxPow p : R)`, and `z ∣ φ^[b + 1] e - c` for `b < v` (`v = padicValNat p n`),
there exist `α β : R` with `τ * e * (c ^ v + β * z) = α * (x ^ n - 1)`. -/
theorem exists_mul_pow_add_mul_eq_mul_pow_sub_one (φ : R →+* R) {p n : ℕ} {x τ e c z : R}
    (hφx : φ x = x ^ p) (hφτ : φ τ = x - 1) (hassoc : Associated (x - 1) (τ * e))
    (hx : x ^ p ^ padicValNat p n - 1 ∈ Ring.jacobson R) (hm : IsUnit ((n.divMaxPow p : ℕ) : R))
    (hcong : ∀ b < padicValNat p n, z ∣ φ^[b + 1] e - c) :
    ∃ α β : R, τ * e * (c ^ padicValNat p n + β * z) = α * (x ^ n - 1) :=
  TauCeti.exists_mul_pow_add_mul_eq_mul (f := fun b ↦ φ^[b] e)
    (φ.associated_pow_sub_one_mul_prod_of_mem_jacobson hφx hφτ hassoc hx hm).dvd hcong

end RingHom
