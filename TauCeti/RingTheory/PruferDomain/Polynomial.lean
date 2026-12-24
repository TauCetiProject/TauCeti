/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PruferDomain.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.FractionalIdeal.Divisibility
import TauCeti.RingTheory.FractionalIdeal.LinearEquiv
import TauCeti.RingTheory.FractionalIdeal.Projective

/-!
# Polynomial rings that are not Prüfer domains

For a non-zero-divisor `a` of a commutative ring `R` that is not a unit, the ideal `(a, X)` of
`R[X]` is not invertible as a fractional ideal. If it were, it would divide the principal ideal
`(a)` it contains, say `(a) = (a, X) * J`. Since `X * J ≤ (a)` and `a` divides `X * p` only when
it divides `p`, the cofactor `J` lies in `(a)`, so `(a) ≤ (a, X) * (a)` and `a = a * f` for some
`f ∈ (a, X)`. Comparing constant coefficients makes `a` a unit.

Consequently the polynomial ring `R[X]` over a domain is a Prüfer domain exactly when `R` is a
field: over a field it is a principal ideal domain, and otherwise a nonzero non-unit `a` gives the
non-invertible ideal `(a, X)`. In particular neither `ℤ[X]` nor a polynomial ring in two variables
`R[X][Y]` over a domain is a Prüfer domain.

Over a domain the ideal `(a, X)` is not projective either, since a nonzero projective ideal of a
domain is invertible (`FractionalIdeal.isUnit_of_projective`).

## Main statements

* `Polynomial.not_isUnit_coeIdeal_span_C_X`: the ideal `(a, X)` is not invertible.
* `Polynomial.not_projective_span_C_X`: over a domain, the ideal `(a, X)` is not projective.
* `TauCeti.isPruferDomain_polynomial_iff_isField`: `R[X]` is a Prüfer domain if and only if `R`
  is a field.
* `TauCeti.not_isPruferDomain_int_polynomial`, `TauCeti.not_isPruferDomain_polynomial_polynomial`:
  `ℤ[X]` and `R[X][Y]` are not Prüfer domains.

## References

* F. Gotti, *Ideal theory and Prüfer domains: Prüfer domains I*, lecture notes, MIT,
  [author's page](https://math.mit.edu/~fgotti/docs/Courses/B.%20Ideal%20Theory/14.%20Prufer%20Domains%20I/Prufer%20Domain%20I.pdf):
  Example 4, for the ideal `(x, y)` of `k[x, y]`.
-/

public section

open scoped nonZeroDivisors

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- For a non-zero-divisor `a` of `R` that is not a unit, the ideal `(a, X)` of `R[X]` is not
invertible: its image in the fractional ideals of a total ring of fractions `K` of `R[X]` is not a
unit. -/
theorem not_isUnit_coeIdeal_span_C_X {K : Type*} [CommRing K] [Algebra R[X] K]
    [IsFractionRing R[X] K] {a : R} (ha : a ∈ R⁰) (hu : ¬IsUnit a) :
    ¬IsUnit ((Ideal.span {C a, X} : Ideal R[X]) : FractionalIdeal R[X]⁰ K) := by
  intro hI
  -- An invertible ideal divides the principal ideal `(a)` it contains.
  obtain ⟨J, hJ⟩ := Ideal.dvd_of_isUnit_of_le hI
    (Ideal.span_mono (by simp) : Ideal.span {C a} ≤ Ideal.span {C a, X})
  -- The cofactor `J` lies in `(a)`, since `X * J ≤ (a)`.
  have hJa : J ≤ Ideal.span {C a} := fun p hp => by
    have hXp : X * p ∈ Ideal.span {C a} :=
      hJ ▸ Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hp
    rw [Ideal.mem_span_singleton, C_dvd_iff_dvd_coeff] at hXp ⊢
    exact fun i => by simpa using hXp (i + 1)
  -- So `a = a * f` for some `f ∈ (a, X)`.
  have hmem : C a ∈ Ideal.span {C a} * Ideal.span {C a, X} := by
    rw [mul_comm]
    exact (hJ.trans_le (Ideal.mul_mono_right hJa)) (Ideal.mem_span_singleton_self _)
  obtain ⟨f, hf, hfa⟩ := Ideal.mem_span_singleton_mul.1 hmem
  obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.1 hf
  -- Comparing constant coefficients gives `a * (p₀ * a) = a`, so `p₀ * a = 1`.
  have h0 : a * (p.coeff 0 * a) = a * 1 := by
    simpa [mul_coeff_zero] using congrArg (·.coeff 0) hfa
  exact hu (.of_mul_eq_one_right _ ((mul_cancel_left_mem_nonZeroDivisors ha).1 h0))

/-- For a nonzero element `a` of a domain `R` that is not a unit, the ideal `(a, X)` of `R[X]` is
not a projective `R[X]`-module. -/
theorem not_projective_span_C_X [IsDomain R] {a : R} (ha : a ≠ 0) (hu : ¬IsUnit a) :
    ¬Module.Projective R[X] (Ideal.span {C a, X} : Ideal R[X]) := by
  intro
  have : Module.Projective R[X]
      ((Ideal.span {C a, X} : Ideal R[X]) : FractionalIdeal R[X]⁰ (FractionRing R[X])) :=
    .of_equiv (FractionalIdeal.coeIdealEquiv _).symm
  refine not_isUnit_coeIdeal_span_C_X (K := FractionRing R[X])
    (mem_nonZeroDivisors_of_ne_zero ha) hu
    (FractionalIdeal.isUnit_of_projective (FractionalIdeal.coeIdeal_ne_zero.2 fun h => ?_))
  exact X_ne_zero ((Submodule.eq_bot_iff _).1 h X (Ideal.subset_span (by simp)))

end Polynomial

namespace TauCeti

open Polynomial

variable (R : Type*) [CommRing R] [IsDomain R]

/-- The polynomial ring `R[X]` over a domain `R` is a Prüfer domain if and only if `R` is a
field. -/
theorem isPruferDomain_polynomial_iff_isField : IsPruferDomain R[X] ↔ IsField R := by
  refine ⟨fun h => by_contra fun hR => ?_, fun hR => ?_⟩
  · obtain ⟨a, ha, hu⟩ := Ring.exists_not_isUnit_of_not_isField hR
    refine not_isUnit_coeIdeal_span_C_X (K := FractionRing R[X])
      (mem_nonZeroDivisors_of_ne_zero ha) hu
      (h.isUnit_coeIdeal _ (Submodule.fg_span (Set.toFinite _)) fun h => X_ne_zero (R := R) ?_)
    exact (Submodule.eq_bot_iff _).1 h X (Ideal.subset_span (by simp))
  · -- Over a field, `R[X]` is a principal ideal domain, hence a Bézout domain.
    let := hR.toField
    infer_instance

/-- The polynomial ring `ℤ[X]` is not a Prüfer domain. -/
theorem not_isPruferDomain_int_polynomial : ¬IsPruferDomain ℤ[X] :=
  (isPruferDomain_polynomial_iff_isField ℤ).not.2 Int.not_isField

/-- A polynomial ring `R[X][Y]` in two variables over a domain `R` is not a Prüfer domain. -/
theorem not_isPruferDomain_polynomial_polynomial : ¬IsPruferDomain R[X][X] :=
  (isPruferDomain_polynomial_iff_isField R[X]).not.2 (Polynomial.not_isField R)

end TauCeti
