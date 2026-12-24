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
import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.RingTheory.FractionalIdeal.LinearEquiv
import TauCeti.RingTheory.FractionalIdeal.Projective

/-!
# Polynomial rings that are not Prüfer domains

For a non-zero-divisor `a` of a commutative ring `R` that is not a unit, the ideal `(a, X)` of
`R[X]` is not a projective `R[X]`-module. If it were, a dual basis would write
`a = ∑ j, φ j a * b j` with `b j ∈ (a, X)` and `φ j` linear. Since `X * φ j a = a * φ j X` and
`a` divides `X * p` only when it divides `p`, each `φ j a` is a multiple `a * c j`, so `a = a * f`
with `f = ∑ j, c j * b j ∈ (a, X)`. Comparing constant coefficients makes `a` a unit.
As invertible fractional ideals are projective, `(a, X)` is not invertible as a fractional ideal
either.

Consequently the polynomial ring `R[X]` over a domain is a Prüfer domain exactly when `R` is a
field: over a field it is a principal ideal domain, and otherwise a nonzero non-unit `a` gives the
non-invertible ideal `(a, X)`. In particular neither `ℤ[X]` nor a polynomial ring in two variables
`R[X][Y]` over a domain is a Prüfer domain.

## Main statements

* `Polynomial.not_projective_span_C_X`: the ideal `(a, X)` is not projective.
* `Polynomial.not_isUnit_coeIdeal_span_C_X`: the ideal `(a, X)` is not invertible.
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

/-- For a non-zero-divisor `a` of `R` that is not a unit, the ideal `(a, X)` of `R[X]` is not a
projective `R[X]`-module. -/
theorem not_projective_span_C_X {a : R} (ha : a ∈ R⁰) (hu : ¬IsUnit a) :
    ¬Module.Projective R[X] (Ideal.span {C a, X} : Ideal R[X]) := by
  intro
  obtain ⟨x, hx⟩ : ∃ x : (Ideal.span {C a, X} : Ideal R[X]), (x : R[X]) = C a :=
    ⟨⟨C a, Ideal.subset_span (by simp)⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : (Ideal.span {C a, X} : Ideal R[X]), (y : R[X]) = X :=
    ⟨⟨X, Ideal.subset_span (by simp)⟩, rfl⟩
  -- A dual basis expresses `a` as `∑ j, φ j a * b j` with `b j ∈ (a, X)`.
  obtain ⟨n, b, φ, hb⟩ := TauCeti.exists_sum_dual_smul_eq_self (R := R[X]) x
  -- Each `φ j a` is divisible by `a`, since `X * φ j a = φ j (X * a) = a * φ j X`.
  have hdvd (j : Fin n) : C a ∣ φ j x := by
    have hX : X * φ j x = C a * φ j y := by
      rw [← smul_eq_mul, ← LinearMap.map_smul, ← smul_eq_mul, ← LinearMap.map_smul]
      exact congrArg (φ j) (Subtype.ext (by simp [hx, hy]))
    have hXa : C a ∣ X * φ j x := hX ▸ dvd_mul_right _ _
    rw [C_dvd_iff_dvd_coeff] at hXa ⊢
    exact fun i => by simpa using hXa (i + 1)
  choose c hc using hdvd
  -- So `a = a * f` with `f = ∑ j, c j * b j ∈ (a, X)`.
  have hfa : C a * ∑ j, c j * (b j : R[X]) = C a := by
    simpa [hc, hx, Finset.mul_sum, mul_assoc] using congrArg Subtype.val hb
  have hf : ∑ j, c j * (b j : R[X]) ∈ Ideal.span {C a, X} :=
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (b j).property
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.1 hf
  rw [← hpq] at hfa
  -- Comparing constant coefficients gives `a * (p₀ * a) = a`, so `p₀ * a = 1`.
  have h0 : a * (p.coeff 0 * a) = a * 1 := by
    simpa [mul_coeff_zero] using congrArg (·.coeff 0) hfa
  exact hu (.of_mul_eq_one_right _ ((mul_cancel_left_mem_nonZeroDivisors ha).1 h0))

/-- For a non-zero-divisor `a` of `R` that is not a unit, the ideal `(a, X)` of `R[X]` is not
invertible: its image in the fractional ideals of a faithful `R[X]`-algebra `K`, such as a total
ring of fractions of `R[X]`, is not a unit. An invertible fractional ideal would be projective. -/
theorem not_isUnit_coeIdeal_span_C_X {S : Submonoid R[X]} {K : Type*} [CommRing K]
    [Algebra R[X] K] [FaithfulSMul R[X] K] {a : R} (ha : a ∈ R⁰) (hu : ¬IsUnit a) :
    ¬IsUnit ((Ideal.span {C a, X} : Ideal R[X]) : FractionalIdeal S K) := fun hI =>
  not_projective_span_C_X ha hu
    (.of_equiv (R := R[X]) (M := (hI.unit : FractionalIdeal S K))
      (FractionalIdeal.coeIdealEquiv _))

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
