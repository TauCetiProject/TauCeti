/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.Polynomial.Pinch

/-!
# The polynomial ring is the normalization of the pinch

Let `q` be a polynomial over a commutative ring `R` and `A_q = R + q R[X]` the pinch of `R[X]`
along `q` (`Polynomial.pinch`). Since `q` multiplies all of `R[X]` into `A_q`, it lies in the
conductor of `R[X]` over `A_q`, and so `A_q` and `R[X]` agree away from `q`:

* `A_q` and `R[X]` have the same localization away from `q`
  (`Polynomial.isLocalization_away_pinch`), and more generally away from any multiple `h q`
  (`Polynomial.isLocalization_away_mul_pinch`). Geometrically, `Spec R[X] → Spec A_q` is an
  isomorphism over the complement of the pinched locus `V(q)`. In the localization, the missing
  coordinate `X` is the fraction `(X q) / q` of two elements of `A_q`.
* When `q` is a non-zero-divisor, `A_q` and `R[X]` have the same total ring of fractions
  (`Polynomial.isFractionRing_pinch`); over a domain, the same fraction field.

For `q` monic, `R[X]` is moreover finite over `A_q` (`Polynomial.finite_pinch`). So when `R[X]` is
integrally closed, for instance when `R` is an integrally closed domain such as a field, `R[X]` is
the integral closure of `A_q` in their common fraction field
(`Polynomial.isIntegralClosure_pinch`): it is the normalization of `A_q`, and `Spec R[X]` is the
normalization of the pinched curve `Spec A_q`. When `q` has degree at least two, `X` is integral
over `A_q` but does not lie in it, so `A_q` is not integrally closed
(`Polynomial.not_isIntegrallyClosed_pinch`): the pinched point is a genuine singularity, whatever
the factorization of `q`. No separability or characteristic assumption is made, so this covers
the node pinched from two rational points, the nonsplit node pinched from a conjugate pair of
points, and the cusp `R[X ^ 2, X ^ 3]` pinched from `q = X ^ 2`.

## Main results

* `Polynomial.mul_mem_conductor_pinch`, `Polynomial.self_mem_conductor_pinch`: every multiple
  `h q` of `q`, and `q` itself, lies in the conductor of `R[X]` over `A_q`.
* `Polynomial.isLocalization_away_mul_pinch`, `Polynomial.isLocalization_away_pinch`: a
  localization of `R[X]` away from `h q`, or from `q`, is one of `A_q` away from the same
  element.
* `Polynomial.isFractionRing_pinch`: for `q` a non-zero-divisor, a total ring of fractions of
  `R[X]` is one of `A_q`.
* `Polynomial.isIntegralClosure_pinch`: for monic `q` and integrally closed `R[X]`, `R[X]` is
  the integral closure of `A_q` in the fraction field of `R[X]`.
* `Polynomial.not_isIntegrallyClosed_pinch`: for monic `q` of degree at least two, `A_q` is not
  integrally closed.

## References

* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France 131 (2003),
  Théorème 5.1 and §4.1.
* S. Schröer, *There is no Enriques surface over the integers*, arXiv:2004.07025v3, §3
  (the conductor squares before Proposition 3.2).
-/

public section

open Polynomial

open scoped nonZeroDivisors

namespace Polynomial

variable {R : Type*} [CommRing R] {q : R[X]}

/-- Every multiple `h q` of `q` lies in the conductor of `R[X]` over the pinch along `q`: it
multiplies every polynomial into `R + q R[X]`. -/
theorem mul_mem_conductor_pinch (h : R[X]) :
    (⟨h * q, mul_mem_pinch' h⟩ : pinch q) ∈ TauCeti.Algebra.conductor (pinch q) R[X] :=
  TauCeti.Algebra.mem_conductor_iff.mpr fun g ↦ ⟨⟨q * (h * g), mul_mem_pinch _⟩, by
    simp only [Subalgebra.algebraMap_mk, Algebra.algebraMap_self, RingHom.id_apply]
    ring⟩

variable (q) in
/-- The polynomial `q` lies in the conductor of `R[X]` over the pinch along `q`: it multiplies
every polynomial into `R + q R[X]`. -/
theorem self_mem_conductor_pinch :
    (⟨q, self_mem_pinch⟩ : pinch q) ∈ TauCeti.Algebra.conductor (pinch q) R[X] := by
  simpa only [one_mul] using mul_mem_conductor_pinch (q := q) 1

/-- **The pinch agrees with the polynomial ring away from a multiple of `q`.** For every
polynomial `h`, a localization `Q` of `R[X]` away from `h q` is also a localization of the pinch
`R + q R[X]` away from `h q`, through the inclusion. So the inclusion becomes an isomorphism after
inverting `h q`. For `h = X` this is the overlap of the pinched chart with the chart at infinity of
the pinching cubic, where both `t` and `q(t)` are inverted. -/
theorem isLocalization_away_mul_pinch (h : R[X]) (Q : Type*) [CommRing Q] [Algebra R[X] Q]
    [IsLocalization.Away (h * q) Q] :
    IsLocalization.Away (⟨h * q, mul_mem_pinch' h⟩ : pinch q) Q :=
  have : IsLocalization.Away (algebraMap (pinch q) R[X] ⟨h * q, mul_mem_pinch' h⟩) Q := by
    rwa [Subalgebra.algebraMap_mk]
  TauCeti.Algebra.isLocalization_away_of_mem_conductor Subtype.val_injective
    (mul_mem_conductor_pinch h) Q

variable (q) in
/-- **The pinch agrees with the polynomial ring away from `q`.** A localization `Q` of `R[X]`
away from `q` is also a localization of the pinch `R + q R[X]` away from `q`, through the
inclusion. So the inclusion becomes an isomorphism after inverting `q`. -/
theorem isLocalization_away_pinch (Q : Type*) [CommRing Q] [Algebra R[X] Q]
    [IsLocalization.Away q Q] : IsLocalization.Away (⟨q, self_mem_pinch⟩ : pinch q) Q := by
  have : IsLocalization.Away (1 * q) Q := by rwa [one_mul]
  simpa only [one_mul] using isLocalization_away_mul_pinch (q := q) 1 Q

/-- **The pinch has the fraction field of the polynomial ring.** If `q` is a non-zero-divisor,
a total ring of fractions `K` of `R[X]` is also one of the pinch `R + q R[X]`, through the
inclusion. -/
theorem isFractionRing_pinch (hq : q ∈ R[X]⁰) (K : Type*) [CommRing K] [Algebra R[X] K]
    [IsFractionRing R[X] K] : IsFractionRing (pinch q) K :=
  TauCeti.Algebra.isFractionRing_of_mem_conductor Subtype.val_injective
    (self_mem_conductor_pinch q) hq K

/-- **The polynomial ring is the normalization of the pinch.** For monic `q` and integrally closed
`R[X]` (for instance `R` an integrally closed domain), `R[X]` is the integral closure of the pinch
`R + q R[X]` in a fraction field `K` of `R[X]`, which is also a fraction field of the pinch
(`Polynomial.isFractionRing_pinch`). -/
theorem isIntegralClosure_pinch (hq : q.Monic) (K : Type*) [CommRing K] [Algebra R[X] K]
    [IsFractionRing R[X] K] [IsIntegrallyClosed R[X]] : IsIntegralClosure R[X] (pinch q) K :=
  have := finite_pinch hq
  IsIntegralClosure.of_isIntegrallyClosed R[X] (pinch q) K

/-- **The pinch is singular.** For monic `q` of degree at least two, the pinch `R + q R[X]` is not
integrally closed: `X` is integral over it and lies in its fraction field, but not in it. -/
theorem not_isIntegrallyClosed_pinch (hq : q.Monic) (hdeg : 1 < q.natDegree) :
    ¬ IsIntegrallyClosed (pinch q) := by
  intro h
  have := isFractionRing_pinch hq.mem_nonZeroDivisors (FractionRing R[X])
  have := finite_pinch hq
  have hX : IsIntegral (pinch q) (algebraMap R[X] (FractionRing R[X]) X) :=
    (Algebra.IsIntegral.isIntegral X).map (IsScalarTower.toAlgHom (pinch q) R[X] _)
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hX
  rw [IsScalarTower.algebraMap_apply (pinch q) R[X]] at hf
  refine X_notMem_pinch hq hdeg ?_
  rw [← IsFractionRing.injective R[X] (FractionRing R[X]) hf]
  exact f.property

/-- Over a field, the polynomial ring is the normalization of the cusp `k[X ^ 2, X ^ 3]`, the
pinch along `X ^ 2`, and the cusp is not integrally closed. -/
example {k : Type*} [Field k] :
    IsIntegralClosure k[X] (pinch (X ^ 2 : k[X])) (FractionRing k[X]) ∧
      ¬ IsIntegrallyClosed (pinch (X ^ 2 : k[X])) :=
  ⟨isIntegralClosure_pinch (monic_X_pow 2) _,
    not_isIntegrallyClosed_pinch (monic_X_pow 2) (by simp)⟩

end Polynomial
