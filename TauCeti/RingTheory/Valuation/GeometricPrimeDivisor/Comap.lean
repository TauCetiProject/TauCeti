/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.GeometricPrimeDivisor
import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import TauCeti.RingTheory.Valuation.KroneckerDimension
import TauCeti.RingTheory.Valuation.ResidueCharacteristic

/-!
# Prime divisors along algebraic extensions

Let `L / K` be an algebraic field extension and `A` a valuation subring of `L`, with restriction
`A ∩ K = A.comap (algebraMap K L)`. If `A` is a prime divisor of `L`
(`ValuationSubring.IsPrimeDivisor`), then `A ∩ K` is a prime divisor of `K`, and it is geometric
when `A` is. For a finite extension the converse holds as well, so a valuation subring of `L` is a
(geometric) prime divisor exactly when its restriction to `K` is one. For instance the
`(t - √2)`-adic valuation ring of `ℚ(√2)(t)` restricts to the `(t² - 2)`-adic valuation ring of
`ℚ(t)`, both geometric prime divisors, and the valuation rings of `ℚ(i)` at the primes above `p`
restrict to the arithmetic prime divisor `ℤ_(p)` of `ℚ`.

Each condition in the definition of a prime divisor transfers separately.

* Discreteness: the value group of `A ∩ K` is a nontrivial subgroup of that of `A`, and for `L / K`
  finite it has finite index (`ValuationSubring.isDiscreteValuationRing_comap_algebraMap`,
  `ValuationSubring.isDiscreteValuationRing_of_isDiscreteValuationRing_comap`).
* The Kronecker dimension: it is unchanged by the algebraic extension `L / K`
  (`TauCeti.lift_kroneckerDimension_eq_of_isAlgebraic`) and by the algebraic extension of residue
  fields (`ValuationSubring.lift_kroneckerDimension_residueField_comap`).
* The characteristic: `K` and `L` have the same characteristic, and so do the two residue fields
  (`ValuationSubring.ringChar_residueField_comap`).

No finite generation is assumed. Without finiteness of `L / K` the converse fails, because
discreteness does not ascend along infinite algebraic extensions.

## Main results

* `ValuationSubring.IsPrimeDivisor.comap_algebraMap`,
  `ValuationSubring.IsGeometricPrimeDivisor.comap_algebraMap`: along an algebraic extension, a
  (geometric) prime divisor restricts to a (geometric) prime divisor.
* `ValuationSubring.isPrimeDivisor_comap_algebraMap_iff`,
  `ValuationSubring.isGeometricPrimeDivisor_comap_algebraMap_iff`: along a finite extension, a
  valuation subring is a (geometric) prime divisor exactly when its restriction is.

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Ann. of Math. (2) **198** (2023), no. 3, 1203–1227,
  [arXiv:2012.01307](https://arxiv.org/abs/2012.01307), §1.
-/

public section

universe u v

open IsLocalRing TauCeti

namespace ValuationSubring

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {A : ValuationSubring L}

/-- Along an algebraic extension, the residue field of `A ∩ K` drops the Kronecker dimension of `K`
by one exactly when the residue field of `A` drops that of `L` by one. -/
private theorem kroneckerDimension_residueField_comap_add_one_eq_iff [Algebra.IsAlgebraic K L] :
    kroneckerDimension (ResidueField (A.comap (algebraMap K L))) + 1 = kroneckerDimension K ↔
      kroneckerDimension (ResidueField A) + 1 = kroneckerDimension L := by
  rw [← Cardinal.lift_inj.{u, v} (a := kroneckerDimension (ResidueField (A.comap _)) + 1),
    ← Cardinal.lift_inj.{v, u} (a := kroneckerDimension (ResidueField A) + 1)]
  simp only [Cardinal.lift_add, Cardinal.lift_one, lift_kroneckerDimension_residueField_comap,
    lift_kroneckerDimension_eq_of_isAlgebraic K L]

/-- The residue field of `A ∩ K` has the characteristic of `K` exactly when the residue field of
`A` has the characteristic of `L`. -/
private theorem ringChar_residueField_comap_algebraMap_eq_iff :
    ringChar (ResidueField (A.comap (algebraMap K L))) = ringChar K ↔
      ringChar (ResidueField A) = ringChar L := by
  rw [ringChar_residueField_comap, Algebra.ringChar_eq K L]

variable (K) in
/-- **Restriction of prime divisors.** Along an algebraic field extension `L / K`, the restriction
`A ∩ K` of a prime divisor `A` of `L` is a prime divisor of `K`. Algebraicity is needed: the
`t`-adic valuation ring of `ℚ(t)` is a prime divisor, while its restriction to `ℚ` is all of
`ℚ`. -/
theorem IsPrimeDivisor.comap_algebraMap [Algebra.IsAlgebraic K L] (h : A.IsPrimeDivisor) :
    (A.comap (algebraMap K L)).IsPrimeDivisor :=
  have := h.isDiscreteValuationRing
  ⟨isDiscreteValuationRing_comap_algebraMap A,
    kroneckerDimension_residueField_comap_add_one_eq_iff.2
      h.kroneckerDimension_residueField_add_one⟩

/-- Along a finite field extension `L / K`, a valuation subring `A` of `L` is a prime divisor
exactly when its restriction `A ∩ K` is a prime divisor of `K`. For infinite algebraic extensions
the converse can fail, and only `ValuationSubring.IsPrimeDivisor.comap_algebraMap` remains. -/
@[simp]
theorem isPrimeDivisor_comap_algebraMap_iff [Module.Finite K L] :
    (A.comap (algebraMap K L)).IsPrimeDivisor ↔ A.IsPrimeDivisor := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap_algebraMap K⟩
  have := h.isDiscreteValuationRing
  exact ⟨isDiscreteValuationRing_of_isDiscreteValuationRing_comap K A,
    kroneckerDimension_residueField_comap_add_one_eq_iff.1
      h.kroneckerDimension_residueField_add_one⟩

variable (K) in
/-- **Restriction of geometric prime divisors.** Along an algebraic field extension `L / K`, the
restriction `A ∩ K` of a geometric prime divisor `A` of `L` is a geometric prime divisor of
`K`. -/
theorem IsGeometricPrimeDivisor.comap_algebraMap [Algebra.IsAlgebraic K L]
    (h : A.IsGeometricPrimeDivisor) : (A.comap (algebraMap K L)).IsGeometricPrimeDivisor :=
  ⟨h.toIsPrimeDivisor.comap_algebraMap K,
    ringChar_residueField_comap_algebraMap_eq_iff.2 h.ringChar_residueField⟩

/-- Along a finite field extension `L / K`, a valuation subring `A` of `L` is a geometric prime
divisor exactly when its restriction `A ∩ K` is a geometric prime divisor of `K`. -/
@[simp]
theorem isGeometricPrimeDivisor_comap_algebraMap_iff [Module.Finite K L] :
    (A.comap (algebraMap K L)).IsGeometricPrimeDivisor ↔ A.IsGeometricPrimeDivisor := by
  rw [isGeometricPrimeDivisor_iff_isPrimeDivisor_and_ringChar,
    isGeometricPrimeDivisor_iff_isPrimeDivisor_and_ringChar, isPrimeDivisor_comap_algebraMap_iff,
    ringChar_residueField_comap_algebraMap_eq_iff]

end ValuationSubring
