/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers
import TauCeti.RingTheory.Jacobson.Semilocal

/-!
# Maximal ideals of the integers at a finite set of places

Let `R` be a Dedekind domain with fraction field `K` and `S` a finite set of height one primes of
`R`. The integers `O = ∏_{v ∈ S} 𝒪_v` (`IsDedekindDomain.FiniteAdeleRing.piIntegers K S`) of
`A = ∏_{v ∈ S} K_v` have finitely many maximal ideals: the reduction `O → ∏_{v ∈ S} k_v`
(`IsDedekindDomain.FiniteAdeleRing.piIntegersResidue`) is a surjective local homomorphism onto a
finite product of fields, so `O` is semilocal. With the valuation pair property of `O` in `A` and
the topological properties of `O` (`IsDedekindDomain.FiniteAdeleRing.isOpen_piIntegers`,
`IsDedekindDomain.FiniteAdeleRing.isOpen_setOf_isUnit_piIntegers`), this is one of the conditions
on the integers of `A` under which a linear functional of matrix functions over `A`, equivariant
for `GL_n(A)`, factors through the same-section partner
(`TauCeti.sameSectionPairs.exists_linear_factor`).

## Main results

* `IsDedekindDomain.FiniteAdeleRing.finite_maximalSpectrum_piIntegers`: for finite `S`, `O` has
  finitely many maximal ideals (an instance under `Finite S`).

## References

This is a property of the integers of `∏_{v ∈ S} K_v` used with
`New.sameSectionPairs.exists_linear_factor` in `New.Exchange.exists_linear_thetaLarge` in
`src/New/Determinant/Exchange/EquivariantDifference.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {S : Set (HeightOneSpectrum R)}

/-- **For a finite set `S`, `∏_{v ∈ S} 𝒪_v` has finitely many maximal ideals**: it is semilocal,
since the reduction maps it onto the finite product of fields `∏_{v ∈ S} k_v` with kernel inside
its Jacobson radical. -/
instance finite_maximalSpectrum_piIntegers [Finite S] :
    Finite (MaximalSpectrum (piIntegers K S)) :=
  (TauCeti.isSemilocalRing_iff_finite_maximalSpectrum _).1 <|
    .of_surjective_of_ker_le_jacobson _ piIntegersResidue_surjective
      (RingHom.ker_le_jacobson_of_isLocalHom _)

end IsDedekindDomain.FiniteAdeleRing
