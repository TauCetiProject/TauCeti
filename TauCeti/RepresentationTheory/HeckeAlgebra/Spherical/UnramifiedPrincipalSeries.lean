/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Character
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Coinduced
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup

/-!
# The spherical character of an unramified principal series

Let `F` be a nonarchimedean local field and `a : m → kˣ` a family of units of a commutative
semiring. The unramified principal series of `a` (`Representation.unramifiedPrincipalSeries`) is the
coinduction to `GL_m(F)` of the character `∏ j, a j ^ v_F(b j j)` of an upper triangular matrix `b`
(`TauCeti.unramifiedTorusCharacter`), without a normalisation by the square root of the modulus
character. The inducing character is
trivial on the integral matrices, so by the Iwasawa decomposition the spherical Hecke algebra of
`GL_m(F)` acts on the `GL_m(𝒪[F])`-fixed vectors through a character, which is
`Representation.coindHeckeCharacter`.

## Main definitions

* `Representation.unramifiedPrincipalSeries`: the unramified principal series of `a`.

## Main results

* `Representation.ofLinearCharacter_unramifiedTorusCharacter_comp_diag_of_mem_integralGL`: the
  inducing character is trivial on the integral matrices.
* `Representation.hasSphericalCharacter_unramifiedPrincipalSeries`: the unramified principal
  series of `a` has the spherical character `Representation.coindHeckeCharacter`.

## References

* P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33.1 (1979),
  §3–4.
-/

public section

open HeckeRing.GLn Matrix TauCeti ValuativeRel

namespace Representation

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {k m : Type*} [CommSemiring k] [Fintype m] [LinearOrder m]

variable (F) in
/-- The unramified principal series of `a : m → kˣ`: the coinduction to `GL_m(F)` of the character
`∏ j, a j ^ v_F(b j j)` of an upper triangular matrix `b`. It consists of all functions with the
equivariance property, not only of the smooth vectors, and it is not normalised by a square root of
the modulus character. -/
noncomputable abbrev unramifiedPrincipalSeries (a : m → kˣ) :=
  coind (upperTriangularGroup m F).subtype
    ((ofLinearCharacter (unramifiedTorusCharacter F a)).comp UpperTriangularGroup.diag)

/-- The character of the upper triangular matrices attached to an unramified character of the
diagonal torus is trivial on the integral matrices. -/
theorem ofLinearCharacter_unramifiedTorusCharacter_comp_diag_of_mem_integralGL (a : m → kˣ)
    (b : upperTriangularGroup m F) (hb : (b : GL m F) ∈ integralGL 𝒪[F] F m) :
    (ofLinearCharacter (unramifiedTorusCharacter F a)).comp UpperTriangularGroup.diag b = 1 := by
  refine (ofLinearCharacter_apply_eq_one_iff _).2 <|
    unramifiedTorusCharacter_apply_of_valuation_eq_one a fun i ↦ ?_
  obtain ⟨u, hu⟩ := diag_mem_range_unitsMap_of_mem_integralGL (R := 𝒪[F]) hb i
  exact (normalizedValuation_eq_one_iff _).1 (hu ▸ normalizedValuation_integerUnits u)

/-- **The spherical character of an unramified principal series.** For every `a : m → kˣ`, the
spherical Hecke algebra of `GL_m(F)` acts on the `GL_m(𝒪[F])`-fixed vectors of the unramified
principal series of `a` through the character `Representation.coindHeckeCharacter`. The coefficients
`k` can be any nontrivial commutative semiring. -/
theorem hasSphericalCharacter_unramifiedPrincipalSeries [Nontrivial k] (a : m → kˣ) :
    (unramifiedPrincipalSeries F a).HasSphericalCharacter (integralGL 𝒪[F] F m)
      (coindHeckeCharacter _ (exists_eq_upperTriangular_mul 𝒪[F])
        (ofLinearCharacter_unramifiedTorusCharacter_comp_diag_of_mem_integralGL a)) :=
  hasSphericalCharacter_coind _ _ _

end Representation
