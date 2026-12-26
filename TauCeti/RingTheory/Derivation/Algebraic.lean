/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.RingTheory.Derivation.Basic

/-!
# Derivations vanish on separable elements

Let `D : S → N` be a derivation, into an `S`-module `N`, vanishing on a subalgebra `B` of `S`.
Then `D` is `B`-linear, so `0 = D (p(x)) = p'(x) • D x` whenever `x ∈ S` is a root of a polynomial
`p` over `B`. Hence `D x = 0` as soon as `p'(x)` acts injectively on `N`, for instance when `S` is
a domain, `N` is torsion-free and `p'(x) ≠ 0`. Such a polynomial exists when `x` is separable over
the fraction field of `B`: clear denominators in the minimal polynomial. In characteristic zero
every element algebraic over `B` is separable over its fraction field.

Algebraicity alone does not suffice in positive characteristic: in characteristic `q` the
derivation `d/dX` of `𝔽_q[X]` vanishes on the subalgebra `𝔽_q[X^q]`, over which `X` is algebraic,
but not on `X`.

This is the algebraic input to the nonvanishing of the Jacobian determinant of a family of
polynomials over which the polynomial ring is algebraic in characteristic zero
(`SymmetricAlgebra.jacobian_ne_zero`), or whose fraction field is separable over the fraction
field of the generated subalgebra (`Representation.jacobian_ne_zero_of_surjective_aeval`).

## Main results

* `Derivation.apply_eq_zero_of_isSMulRegular_aeval_derivative`: a derivation vanishing on a
  subalgebra vanishes at every root `x` of a polynomial `p` over it such that `p'(x)` acts
  injectively on the target.
* `Derivation.apply_eq_zero_of_isSeparable`: a derivation into a torsion-free module, vanishing
  on a subalgebra, vanishes on every element separable over the fraction field of the subalgebra.
* `Derivation.apply_eq_zero_of_isAlgebraic`: in a domain of characteristic zero, a derivation into
  a torsion-free module vanishing on a subalgebra vanishes on every element algebraic over it.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990),
  Chapter 3, for this argument in the proof of the Jacobian criterion.
-/

public section

open Polynomial

namespace Derivation

variable {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N]
  [Module S N]

/-- If a derivation `D : S → N` vanishes on a subalgebra `B`, then it vanishes at every root
`x ∈ S` of a polynomial `p` over `B` at which `p'(x)` acts injectively on `N`: indeed
`0 = D (p(x)) = p'(x) • D x`. -/
theorem apply_eq_zero_of_isSMulRegular_aeval_derivative (D : Derivation R S N)
    {B : Subalgebra R S} (hD : ∀ b ∈ B, D b = 0) {x : S} {p : B[X]} (hp : aeval x p = 0)
    (hp' : IsSMulRegular N (aeval x (derivative p))) : D x = 0 := by
  -- Since `D` vanishes on `B`, it is a derivation over `B`.
  have h := (D.ofMapAlgebraMap (R := B) fun b ↦ hD b b.property).map_aeval p x
  rw [hp, map_zero, congrFun (coe_ofMapAlgebraMap (R := B) D fun b ↦ hD b b.property) x] at h
  exact hp' (h.symm.trans (smul_zero _).symm)

/-- **A derivation vanishes on separable elements.** Let `B` be a subalgebra of a ring `S`, let
`K` be the fraction field of `B` and `L` a field extension of `K` containing `S`. A derivation of
`S` into a torsion-free `S`-module, vanishing on `B`, vanishes on every element of `S` which is
separable over `K`. -/
theorem apply_eq_zero_of_isSeparable [Module.IsTorsionFree S N] (D : Derivation R S N)
    {B : Subalgebra R S} (hD : ∀ b ∈ B, D b = 0) (K L : Type*) [Field K] [Field L] [Algebra B K]
    [IsFractionRing B K] [Algebra S L] [FaithfulSMul S L] [Algebra K L] [IsScalarTower B K L]
    {x : S} (hx : IsSeparable K (algebraMap S L x)) : D x = 0 := by
  have hinj : Function.Injective (algebraMap S L) := FaithfulSMul.algebraMap_injective S L
  have : IsDomain S := hinj.isDomain (algebraMap S L)
  -- Clear denominators in the minimal polynomial of `x` over `K`.
  obtain ⟨b, hb, hq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors B) (minpoly K (algebraMap S L x))
  set q := IsLocalization.integerNormalization (nonZeroDivisors B) (minpoly K (algebraMap S L x))
  rw [← algebraMap_smul K b, smul_eq_C_mul] at hq
  have hbL : algebraMap K L (algebraMap B K b) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  refine D.apply_eq_zero_of_isSMulRegular_aeval_derivative hD (p := q)
    ((aeval_algebraMap_eq_zero_iff_of_injective hinj).1 ?_)
    (IsRegular.of_ne_zero fun h ↦ ?_).isSMulRegular
  · exact IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval _ _)
  · rw [← aeval_algebraMap_eq_zero_iff_of_injective hinj, ← aeval_map_algebraMap K,
      ← derivative_map, hq] at h
    simp [hbL, hx.aeval_derivative_ne_zero (minpoly.aeval K (algebraMap S L x))] at h

attribute [local instance] FractionRing.liftAlgebra in
/-- In a domain of characteristic zero, a derivation into a torsion-free module vanishing on a
subalgebra `B` vanishes on every element algebraic over `B`: algebraic elements are separable
over the fraction field of `B`. -/
theorem apply_eq_zero_of_isAlgebraic [IsDomain S] [CharZero S] [Module.IsTorsionFree S N]
    (D : Derivation R S N) {B : Subalgebra R S} (hD : ∀ b ∈ B, D b = 0) {x : S}
    (hx : IsAlgebraic B x) : D x = 0 := by
  have : CharZero (FractionRing S) := IsFractionRing.charZero_of_isFractionRing S
  have : CharZero (FractionRing B) := (algebraMap (FractionRing B) (FractionRing S)).charZero
  have halg := (IsFractionRing.isAlgebraic_iff B (FractionRing B) (FractionRing S)).1
    (hx.algebraMap (A := FractionRing S))
  exact D.apply_eq_zero_of_isSeparable hD (FractionRing B) (FractionRing S)
    (minpoly.irreducible halg.isIntegral).separable

end Derivation
