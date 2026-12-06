/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Norm
public import TauCeti.RingTheory.ClassGroup.RelNorm
public import TauCeti.RingTheory.DedekindDomain.Ideal.Away

/-!
# The relative norm of invertible fractional ideals

Let `S / R` be a finite extension of Dedekind domains, with fraction fields `L` and `K`. Mathlib's
relative ideal norm `Ideal.relNorm R : Ideal S →*₀ Ideal R` is multiplicative on the nonzero
integral ideals, and the invertible fractional ideals of `S` are the quotients of those
(`TauCeti.NumberFieldArithmetic.integralIdealsAwayLocalizationMap` for the empty set of primes).
By the universal property of this localization the relative norm extends uniquely to a group
homomorphism `FractionalIdeal.relNorm R K : (FractionalIdeal S⁰ L)ˣ →* (FractionalIdeal R⁰ K)ˣ`.

It is the finite part of the norm map on Arakelov divisors: it sends the principal fractional
ideal of `x ∈ Lˣ` to that of `N_{L/K}(x)`, preserves the absolute norm when `R` and `S` are rings of
integers, and induces `ClassGroup.relNorm` on ideal classes.

## Main definitions

* `FractionalIdeal.relNorm R K`: the relative norm of invertible fractional ideals.

## Main results

* `FractionalIdeal.units_monoidHom_ext`: a monoid homomorphism out of the invertible fractional
  ideals is determined by its values on the nonzero integral ideals.
* `FractionalIdeal.relNorm_mk0`: on a nonzero integral ideal, `relNorm` is `Ideal.relNorm`.
* `FractionalIdeal.relNorm_toPrincipalIdeal`: `N((x)) = (N_{L/K}(x))` for `x ∈ Lˣ`.
* `FractionalIdeal.relNorm_map_extendedHom`: `N(𝔞 S) = 𝔞 ^ [S : R]`.
* `FractionalIdeal.absNorm_relNorm`: `N_{K/ℚ}(N_{L/K}(𝔞)) = N_{L/ℚ}(𝔞)`.
* `ClassGroup.mk_relNorm`: the class of `N_{L/K}(𝔞)` is `ClassGroup.relNorm` of the class of `𝔞`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter III, §1.
-/

public section

noncomputable section

open IsDedekindDomain TauCeti.NumberFieldArithmetic
open scoped nonZeroDivisors

namespace FractionalIdeal

section Ext

variable {S L : Type*} [CommRing S] [IsDedekindDomain S] [Field L] [Algebra S L]
  [IsFractionRing S L]

/-- The canonical equivalence from the invertible fractional ideals away from no prime sends the
image of a nonzero integral ideal to `FractionalIdeal.mk0`. -/
private theorem idealsAwayEmptyEquiv_integralIdealsAwayHom
    (I : integralIdealsAway (∅ : Finset (HeightOneSpectrum S))) :
    idealsAwayEmptyEquiv L (integralIdealsAwayHom L ∅ I) =
      mk0 L ⟨I, integralIdealsAway_le_nonZeroDivisors ∅ I.property⟩ :=
  Units.ext <| by simp

/-- **Homomorphisms out of the invertible fractional ideals are determined on the integral
ideals.** Every invertible fractional ideal is a quotient of two nonzero integral ideals. -/
theorem units_monoidHom_ext {M : Type*} [Monoid M] {f g : (FractionalIdeal S⁰ L)ˣ →* M}
    (h : ∀ I : (Ideal S)⁰, f (mk0 L I) = g (mk0 L I)) : f = g := by
  have hfg := (integralIdealsAwayLocalizationMap L
    (∅ : Finset (HeightOneSpectrum S))).epic_of_localizationMap
      (j := f.comp (idealsAwayEmptyEquiv L).toMonoidHom)
      (k := g.comp (idealsAwayEmptyEquiv L).toMonoidHom) <| MonoidHom.ext fun I ↦ by
        simp only [MonoidHom.comp_apply, Submonoid.LocalizationMap.toMonoidHom_apply,
          integralIdealsAwayLocalizationMap_apply, MulEquiv.coe_toMonoidHom,
          idealsAwayEmptyEquiv_integralIdealsAwayHom]
        exact h _
  ext1 J
  simpa using congr($hfg ((idealsAwayEmptyEquiv L).symm J))

end Ext

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R]
  [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  (K : Type*) {L : Type*} [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra S L]
  [IsFractionRing S L]

/-- The **relative norm** `N_{L/K}` of invertible fractional ideals, the unique group homomorphism
extending Mathlib's `Ideal.relNorm` from the nonzero integral ideals of `S`
(`FractionalIdeal.relNorm_mk0`). -/
def relNorm : (FractionalIdeal S⁰ L)ˣ →* (FractionalIdeal R⁰ K)ˣ :=
  ((integralIdealsAwayLocalizationMap L (∅ : Finset (HeightOneSpectrum S))).lift
    (g := ((mk0 K).comp (Ideal.relNorm0 R)).comp
      (Submonoid.inclusion (integralIdealsAway_le_nonZeroDivisors ∅)))
    fun _ ↦ Group.isUnit _).comp (idealsAwayEmptyEquiv L).symm.toMonoidHom

/-- On a nonzero integral ideal the relative norm of fractional ideals is Mathlib's relative norm
`Ideal.relNorm`. This is the computation rule for `FractionalIdeal.relNorm`. -/
@[simp]
theorem relNorm_mk0 (I : (Ideal S)⁰) :
    relNorm R K (mk0 L I) = mk0 K (Ideal.relNorm0 R I) := by
  have hI : (I : Ideal S) ∈ integralIdealsAway (∅ : Finset (HeightOneSpectrum S)) :=
    mem_integralIdealsAway_iff.mpr
      ⟨by simpa using mem_nonZeroDivisors_iff_ne_zero.mp I.property, by simp⟩
  have he : (idealsAwayEmptyEquiv L).symm (mk0 L I) =
      integralIdealsAwayLocalizationMap L ∅ ⟨I, hI⟩ := by
    rw [MulEquiv.symm_apply_eq, integralIdealsAwayLocalizationMap_apply,
      idealsAwayEmptyEquiv_integralIdealsAwayHom]
  rw [relNorm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he,
    Submonoid.LocalizationMap.lift_eq, MonoidHom.comp_apply, MonoidHom.comp_apply]
  exact congrArg (fun J ↦ mk0 K (Ideal.relNorm0 R J)) (Subtype.ext (Submonoid.coe_inclusion _ _))

variable {R K}

variable (L S) in
/-- **The relative norm of an extended ideal is a power**: `N_{L/K}(𝔞 S) = 𝔞 ^ [S : R]` for an
invertible fractional ideal `𝔞` of `R`, extended along `R → S` by Mathlib's
`FractionalIdeal.extendedHom`. -/
@[simp]
theorem relNorm_map_extendedHom (J : (FractionalIdeal R⁰ K)ˣ) :
    relNorm R K (Units.map (extendedHom (A := R) (K := K) L S :
        FractionalIdeal R⁰ K →* FractionalIdeal S⁰ L) J) =
      J ^ Module.finrank R S := by
  have h := units_monoidHom_ext
    (f := (relNorm R K).comp
      (Units.map (extendedHom (A := R) (K := K) L S :
        FractionalIdeal R⁰ K →* FractionalIdeal S⁰ L)))
    (g := powMonoidHom (Module.finrank R S)) fun I : (Ideal R)⁰ ↦ by
      have he : Units.map (extendedHom (A := R) (K := K) L S :
          FractionalIdeal R⁰ K →* FractionalIdeal S⁰ L) (mk0 K I) =
            mk0 L (ClassGroup.extendedIdeal R S I) :=
        Units.ext (by simp)
      rw [MonoidHom.comp_apply, he, relNorm_mk0, Ideal.relNorm0_extendedIdeal, map_pow,
        powMonoidHom_apply]
  exact congr($h J)

/-- The class of the relative norm of an invertible fractional ideal is the relative norm
`ClassGroup.relNorm` of its class. -/
@[simp]
theorem _root_.ClassGroup.mk_relNorm (J : (FractionalIdeal S⁰ L)ˣ) :
    ClassGroup.mk K (relNorm R K J) = ClassGroup.relNorm R (ClassGroup.mk L J) := by
  have h := units_monoidHom_ext (f := (ClassGroup.mk K).comp (relNorm R K))
    (g := (ClassGroup.relNorm R).comp (ClassGroup.mk L)) fun I : (Ideal S)⁰ ↦ by
      simp only [MonoidHom.comp_apply, relNorm_mk0, ClassGroup.mk_mk0, ClassGroup.relNorm_mk0]
  exact congr($h J)

section Principal

variable [Algebra K L] [FiniteDimensional K L] [Algebra R L] [IsScalarTower R K L]
  [IsScalarTower R S L] [IsIntegralClosure S R L]

/-- **The relative norm of a principal fractional ideal** is generated by the field norm:
`N_{L/K}((x)) = (N_{L/K}(x))` for `x ∈ Lˣ`. -/
@[simp]
theorem relNorm_toPrincipalIdeal (x : Lˣ) :
    relNorm R K (toPrincipalIdeal S L x) =
      toPrincipalIdeal R K (Units.map (Algebra.norm K : L →* K) x) := by
  -- the principal ideal of a nonzero integral element `a` is `mk0` of `(a)`, whose relative norm
  -- is generated by `Algebra.intNorm R S a`, and the image of that in `K` is the field norm
  have key (a : S) (ha : algebraMap S L a ≠ 0) :
      relNorm R K (toPrincipalIdeal S L (Units.mk0 _ ha)) =
        toPrincipalIdeal R K (Units.map (Algebra.norm K : L →* K) (Units.mk0 _ ha)) := by
    have hspan : Ideal.span {a} ∈ (Ideal S)⁰ :=
      mem_nonZeroDivisors_of_ne_zero (by simpa using fun h ↦ ha (by simp [h]))
    rw [show toPrincipalIdeal S L (Units.mk0 _ ha) = mk0 L ⟨_, hspan⟩ from
      Units.ext (by simp [coeIdeal_span_singleton]), relNorm_mk0]
    ext1
    simp [Ideal.relNorm_singleton, coeIdeal_span_singleton,
      Algebra.algebraMap_intNorm (K := K) (L := L)]
  obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective (A := S) (x : L)
  have hb' : algebraMap S L b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have ha : algebraMap S L a ≠ 0 := fun h ↦ x.ne_zero (by rw [← hx, h, zero_div])
  rw [show x = Units.mk0 _ ha / Units.mk0 _ hb' from Units.ext (by simp [hx])]
  simp only [map_div, key]

end Principal

/-- **The relative norm preserves absolute norms**: `N_{K/ℚ}(N_{L/K}(𝔞)) = N_{L/ℚ}(𝔞)` for an
invertible fractional ideal `𝔞` of `S`, when `R` and `S` are finite free over `ℤ`. -/
@[simp]
theorem absNorm_relNorm [Module.Free ℤ R] [Module.Finite ℤ R] [Module.Free ℤ S]
    [Module.Finite ℤ S] (J : (FractionalIdeal S⁰ L)ˣ) :
    absNorm (relNorm R K J : FractionalIdeal R⁰ K) = absNorm (J : FractionalIdeal S⁰ L) := by
  have h := units_monoidHom_ext
    (f := (absNorm : FractionalIdeal R⁰ K →*₀ ℚ).toMonoidHom.comp
      ((Units.coeHom _).comp (relNorm R K)))
    (g := (absNorm : FractionalIdeal S⁰ L →*₀ ℚ).toMonoidHom.comp (Units.coeHom _))
    fun I : (Ideal S)⁰ ↦ by
      simp [coeIdeal_absNorm, Ideal.absNorm_relNorm]
  exact congr($h J)

end FractionalIdeal
