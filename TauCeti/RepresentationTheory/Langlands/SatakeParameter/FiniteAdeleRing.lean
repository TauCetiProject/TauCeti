/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup

/-!
# Satake parameters of a representation of `GL_n(𝔸ᶠ)`

Let `F` be the fraction field of a Dedekind domain `O` with finite residue fields, for example a
number field with its ring of integers, and let `𝔸ᶠ` be its ring of finite adeles. A Satake
parameter at a place `v` of a representation of `GL_n(𝔸ᶠ)` is a Satake parameter of its restriction
to `GL_n(F_v)`. For a character of the finite ideles, it exists exactly if the character is
unramified at `v`, and it is the value of the character at a uniformizer.

## Main definitions

* `Representation.HasSatakeParameterAt`: Satake parameters at a place.

## Main results

* `Representation.Equiv.hasSatakeParameterAt_iff`: invariance under isomorphism.
* `Representation.hasSatakeParameterAt_ofLinearCharacter_det_iff`: the case of a character of the
  finite ideles.
-/

public section

open IsDedekindDomain Matrix

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] {V V' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] {n : ℕ}

/-- **Satake parameters at a place.** The element `t` of `GL_n(ℂ)` is a Satake parameter at `v` of
the representation `π` of `GL_n(𝔸ᶠ)` if it is a Satake parameter of the restriction of `π` to
`GL_n(F_v)`. -/
abbrev Representation.HasSatakeParameterAt
    (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V) (v : HeightOneSpectrum O)
    (t : GL (Fin n) ℂ) : Prop :=
  Representation.HasSatakeParameter (v.adicCompletionIntegers F)
    (π.comp (FiniteAdeleRing.ofAdicCompletionGL F v)) t

/-- Isomorphic representations have the same Satake parameters at every place. -/
theorem Representation.Equiv.hasSatakeParameterAt_iff
    {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V}
    {π' : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V'} (e : π.Equiv π')
    {v : HeightOneSpectrum O} {t : GL (Fin n) ℂ} :
    π.HasSatakeParameterAt v t ↔ π'.HasSatakeParameterAt v t :=
  (e.res (FiniteAdeleRing.ofAdicCompletionGL F v)).hasSatakeParameter_iff

/-- **Satake parameters of a character at a place.** A character `χ` of the finite ideles, as a
representation of `GL₁(𝔸ᶠ)`, has the Satake parameter `t` at `v` exactly if it is trivial on the
units at `v` and `t = χ(ϖ)`, for any uniformizer `ϖ` at `v`. -/
theorem Representation.hasSatakeParameterAt_ofLinearCharacter_det_iff
    {χ : (FiniteAdeleRing O F)ˣ →* ℂˣ} {v : HeightOneSpectrum O} {t : GL (Fin 1) ℂ}
    {ϖ : v.adicCompletionIntegers F} {π : (v.adicCompletion F)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) ϖ = π) :
    (ofLinearCharacter (χ.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameterAt v t ↔
      (∀ u : (v.adicCompletionIntegers F)ˣ, χ (FiniteAdeleRing.unitsOfAdicCompletion F v
        (Units.map (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) :
          v.adicCompletionIntegers F →* v.adicCompletion F) u)) = 1) ∧
        GeneralLinearGroup.det t = χ (FiniteAdeleRing.unitsOfAdicCompletion F v π) := by
  have h : (χ.comp (GeneralLinearGroup.det (n := Fin 1))).comp
      (FiniteAdeleRing.ofAdicCompletionGL F v) =
        (χ.comp (FiniteAdeleRing.unitsOfAdicCompletion F v)).comp GeneralLinearGroup.det := by
    ext; simp
  rw [HasSatakeParameterAt, ofLinearCharacter_comp, h,
    hasSatakeParameter_ofLinearCharacter_det_iff hϖ hπ]
  simp only [MonoidHom.comp_apply]
