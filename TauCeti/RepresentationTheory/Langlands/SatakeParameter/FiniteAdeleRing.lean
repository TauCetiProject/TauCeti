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
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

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

* `Representation.HasSatakeParameterAt.isConj`, `Representation.HasSatakeParameterAt.congr_isConj`:
  the parameters at `v` form one conjugacy class.
* `Representation.exists_hasSatakeParameterAt_iff`: existence.
* `Representation.hasSatakeParameterAt_fin_zero_iff`: the case `n = 0`.
* `Representation.Equiv.hasSatakeParameterAt_iff`: invariance under isomorphism.
* `Representation.hasSatakeParameterAt_ofLinearCharacter_det_iff`: the case of a character of the
  finite ideles.
* `Representation.HasSatakeParameterAt.apply_unitsMap_eq_one_and_det_eq`: the determinant of the
  parameter and the central character.
* `Representation.HasSatakeParameterAt.ofLinearCharacter_centralCharacter`: the central character
  has the determinant as Satake parameter.
-/

public section

open IsDedekindDomain Matrix

namespace Representation

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] {V V' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] {n : ℕ}

/-- **Satake parameters at a place.** The element `t` of `GL_n(ℂ)` is a Satake parameter at `v` of
the representation `π` of `GL_n(𝔸ᶠ)` if it is a Satake parameter of the restriction of `π` to
`GL_n(F_v)`. -/
def HasSatakeParameterAt
    (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V) (v : HeightOneSpectrum O)
    (t : GL (Fin n) ℂ) : Prop :=
  HasSatakeParameter (v.adicCompletionIntegers F)
    (π.comp (FiniteAdeleRing.ofAdicCompletionGL F v)) t

variable {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V} {v : HeightOneSpectrum O}
  {t t' : GL (Fin n) ℂ}

/-- The definition of a Satake parameter at a place. -/
theorem hasSatakeParameterAt_iff :
    π.HasSatakeParameterAt v t ↔ HasSatakeParameter (v.adicCompletionIntegers F)
      (π.comp (FiniteAdeleRing.ofAdicCompletionGL F v)) t :=
  .rfl

/-- **Existence of the Satake parameter at a place.** A representation has a Satake parameter at `v`
exactly if the spherical Hecke algebra at `v` acts on its nonzero space of vectors fixed by
`GL_n(O_v)` through a character. -/
theorem exists_hasSatakeParameterAt_iff :
    (∃ t, π.HasSatakeParameterAt v t) ↔
      ∃ θ, HasSphericalCharacter
        (HeckeRing.GLn.integralGL (v.adicCompletionIntegers F) (v.adicCompletion F) (Fin n))
        (π.comp (FiniteAdeleRing.ofAdicCompletionGL F v)) θ := by
  simp only [hasSatakeParameterAt_iff, exists_hasSatakeParameter_iff]

/-- **Satake parameters at a place for `n = 0`.** Every nonzero representation of the trivial group
`GL₀(𝔸ᶠ)` has the unique element of `GL₀(ℂ)` as its Satake parameter at `v`. -/
@[simp]
theorem hasSatakeParameterAt_fin_zero_iff
    {π : Representation ℂ (GL (Fin 0) (FiniteAdeleRing O F)) V} {t : GL (Fin 0) ℂ} :
    π.HasSatakeParameterAt v t ↔ Nontrivial V :=
  hasSatakeParameterAt_iff.trans hasSatakeParameter_fin_zero_iff

namespace HasSatakeParameterAt

/-- A Satake parameter at a place is semisimple. -/
theorem isSemisimple (h : π.HasSatakeParameterAt v t) :
    Module.End.IsSemisimple t.val.mulVecLin :=
  (hasSatakeParameterAt_iff.1 h).isSemisimple

/-- **The Satake parameter at a place is unique up to conjugation.** -/
theorem isConj (h : π.HasSatakeParameterAt v t) (h' : π.HasSatakeParameterAt v t') : IsConj t t' :=
  (hasSatakeParameterAt_iff.1 h).isConj (hasSatakeParameterAt_iff.1 h')

/-- A conjugate of a Satake parameter at a place is a Satake parameter. -/
theorem congr_isConj (h : π.HasSatakeParameterAt v t) (ht : IsConj t t') :
    π.HasSatakeParameterAt v t' :=
  hasSatakeParameterAt_iff.2 ((hasSatakeParameterAt_iff.1 h).congr_isConj ht)

/-- A semisimple matrix with the characteristic polynomial of a Satake parameter at a place is a
Satake parameter there. -/
theorem congr_charpoly (h : π.HasSatakeParameterAt v t)
    (ht' : Module.End.IsSemisimple t'.val.mulVecLin) (ht : t.val.charpoly = t'.val.charpoly) :
    π.HasSatakeParameterAt v t' :=
  hasSatakeParameterAt_iff.2 ((hasSatakeParameterAt_iff.1 h).congr_charpoly ht' ht)

/-- **The Satake parameter at a place and the central character.** If scalar matrices act on `π`
through a character `ω` of the finite ideles and `π` has the Satake parameter `t` at `v`, then `ω`
is trivial on the units at `v`, and `det t = ω(ϖ)` for every uniformizer `ϖ` at `v`. -/
theorem apply_unitsMap_eq_one_and_det_eq (h : π.HasSatakeParameterAt v t)
    {ω : (FiniteAdeleRing O F)ˣ →* ℂˣ}
    (hω : ∀ z x, π (GeneralLinearGroup.scalar (Fin n) z) x = (ω z : ℂ) • x)
    {ϖ : v.adicCompletionIntegers F} {π' : (v.adicCompletion F)ˣ} (hϖ : Irreducible ϖ)
    (hπ' : algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) ϖ = π') :
    (∀ u : (v.adicCompletionIntegers F)ˣ, ω (FiniteAdeleRing.unitsOfAdicCompletion F v
      (Units.map (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) :
        v.adicCompletionIntegers F →* v.adicCompletion F) u)) = 1) ∧
      GeneralLinearGroup.det t = ω (FiniteAdeleRing.unitsOfAdicCompletion F v π') :=
  (hasSatakeParameterAt_iff.1 h).apply_unitsMap_eq_one_and_det_eq
    (ω := ω.comp (FiniteAdeleRing.unitsOfAdicCompletion F v))
    (fun z x ↦ by simp [FiniteAdeleRing.ofAdicCompletionGL_scalar, hω]) hϖ hπ'

end HasSatakeParameterAt

/-- Isomorphic representations have the same Satake parameters at every place. -/
theorem Equiv.hasSatakeParameterAt_iff
    {π' : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V'} (e : π.Equiv π') :
    π.HasSatakeParameterAt v t ↔ π'.HasSatakeParameterAt v t := by
  rw [Representation.hasSatakeParameterAt_iff, Representation.hasSatakeParameterAt_iff,
    (e.res (FiniteAdeleRing.ofAdicCompletionGL F v)).hasSatakeParameter_iff]

/-- A character `χ` of the finite ideles, as a representation of `GL₁(𝔸ᶠ)`, has the same Satake
parameters at `v` as its restriction to `F_vˣ`, as a representation of `GL₁(F_v)`. -/
theorem hasSatakeParameterAt_ofLinearCharacter_comp_det_iff
    {χ : (FiniteAdeleRing O F)ˣ →* ℂˣ} {t : GL (Fin 1) ℂ} :
    (ofLinearCharacter (χ.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameterAt v t ↔
      (ofLinearCharacter ((χ.comp (FiniteAdeleRing.unitsOfAdicCompletion F v)).comp
        (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameter
          (v.adicCompletionIntegers F) t := by
  have h : (χ.comp (GeneralLinearGroup.det (n := Fin 1))).comp
      (FiniteAdeleRing.ofAdicCompletionGL F v) =
        (χ.comp (FiniteAdeleRing.unitsOfAdicCompletion F v)).comp GeneralLinearGroup.det := by
    ext; simp
  rw [hasSatakeParameterAt_iff, ofLinearCharacter_comp, h]

/-- **Satake parameters of a character at a place.** A character `χ` of the finite ideles, as a
representation of `GL₁(𝔸ᶠ)`, has the Satake parameter `t` at `v` exactly if it is trivial on the
units at `v` and `t = χ(ϖ)`, for any uniformizer `ϖ` at `v`. -/
theorem hasSatakeParameterAt_ofLinearCharacter_det_iff
    {χ : (FiniteAdeleRing O F)ˣ →* ℂˣ} {t : GL (Fin 1) ℂ}
    {ϖ : v.adicCompletionIntegers F} {π : (v.adicCompletion F)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) ϖ = π) :
    (ofLinearCharacter (χ.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameterAt v t ↔
      (∀ u : (v.adicCompletionIntegers F)ˣ, χ (FiniteAdeleRing.unitsOfAdicCompletion F v
        (Units.map (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) :
          v.adicCompletionIntegers F →* v.adicCompletion F) u)) = 1) ∧
        GeneralLinearGroup.det t = χ (FiniteAdeleRing.unitsOfAdicCompletion F v π) := by
  rw [hasSatakeParameterAt_ofLinearCharacter_comp_det_iff,
    hasSatakeParameter_ofLinearCharacter_det_iff hϖ hπ]
  simp only [MonoidHom.comp_apply]

/-- **Powers of a character that is unramified at a place**: if `χ` has the Satake parameter `s` at
`v` as a representation of `GL₁(𝔸ᶠ)`, then `χ ^ k` has the Satake parameter `s ^ k` at `v`. -/
theorem HasSatakeParameterAt.ofLinearCharacter_zpow
    {χ : (FiniteAdeleRing O F)ˣ →* ℂˣ} {s : GL (Fin 1) ℂ}
    (h : (ofLinearCharacter
      (χ.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameterAt v s) (k : ℤ) :
    (ofLinearCharacter
      ((χ ^ k).comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameterAt v (s ^ k) := by
  rw [hasSatakeParameterAt_ofLinearCharacter_comp_det_iff] at h ⊢
  have h' : (χ ^ k).comp (FiniteAdeleRing.unitsOfAdicCompletion F v) =
      χ.comp (FiniteAdeleRing.unitsOfAdicCompletion F v) ^ k := by
    ext; simp
  exact h' ▸ h.ofLinearCharacter_zpow k

/-- **The Satake parameter of the central character.** If scalar matrices act on `π` through a
character `ω` of the finite ideles and `π` has the Satake parameter `t` at `v`, then `ω` has the
Satake parameter `det t` at `v`, as a representation of `GL₁(𝔸ᶠ)`. -/
theorem HasSatakeParameterAt.ofLinearCharacter_centralCharacter (h : π.HasSatakeParameterAt v t)
    {ω : (FiniteAdeleRing O F)ˣ →* ℂˣ}
    (hω : ∀ z x, π (GeneralLinearGroup.scalar (Fin n) z) x = (ω z : ℂ) • x) :
    (ofLinearCharacter (ω.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameterAt v
      (GeneralLinearGroup.scalar (Fin 1) (GeneralLinearGroup.det t)) := by
  obtain ⟨ϖ, π', hϖ, hπ'⟩ :=
    IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit (v.adicCompletionIntegers F)
      (v.adicCompletion F)
  rw [hasSatakeParameterAt_ofLinearCharacter_det_iff hϖ hπ',
    GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]
  exact h.apply_unitsMap_eq_one_and_det_eq hω hϖ hπ'

end Representation
