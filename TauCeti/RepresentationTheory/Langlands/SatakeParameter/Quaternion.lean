/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Adelic.FinitePlace
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.SplitAlgebra
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField.Basic
import TauCeti.Algebra.Quaternion.SpecialLinear

/-!
# Satake parameters of a representation of the unit group of a quaternion algebra

Let `F` be the fraction field of a Dedekind domain `O` with finite residue fields, for example a
number field with its ring of integers, let `𝔸ᶠ` be its ring of finite adeles, and let `a, b ∈ F`.
A Satake parameter at a place `v` of a representation of `ℍ[𝔸ᶠ,a,b]ˣ` is a Satake parameter of its
restriction to the local points `ℍ[F_v,a,b]ˣ`. It can only exist if `ℍ[F_v,a,b]` is isomorphic to
`M₂(F_v)`, and it is then computed by any such isomorphism. For a number field and `a, b ≠ 0` this
excludes finitely many places.

Locally, a matrix presentation of a quaternion algebra carries the reduced norm to the determinant.
So a character composed with the reduced norm has the Satake parameters of the same character
composed with the determinant.

## Main definitions

* `Representation.HasSplitSatakeParameterAt`: Satake parameters at a place.

## Main results

* `Representation.HasSplitSatakeParameterAt.isConj`,
  `Representation.HasSplitSatakeParameterAt.congr_isConj`: the parameters at `v` form one conjugacy
  class.
* `Representation.exists_hasSplitSatakeParameterAt_iff`: existence.
* `Representation.HasSplitSatakeParameterAt.nonempty_algEquiv`: they exist only at split places.
* `Representation.Equiv.hasSplitSatakeParameterAt_iff`: invariance under isomorphism.
* `Representation.HasSplitSatakeParameterAt.apply_unitsMap_eq_one_and_det_eq`: the determinant of
  the parameter and the central character.
* `Representation.hasSplitSatakeParameter_ofLinearCharacter_normForm_iff`: the local parameters of a
  character composed with the reduced norm.
-/

public section

open IsDedekindDomain IsLocalRing Matrix TauCeti.QuaternionAlgebra
open _root_.QuaternionAlgebra
open scoped Quaternion

namespace Representation

section Local

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K] {c₁ c₂ c₃ : K}

/-- **Characters of the reduced norm.** For a character `χ` of `Kˣ` and a quaternion algebra `D`
over `K`, the representation `χ ∘ Nrd` of `Dˣ` has the Satake parameter `t` exactly if `D` is split
and the representation `χ ∘ det` of `GL₂(K)` has the Satake parameter `t`. -/
@[simp]
theorem hasSplitSatakeParameter_ofLinearCharacter_normForm_iff {χ : Kˣ →* ℂˣ}
    {t : GL (Fin 2) ℂ} :
    (ofLinearCharacter
        (χ.comp (Units.map (normFormMonoidHom c₁ c₂ c₃)))).HasSplitSatakeParameter R K t ↔
      Nonempty (Matrix (Fin 2) (Fin 2) K ≃ₐ[K] ℍ[K,c₁,c₂,c₃]) ∧
        (ofLinearCharacter
          (χ.comp (GeneralLinearGroup.det (n := Fin 2)))).HasSatakeParameter R t := by
  have key (e : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] ℍ[K,c₁,c₂,c₃]) :
      (ofLinearCharacter (χ.comp (Units.map (normFormMonoidHom c₁ c₂ c₃)))).comp
          (Units.mapEquiv e.toMulEquiv : GL (Fin 2) K →* ℍ[K,c₁,c₂,c₃]ˣ) =
        ofLinearCharacter (χ.comp (GeneralLinearGroup.det (n := Fin 2))) := by
    rw [ofLinearCharacter_comp, MonoidHom.comp_assoc]
    refine congrArg (fun f ↦ ofLinearCharacter (χ.comp f)) (MonoidHom.ext fun g ↦ Units.ext ?_)
    simpa using (det_apply_eq_normForm_of_algEquiv_matrix e.symm (e g.val)).symm
  rw [hasSplitSatakeParameter_iff]
  simp only [key, exists_const_iff]

end Local

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] {a b : F} {V V' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V']

/-- **Satake parameters at a place.** The element `t` of `GL₂(ℂ)` is a Satake parameter at `v` of
the representation `π` of `ℍ[𝔸ᶠ,a,b]ˣ` if it is a Satake parameter of the restriction of `π` to
`ℍ[F_v,a,b]ˣ`. This requires that `ℍ[F_v,a,b]` is isomorphic to `M₂(F_v)`. -/
def HasSplitSatakeParameterAt
    (π : Representation ℂ ℍ[FiniteAdeleRing O F,algebraMap F _ a,algebraMap F _ b]ˣ V)
    (v : HeightOneSpectrum O) (t : GL (Fin 2) ℂ) : Prop :=
  HasSplitSatakeParameter (v.adicCompletionIntegers F) (v.adicCompletion F)
    (π.comp (unitsOfAdicCompletion a b v)) t

variable {π : Representation ℂ ℍ[FiniteAdeleRing O F,algebraMap F _ a,algebraMap F _ b]ˣ V}
  {v : HeightOneSpectrum O} {t t' : GL (Fin 2) ℂ}

/-- The definition of a Satake parameter at a place. -/
theorem hasSplitSatakeParameterAt_iff :
    π.HasSplitSatakeParameterAt v t ↔
      HasSplitSatakeParameter (v.adicCompletionIntegers F) (v.adicCompletion F)
        (π.comp (unitsOfAdicCompletion a b v)) t :=
  .rfl

/-- **Existence of the Satake parameter at a place.** A representation has a Satake parameter at `v`
exactly if the quaternion algebra splits at `v` and, for some matrix presentation, the spherical
Hecke algebra acts through a character on the nonzero space of vectors fixed by the image of
`GL₂(O_v)`. -/
theorem exists_hasSplitSatakeParameterAt_iff :
    (∃ t, π.HasSplitSatakeParameterAt v t) ↔
      ∃ (e : Matrix (Fin 2) (Fin 2) (v.adicCompletion F) ≃ₐ[v.adicCompletion F]
        ℍ[v.adicCompletion F,algebraMap F _ a,algebraMap F _ b]) (θ : _), HasSphericalCharacter
          (HeckeRing.GLn.integralGL (v.adicCompletionIntegers F) (v.adicCompletion F) (Fin 2))
          ((π.comp (unitsOfAdicCompletion a b v)).comp
            (Units.mapEquiv e.toMulEquiv : GL (Fin 2) (v.adicCompletion F) →*
              ℍ[v.adicCompletion F,algebraMap F _ a,algebraMap F _ b]ˣ)) θ := by
  simp only [hasSplitSatakeParameterAt_iff, exists_hasSplitSatakeParameter_iff]

namespace HasSplitSatakeParameterAt

/-- A Satake parameter at a place is semisimple. -/
theorem isSemisimple (h : π.HasSplitSatakeParameterAt v t) :
    Module.End.IsSemisimple t.val.mulVecLin :=
  (hasSplitSatakeParameterAt_iff.1 h).isSemisimple

/-- Satake parameters exist only at the places where the quaternion algebra splits. -/
theorem nonempty_algEquiv (h : π.HasSplitSatakeParameterAt v t) :
    Nonempty (Matrix (Fin 2) (Fin 2) (v.adicCompletion F) ≃ₐ[v.adicCompletion F]
      ℍ[v.adicCompletion F,algebraMap F _ a,algebraMap F _ b]) :=
  (hasSplitSatakeParameterAt_iff.1 h).nonempty_algEquiv

/-- **The Satake parameter at a place is unique up to conjugation.** -/
theorem isConj (h : π.HasSplitSatakeParameterAt v t) (h' : π.HasSplitSatakeParameterAt v t') :
    IsConj t t' :=
  (hasSplitSatakeParameterAt_iff.1 h).isConj (hasSplitSatakeParameterAt_iff.1 h')

/-- A conjugate of a Satake parameter at a place is a Satake parameter. -/
theorem congr_isConj (h : π.HasSplitSatakeParameterAt v t) (ht : IsConj t t') :
    π.HasSplitSatakeParameterAt v t' :=
  hasSplitSatakeParameterAt_iff.2 ((hasSplitSatakeParameterAt_iff.1 h).congr_isConj ht)

/-- **The Satake parameter at a place and the central character.** If the central finite ideles act
on `π` through a character `ω` and `π` has the Satake parameter `t` at `v`, then `ω` is trivial on
the units at `v`, and `det t = ω(ϖ)` for every uniformizer `ϖ` at `v`. -/
theorem apply_unitsMap_eq_one_and_det_eq (h : π.HasSplitSatakeParameterAt v t)
    {ω : (FiniteAdeleRing O F)ˣ →* ℂˣ}
    (hω : ∀ z x, π (Units.map (algebraMap (FiniteAdeleRing O F)
      ℍ[FiniteAdeleRing O F,algebraMap F _ a,algebraMap F _ b] : FiniteAdeleRing O F →* _) z) x =
        (ω z : ℂ) • x)
    {ϖ : v.adicCompletionIntegers F} {π' : (v.adicCompletion F)ˣ} (hϖ : Irreducible ϖ)
    (hπ' : algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) ϖ = π') :
    (∀ u : (v.adicCompletionIntegers F)ˣ, ω (FiniteAdeleRing.unitsOfAdicCompletion F v
      (Units.map (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) :
        v.adicCompletionIntegers F →* v.adicCompletion F) u)) = 1) ∧
      GeneralLinearGroup.det t = ω (FiniteAdeleRing.unitsOfAdicCompletion F v π') :=
  (hasSplitSatakeParameterAt_iff.1 h).apply_unitsMap_eq_one_and_det_eq
    (ω := ω.comp (FiniteAdeleRing.unitsOfAdicCompletion F v))
    (fun z x ↦ by simp [unitsOfAdicCompletion_algebraMap, hω]) hϖ hπ'

end HasSplitSatakeParameterAt

/-- Isomorphic representations have the same Satake parameters at every place. -/
theorem Equiv.hasSplitSatakeParameterAt_iff
    {π' : Representation ℂ ℍ[FiniteAdeleRing O F,algebraMap F _ a,algebraMap F _ b]ˣ V'}
    (e : π.Equiv π') : π.HasSplitSatakeParameterAt v t ↔ π'.HasSplitSatakeParameterAt v t :=
  (e.res (unitsOfAdicCompletion a b v)).hasSplitSatakeParameter_iff

end Representation
