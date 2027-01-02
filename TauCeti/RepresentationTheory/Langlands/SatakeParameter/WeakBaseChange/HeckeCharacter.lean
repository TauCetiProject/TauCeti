/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
public import TauCeti.RepresentationTheory.Langlands.DeterminantSatake
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.WeakBaseChange.Basic
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange.FinitePlace
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.PrimeDensity

/-!
# Weak base change and Hecke characters

Let `L/K` be an extension of number fields. The base change of a Hecke character `χ` of `K` is the
Hecke character `χ ∘ N_{L/K}` of `L` (`TauCeti.GlobalNumberFields.HeckeCharacter.baseChange`). At a
place `w` of `L` with residue degree `f` over the place `v` of `K`, where `χ` is unramified, its
value at a uniformizer is `χ(ϖ_v) ^ f`. So it is a weak base change of `χ` as a representation of
`GL₁`, and by strong multiplicity one for Hecke characters it is the only one among the Hecke
characters of `L`.

In the same way, if a representation `π'` of `GL_n` over the finite adeles of `L` is a weak base
change of `π`, and Hecke characters `ω` and `ω'` give the action of the scalar matrices on `π` and
`π'`, then `ω'` is the base change of `ω`.

## Main results

* `Representation.IsWeakBaseChange.eq_baseChange_of_scalar`: the central character of a weak base
  change is the base change of the central character.
* `TauCeti.Langlands.isWeakBaseChange_detRepresentation_fin_one_iff`: the weak base change of a
  Hecke character.

## References

* J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Chapter 3.
-/

public section

open Filter IsDedekindDomain Matrix NumberField TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **The central character of a weak base change.** Let the scalar matrices act on `π` through the
Hecke character `ω` of `K` and on `π'` through the Hecke character `ω'` of `L`. If `π'` is a weak
base change of `π`, then `ω' = ω ∘ N_{L/K}`. -/
theorem Representation.IsWeakBaseChange.eq_baseChange_of_scalar {V V' : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {n : ℕ}
    {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 K) K)) V}
    {π' : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 L) L)) V'} (h : π.IsWeakBaseChange π')
    {ω : HeckeCharacter K} {ω' : HeckeCharacter L}
    (hω : ∀ z x, π (GeneralLinearGroup.scalar (Fin n) z) x = (ω.finitePart z : ℂ) • x)
    (hω' : ∀ z x, π' (GeneralLinearGroup.scalar (Fin n) z) x = (ω'.finitePart z : ℂ) • x) :
    ω' = ω.baseChange L := by
  refine HeckeCharacter.eq_of_eventually_apply_primeIdeleClass_eq ?_
  filter_upwards [isWeakBaseChange_iff.1 h] with w ⟨t, ht, ht'⟩
  obtain ⟨hv, hdet⟩ := ht.conductorExponent_eq_zero_and_det_eq hω
  rw [HeckeCharacter.baseChange_apply_primeIdeleClass hv w, ← hdet, ← map_pow,
    (ht'.conductorExponent_eq_zero_and_det_eq hω').2]

namespace TauCeti.Langlands

/-- **The weak base change of a Hecke character.** As representations of `GL₁`, a Hecke character
`μ` of `L` is a weak base change of a Hecke character `χ` of `K` exactly if `μ = χ ∘ N_{L/K}`. -/
@[simp]
theorem isWeakBaseChange_detRepresentation_fin_one_iff {χ : HeckeCharacter K}
    {μ : HeckeCharacter L} :
    (χ.detRepresentation (Fin 1)).IsWeakBaseChange (μ.detRepresentation (Fin 1)) ↔
      μ = χ.baseChange L := by
  refine ⟨fun h ↦ h.eq_baseChange_of_scalar (by simp) (by simp), ?_⟩
  rintro rfl
  rw [Representation.isWeakBaseChange_iff]
  filter_upwards [(χ.baseChange L).eventually_conductorExponent_eq_zero,
    (HeightOneSpectrum.tendsto_under_cofinite (𝓞 K) (𝓞 L)).eventually
      χ.eventually_conductorExponent_eq_zero] with w hw hv
  refine ⟨GeneralLinearGroup.scalar (Fin 1) (χ (primeIdeleClass K (w.under (𝓞 K)))), ?_, ?_⟩
  · simp [hasSatakeParameterAt_detRepresentation_fin_one_iff, hv]
  · rw [hasSatakeParameterAt_detRepresentation_fin_one_iff,
      HeckeCharacter.baseChange_apply_primeIdeleClass hv w]
    simp [hw]

end TauCeti.Langlands
