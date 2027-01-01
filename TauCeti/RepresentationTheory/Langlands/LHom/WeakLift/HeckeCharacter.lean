/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Character.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Quasicharacter
public import TauCeti.RepresentationTheory.Langlands.DeterminantSatake
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Basic

import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.PrimeDensity
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Weak lifts to `GL₁` and Hecke characters

Let `K` be a number field, `μ` a Hecke character of `K` and `π` a representation of `GL_n(𝔸ᶠ)` that
has Satake parameters at almost all places, for example a nonzero representation of the trivial
group `GL₀(𝔸ᶠ)`. We determine when `μ`, as a representation of `GL₁(𝔸ᶠ)`, is a weak lift of `π`
along the L-homomorphism of a continuous homomorphism `r : W → GL₁(ℂ)`: at almost all places `v`,
the value of `r` at the Frobenius elements at `v` must be the value of `μ` at a uniformizer. If
there are Frobenius elements at almost all places, then there is at most one such `μ`, by strong
multiplicity one for Hecke characters. We find it in two cases.

* `W` is the relative Weil group `W_{L/K}` of a finite Galois extension `L/K` and `r` is given by a
  quasicharacter `ψ`. Then `μ` is the Hecke character that corresponds to `ψ` under the reciprocity
  map `W_{L/K} → C_K`. For the norm `ψ = ‖·‖ ^ s` this is `|·| ^ (-s)`: the exponent changes its
  sign, because `‖·‖` is `N(v)` at a Frobenius element at `v`, while `|·|` is `N(v)⁻¹` at a
  uniformizer.
* `W` is the absolute Galois group of `K` and `r` is given by a character `χ`. Then `μ` is the Hecke
  character of finite order that corresponds to `χ` under the Artin map.

In both cases uniformizers correspond to arithmetic Frobenius elements. For `W_{L/K}` the sets `Φ v`
of Frobenius elements are arbitrary sets of elements whose image in the idele class group `C_K` is
the class of a uniformizer at `v`.

If moreover the scalar matrices act on `π` through the finite part of a Hecke character `ω`, we also
find the weak lift along every L-homomorphism from `GL_n` to `GL₁` over the absolute Galois group.
Such a homomorphism is `(t, σ) ↦ (det(t) ^ k χ(σ), σ)`, and the weak lift is the product of `ω ^ k`
and the weak lift along `χ`.

## Main results

* `TauCeti.Langlands.LHom.isWeakLift_ofContinuousMonoidHom_detRepresentation_iff`: when a Hecke
  character is a weak lift along `r`.
* `TauCeti.Langlands.LHom.IsWeakLift.heckeCharacter_eq`: a Hecke character that is a weak lift of
  `π` along a given L-homomorphism is unique. So one of them determines all
  (`TauCeti.Langlands.LHom.IsWeakLift.detRepresentation_iff_eq`).
* `TauCeti.Langlands.LHom.isWeakLift_detRepresentation_zpow_mul`: if the scalar matrices
  act on `π` through the finite part of `ω` and `χ` is given by `ν` at the Frobenius elements, then
  `ω ^ k ν` is a weak lift of `π` along the L-homomorphism `(t, w) ↦ (det(t) ^ k χ(w), w)`.
* `TauCeti.Langlands.LHom.isWeakLift_detRepresentation_relativeGlobalWeilHomEquiv_symm`,
  `TauCeti.Langlands.LHom.isWeakLift_detRepresentation_iff_eq_relativeGlobalWeilHomEquiv_symm`:
  the weak lift along a quasicharacter of `W_{L/K}`.
* `TauCeti.Langlands.LHom.isWeakLift_detRepresentation_iff_eq_normPow`: the weak lift along a power
  of the norm.
* `TauCeti.Langlands.LHom.isWeakLift_detRepresentation_iff_eq_ideleClassCharacter`: the weak lift
  along a character of the absolute Galois group.
* `TauCeti.Langlands.LHom.isWeakLift_detRepresentation_iff_eq_zpow_mul_ideleClassCharacter`,
  `TauCeti.Langlands.LHom.existsUnique_isWeakLift_frobeniusSet_detRepresentation`: **functoriality
  from `GL_n` to `GL₁`** for the Galois form of the L-group, along every L-homomorphism.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
* J. Tate, *Number theoretic background*, §§1 and 2.
-/

public section

open CategoryTheory Filter IsDedekindDomain Matrix NumberField TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace TauCeti.Langlands.LHom

variable {K : Type} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 K) K)) V} {μ μ' : HeckeCharacter K}

section General

variable {W : Type*} [Group W] [TopologicalSpace W] {Φ : HeightOneSpectrum (𝓞 K) → Set W}

/-- **Hecke characters as weak lifts**: the Hecke character `μ` is a weak lift of `π` along a
continuous homomorphism `r : W → GL₁(ℂ)` exactly if `π` has Satake parameters at almost all places
and, at almost all places `v`, the value of `r` at the Frobenius elements at `v` is the value of `μ`
at the prime idele class at `v`. -/
theorem isWeakLift_ofContinuousMonoidHom_detRepresentation_iff {r : W →ₜ* GL (Fin 1) ℂ} :
    (ofContinuousMonoidHom n r).IsWeakLift Φ π (μ.detRepresentation (Fin 1)) ↔
      (∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t) ∧
        ∀ᶠ v in cofinite, ∀ w ∈ Φ v, GeneralLinearGroup.det (r w) = μ (primeIdeleClass K v) := by
  rw [isWeakLift_ofContinuousMonoidHom_iff]
  refine and_congr_right fun _ ↦ eventually_congr ?_
  filter_upwards [μ.eventually_conductorExponent_eq_zero] with v hv
  simp [hasSatakeParameterAt_detRepresentation_fin_one_iff, hv]

/-- **A Hecke character is determined by being a weak lift**: if there are Frobenius elements at
almost all places, then `π` has at most one weak lift along `φ` to a Hecke character. -/
theorem IsWeakLift.heckeCharacter_eq
    {φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (1 : W →* Aut (coordinateHopfAlgebra ℂ 1))}
    (h : φ.IsWeakLift Φ π (μ.detRepresentation (Fin 1)))
    (h' : φ.IsWeakLift Φ π (μ'.detRepresentation (Fin 1)))
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) : μ = μ' := by
  refine HeckeCharacter.eq_of_eventually_apply_primeIdeleClass_eq ?_
  filter_upwards [(isWeakLift_iff_forall.1 h).2, isWeakLift_iff.1 h', hΦ]
    with v h ⟨t, ht, h'⟩ ⟨w, hw⟩
  rw [← (hasSatakeParameterAt_detRepresentation_fin_one_iff.1 (h t ht w hw)).2,
    (hasSatakeParameterAt_detRepresentation_fin_one_iff.1 (h' w hw)).2]

/-- **The Hecke characters that are weak lifts, from one of them**: if the Hecke character `ν` is a
weak lift of `π` along `φ` and there are Frobenius elements at almost all places, then a Hecke
character is a weak lift of `π` along `φ` exactly if it is `ν`. -/
theorem IsWeakLift.detRepresentation_iff_eq
    {φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (1 : W →* Aut (coordinateHopfAlgebra ℂ 1))}
    {ν : HeckeCharacter K} (h : φ.IsWeakLift Φ π (ν.detRepresentation (Fin 1)))
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) :
    φ.IsWeakLift Φ π (μ.detRepresentation (Fin 1)) ↔ μ = ν :=
  ⟨fun hμ ↦ hμ.heckeCharacter_eq h hΦ, fun hμ ↦ hμ ▸ h⟩

/-- If at almost all places `v` the determinant of `r` at the Frobenius elements is the value of `μ`
at the class of a uniformizer, then `μ` is a weak lift along `r` of every `π` with Satake parameters
at almost all places. -/
theorem isWeakLift_detRepresentation_of_exists_ofAdicCompletion {r : W →ₜ* GL (Fin 1) ℂ}
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t)
    (hr : ∀ᶠ v in cofinite, ∀ w ∈ Φ v, ∃ ϖ : (v.adicCompletion K)ˣ,
      Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1) ∧
        GeneralLinearGroup.det (r w) = μ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ)) :
    (ofContinuousMonoidHom n r).IsWeakLift Φ π (μ.detRepresentation (Fin 1)) := by
  refine isWeakLift_ofContinuousMonoidHom_detRepresentation_iff.2 ⟨hπ, ?_⟩
  filter_upwards [μ.eventually_conductorExponent_eq_zero, hr] with v hv hr w hw
  obtain ⟨ϖ, hϖ, h⟩ := hr w hw
  rw [h, ← HeckeCharacter.finiteComponent_apply,
    HeckeCharacter.finiteComponent_eq_apply_primeIdeleClass hv hϖ]

/-- **Weak lifts to `GL₁` along `det ^ k · χ`.** Let `φ` be an L-homomorphism from `GL_n` to `GL₁`
with matrix part `(t, w) ↦ det(t) ^ k χ(w)`. By `exists_det_generalLinearHom_eq` every one is of
this form. Suppose that `π` has Satake parameters at almost all places and that the scalar matrices
act on it through the finite part of a Hecke character `ω`. If at almost all places `v` the value of
`χ` at the Frobenius elements is the value of the Hecke character `ν` at the class of a uniformizer,
then `ω ^ k * ν` is a weak lift of `π` along `φ`. -/
theorem isWeakLift_detRepresentation_zpow_mul
    {φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (1 : W →* Aut (coordinateHopfAlgebra ℂ 1))}
    {k : ℤ} {χ : W → ℂˣ} {ω ν : HeckeCharacter K}
    (hφ : ∀ t w, GeneralLinearGroup.det (φ.generalLinearHom (t, w)) =
      GeneralLinearGroup.det t ^ k * χ w)
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t)
    (hω : ∀ z x, π (GeneralLinearGroup.scalar (Fin n) z) x = (ω.finitePart z : ℂ) • x)
    (hν : ∀ᶠ v in cofinite, ∀ w ∈ Φ v, ∃ ϖ : (v.adicCompletion K)ˣ,
      Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1) ∧
        χ w = ν (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ)) :
    φ.IsWeakLift Φ π ((ω ^ k * ν).detRepresentation (Fin 1)) := by
  rw [isWeakLift_iff]
  filter_upwards [hπ, hν, ω.eventually_conductorExponent_eq_zero,
    ν.eventually_conductorExponent_eq_zero, (ω ^ k * ν).eventually_conductorExponent_eq_zero]
    with v ⟨t, ht⟩ hν hωv hνv hv
  refine ⟨t, ht, fun w hw ↦ hasSatakeParameterAt_detRepresentation_fin_one_iff.2 ⟨hv, ?_⟩⟩
  obtain ⟨ϖ, hϖ, h⟩ := hν w hw
  obtain ⟨ϖ', π', hϖ', hπ'⟩ :=
    IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit (v.adicCompletionIntegers K)
      (v.adicCompletion K)
  have hdet := (ht.apply_unitsMap_eq_one_and_det_eq (ω := (ω.finitePart : _ →* ℂˣ)) hω hϖ' hπ').2
  rw [MonoidHom.coe_ofClass, HeckeCharacter.finitePart_unitsOfAdicCompletion,
    HeckeCharacter.finiteComponent_eq_apply_primeIdeleClass hωv
      (hπ' ▸ v.valued_algebraMap_eq_exp_neg_one_of_irreducible hϖ')] at hdet
  rw [hφ, hdet, h, ← HeckeCharacter.finiteComponent_apply,
    HeckeCharacter.finiteComponent_eq_apply_primeIdeleClass hνv hϖ]
  simp

end General

/-! ### The relative Weil group -/

section Weil

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  {Φ : HeightOneSpectrum (𝓞 K) → Set (RelativeGlobalWeilGroup K L)}
  {r : RelativeGlobalWeilGroup K L →ₜ* GL (Fin 1) ℂ} {ψ : RelativeGlobalWeilGroup K L →ₜ* ℂˣ}

/-- **The weak lift along a character of the Weil group.** Let `r : W_{L/K} → GL₁(ℂ)` be the
homomorphism of a character `ψ`, and suppose that the image in `C_K` of every element of `Φ v` is
the class of a uniformizer at `v`, for almost all `v`. Then the Hecke character of `K` that
corresponds to `ψ` is a weak lift along `r` of every `π` with Satake parameters at almost all
places. -/
theorem isWeakLift_detRepresentation_relativeGlobalWeilHomEquiv_symm
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t)
    (hΦ : ∀ᶠ v in cofinite, ∀ w ∈ Φ v, ∃ ϖ : (v.adicCompletion K)ˣ,
      Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1) ∧
        relativeGlobalWeilToIdeleClass K L w = IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ)
    (hψ : ∀ w, GeneralLinearGroup.det (r w) = ψ w) :
    (ofContinuousMonoidHom n r).IsWeakLift Φ π
      (HeckeCharacter.detRepresentation ((relativeGlobalWeilHomEquiv K L ℂˣ).symm ψ) (Fin 1)) :=
  isWeakLift_detRepresentation_of_exists_ofAdicCompletion hπ <| hΦ.mono fun _ hv w hw ↦
    let ⟨ϖ, hϖ, h⟩ := hv w hw
    ⟨ϖ, hϖ, by rw [← h, relativeGlobalWeilHomEquiv_symm_apply, hψ]⟩

/-- **The weak lift along a character of the Weil group is unique**: under the assumptions of
`isWeakLift_detRepresentation_relativeGlobalWeilHomEquiv_symm`, if `Φ v` is nonempty for
almost all `v`, then the Hecke character that corresponds to `ψ` is the only Hecke character that is
a weak lift of `π` along `r`. -/
theorem isWeakLift_detRepresentation_iff_eq_relativeGlobalWeilHomEquiv_symm
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t)
    (hΦ : ∀ᶠ v in cofinite, ∀ w ∈ Φ v, ∃ ϖ : (v.adicCompletion K)ˣ,
      Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1) ∧
        relativeGlobalWeilToIdeleClass K L w = IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ)
    (hne : ∀ᶠ v in cofinite, (Φ v).Nonempty)
    (hψ : ∀ w, GeneralLinearGroup.det (r w) = ψ w) :
    (ofContinuousMonoidHom n r).IsWeakLift Φ π (μ.detRepresentation (Fin 1)) ↔
      μ = (relativeGlobalWeilHomEquiv K L ℂˣ).symm ψ :=
  (isWeakLift_detRepresentation_relativeGlobalWeilHomEquiv_symm hπ hΦ hψ).detRepresentation_iff_eq
    hne

/-- **The weak lift along a power of the norm**: along the quasicharacter `‖·‖ ^ s` of `W_{L/K}`,
the only Hecke character that is a weak lift of `π` is `|·| ^ (-s)`. In particular the norm, which
is `N(v)` at the Frobenius elements at `v`, lifts to the inverse of the idele class norm. -/
theorem isWeakLift_detRepresentation_iff_eq_normPow {s : ℂ}
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t)
    (hΦ : ∀ᶠ v in cofinite, ∀ w ∈ Φ v, ∃ ϖ : (v.adicCompletion K)ˣ,
      Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1) ∧
        relativeGlobalWeilToIdeleClass K L w = IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ)
    (hne : ∀ᶠ v in cofinite, (Φ v).Nonempty)
    (hr : ∀ w, GeneralLinearGroup.det (r w) = relativeGlobalWeilNormPow K L s w) :
    (ofContinuousMonoidHom n r).IsWeakLift Φ π (μ.detRepresentation (Fin 1)) ↔
      μ = HeckeCharacter.normPow K (-s) := by
  rw [isWeakLift_detRepresentation_iff_eq_relativeGlobalWeilHomEquiv_symm hπ hΦ hne hr,
    relativeGlobalWeilHomEquiv_symm_relativeGlobalWeilNormPow]

end Weil

/-! ### The absolute Galois group -/

section Galois

variable {r : Field.absoluteGaloisGroup K →ₜ* GL (Fin 1) ℂ}
  {χ : Field.absoluteGaloisGroup K →ₜ* ℂˣ}

/-- **The weak lift along a character of the Galois group.** Let `r : G_K → GL₁(ℂ)` be the
homomorphism of a character `χ`. If `π` has Satake parameters at almost all places, then the only
Hecke character that is a weak lift of `π` along `r` is the Hecke character of `χ`, which has finite
order. -/
theorem isWeakLift_detRepresentation_iff_eq_ideleClassCharacter
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t)
    (hχ : ∀ σ, GeneralLinearGroup.det (r σ) = χ σ) :
    (ofContinuousMonoidHom n r).IsWeakLift (fun v ↦ GaloisRep.frobeniusSet {v}) π
        (μ.detRepresentation (Fin 1)) ↔ μ = χ.ideleClassCharacter := by
  refine IsWeakLift.detRepresentation_iff_eq
    (isWeakLift_detRepresentation_of_exists_ofAdicCompletion hπ <| .of_forall fun v σ hσ ↦ ?_)
    (.of_forall fun v ↦ GaloisRep.exists_mem_frobeniusSet_singleton v)
  obtain ⟨ϖ, hϖ, h⟩ := χ.exists_ideleClassCharacter_ofAdicCompletion_eq_of_mem_frobeniusSet hσ
  exact ⟨ϖ, hϖ, by rw [h, hχ]⟩

/-- **The weak lift to `GL₁` over the Galois group.** Let `φ` be the L-homomorphism
`(t, σ) ↦ (det(t) ^ k χ(σ), σ)` from `GL_n` to `GL₁`. If `π` has Satake parameters at almost all
places and the scalar matrices act on `π` through the finite part of `ω`, then the only Hecke
character that is a weak lift of `π` along `φ` is the product of `ω ^ k` and the Hecke character of
`χ`. -/
theorem isWeakLift_detRepresentation_iff_eq_zpow_mul_ideleClassCharacter
    {φ : LHom (1 : Field.absoluteGaloisGroup K →* Aut (coordinateHopfAlgebra ℂ n))
      (1 : Field.absoluteGaloisGroup K →* Aut (coordinateHopfAlgebra ℂ 1))}
    {k : ℤ} {ω : HeckeCharacter K}
    (hφ : ∀ t σ, GeneralLinearGroup.det (φ.generalLinearHom (t, σ)) =
      GeneralLinearGroup.det t ^ k * χ σ)
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t)
    (hω : ∀ z x, π (GeneralLinearGroup.scalar (Fin n) z) x = (ω.finitePart z : ℂ) • x) :
    φ.IsWeakLift (fun v ↦ GaloisRep.frobeniusSet {v}) π (μ.detRepresentation (Fin 1)) ↔
      μ = ω ^ k * χ.ideleClassCharacter :=
  IsWeakLift.detRepresentation_iff_eq
    (isWeakLift_detRepresentation_zpow_mul hφ hπ hω <| .of_forall fun _ _ hσ ↦
      (χ.exists_ideleClassCharacter_ofAdicCompletion_eq_of_mem_frobeniusSet hσ).imp
        fun _ h ↦ ⟨h.1, h.2.symm⟩)
    (.of_forall fun v ↦ GaloisRep.exists_mem_frobeniusSet_singleton v)

/-- **Functoriality from `GL_n` to `GL₁` for the Galois form of the L-group.** Let `φ` be any
L-homomorphism over the absolute Galois group from the L-group of `GL_n` to that of `GL₁`. If `π`
has Satake parameters at almost all places and the scalar matrices act on `π` through the finite
part of a Hecke character, then exactly one Hecke character is a weak lift of `π` along `φ`. -/
theorem existsUnique_isWeakLift_frobeniusSet_detRepresentation
    (φ : LHom (1 : Field.absoluteGaloisGroup K →* Aut (coordinateHopfAlgebra ℂ n))
      (1 : Field.absoluteGaloisGroup K →* Aut (coordinateHopfAlgebra ℂ 1))) {ω : HeckeCharacter K}
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t)
    (hω : ∀ z x, π (GeneralLinearGroup.scalar (Fin n) z) x = (ω.finitePart z : ℂ) • x) :
    ∃! μ : HeckeCharacter K,
      φ.IsWeakLift (fun v ↦ GaloisRep.frobeniusSet {v}) π (μ.detRepresentation (Fin 1)) :=
  let ⟨_, hk⟩ := φ.exists_det_generalLinearHom_eq
  ⟨_, (isWeakLift_detRepresentation_iff_eq_zpow_mul_ideleClassCharacter hk hπ hω).2 rfl,
    fun _ ↦ (isWeakLift_detRepresentation_iff_eq_zpow_mul_ideleClassCharacter hk hπ hω).1⟩

end Galois

end TauCeti.Langlands.LHom
