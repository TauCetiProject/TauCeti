/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Etale
public import TauCeti.RingTheory.WittVector.Ramified.StrictLift.Map

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Unramified.LocalRing
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.Regular.Basis
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.WittVector.Ramified.StrictLift.CoefficientExtension

/-!
# Strict lifts under finite extensions of coefficients that are generically formally étale

Let `O → O'` be a finite extension of local rings with maximal ideals `(π)` and `(π')`, where `O` is
complete with finite residue field and `π'` is a nonzerodivisor. Let `S` be a strict lift over
`O` of a perfect algebra `A`, and `S'` a strict lift over `O'` of an algebra `A'`. An isomorphism
`A ≃ A'` over `O` lifts to an `O`-algebra map `S → S'`. If `O'[1/π']` is formally étale over `O`,
then `S'[1/π']` is formally étale over `S` (`TauCeti.IsStrictLift.formallyEtale_map`).

For the ring of integers `O` of a local field and that of a finite extension, the hypothesis says
that the extension of fields is separable. It may be arbitrarily ramified, and no finiteness is
imposed on `A`.

For the proof, let `U` be the strict lift over `O` of the residue field `k'` of `O'`. It is finite
and formally unramified over `O` (`TauCeti.IsStrictLift.moduleFinite`,
`TauCeti.IsStrictLift.formallyUnramified`), so `O'[1/π']` is formally étale over `U` as well. As
`S'` is `O' ⊗[U] S` (`TauCeti.IsStrictLift.coefficientMapEquiv`), the map `S → S'[1/π']` is a base
change of `U → O'[1/π']`.

## Main results

* `TauCeti.IsStrictLift.moduleFinite`: a strict lift of a finite algebra is finite.
* `TauCeti.IsStrictLift.formallyUnramified`: a strict lift of a finite extension of the residue
  field is formally unramified.
* `TauCeti.IsStrictLift.formallyEtale_map`: the map of strict lifts over `O → O'` is formally étale
  after inverting `π'`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), §1.2.1.
-/

public section

open IsLocalRing TensorProduct

namespace TauCeti.IsStrictLift

section Finite

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} [IsAdicComplete (Ideal.span {π}) O]
  {S A : Type*} [CommRing S] [Algebra O S] [CommRing A] [Algebra O A] {ρ : S →ₐ[O] A}

/-- Over a complete `O`, a strict lift of a finite `O`-algebra is finite. -/
theorem moduleFinite [Module.Finite O A] (hρ : IsStrictLift π ρ) : Module.Finite O S := by
  have : IsHausdorff (Ideal.span {π}) S :=
    ((IsAdicComplete.span_algebraMap_iff π).1 hρ.isAdicComplete).toIsHausdorff
  have h : (Ideal.span {π} • ⊤ : Submodule O S) = LinearMap.ker (ρ : S →ₗ[O] A) := by
    ext s
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp [hρ.apply_eq_zero_iff, dvd_def, Algebra.smul_def, eq_comm]
  have : Module.Finite O (S ⧸ (Ideal.span {π} • ⊤ : Submodule O S)) :=
    .equiv ((Submodule.quotEquivOfEq _ _ h).trans
      ((ρ : S →ₗ[O] A).quotKerEquivOfSurjective hρ.surjective)).symm
  exact .of_finite_quotient_smul_top (Ideal.span {π}) S

/-- Over a complete `O` with finite residue field, a strict lift of a finite extension of the
residue field is formally unramified. -/
theorem formallyUnramified [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
    {K : Type*} [Field K] [Algebra O K] [Module.Finite O K] {ρ : S →ₐ[O] K}
    (hρ : IsStrictLift π ρ) : Algebra.FormallyUnramified O S := by
  have := hρ.moduleFinite
  have := hρ.isLocalRing
  have h : (maximalIdeal O).map (algebraMap O S) = maximalIdeal S := by
    rw [hρ.maximalIdeal_eq, (Fact.out : maximalIdeal O = Ideal.span {π}), Ideal.map_span,
      Set.image_singleton]
  have : IsLocalHom (algebraMap O S) := ((local_hom_tfae (algebraMap O S)).out 1 3).2 h.le
  exact .of_map_maximalIdeal h

end Finite

/-- A finite local extension of a complete local ring with maximal ideal `(π)` is complete for its
own uniformizer. -/
private theorem isAdicComplete_span_uniformizer {O O' : Type*} [CommRing O] [IsLocalRing O]
    [CommRing O'] [IsLocalRing O'] [Algebra O O'] [Module.Finite O O'] {π : O} {π' : O'}
    [IsAdicComplete (Ideal.span {π}) O] (hπ : maximalIdeal O = Ideal.span {π})
    (hπ' : maximalIdeal O' = Ideal.span {π'}) : IsAdicComplete (Ideal.span {π'}) O' := by
  have : IsAdicComplete (maximalIdeal O) O := hπ ▸ inferInstance
  have : IsNoetherianRing (O ⧸ maximalIdeal O) :=
    inferInstanceAs (IsNoetherianRing (ResidueField O))
  have : IsNoetherianRing O := Ideal.isNoetherianRing_of_isAdicComplete (maximalIdeal O)
    (hπ ▸ Submodule.fg_span_singleton π)
  exact hπ' ▸ IsAdicComplete.of_finite_of_isLocalRing O O'

/-- The ramified Witt vectors `W_π(k')` are a strict lift over `O` of the residue field `k'` of a
finite extension `O'`. -/
private theorem isStrictLift_ghostComponent_zero_residueField {O O' : Type*} [CommRing O]
    [IsLocalRing O] [CommRing O'] [IsLocalRing O'] [Algebra O O'] [IsLocalHom (algebraMap O O')]
    [Finite (ResidueField O)] [Finite (ResidueField O')] {π : O}
    [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)] :
    IsStrictLift π (RamifiedWittVector.ghostComponent 0 :
      RamifiedWittVector π (ResidueField O') →ₐ[O] ResidueField O') := by
  have : PerfectRing (ResidueField O') (Nat.card (ResidueField O)) := by
    have := Fintype.ofFinite (ResidueField O)
    rw [Nat.card_eq_fintype_card]
    exact ⟨Finite.injective_iff_bijective.1
      (FiniteField.frobeniusAlgHom (ResidueField O) (ResidueField O')).injective⟩
  refine RamifiedWittVector.isStrictLift_ghostComponent_zero ?_
  rw [IsScalarTower.algebraMap_apply O (ResidueField O), ResidueField.algebraMap_eq,
    (residue_eq_zero_iff π).2 ((Fact.out : maximalIdeal O = Ideal.span {π}) ▸
      Ideal.mem_span_singleton_self π), map_zero]

/-- Let `S'` be the pushout `O' ⊗[U] S`, where `U` is formally unramified over `O`. If a
localization `E'` of `O'` is formally étale over `O`, then the corresponding localization `L'` of
`S'` is formally étale over `S`, being the base change of `U → E'`. -/
private theorem formallyEtale_of_isPushout {O U O' S S' : Type*} [CommRing O] [CommRing U]
    [CommRing O'] [CommRing S] [CommRing S'] [Algebra O U] [Algebra U O'] [Algebra O O']
    [IsScalarTower O U O'] [Algebra U S] [Algebra S S'] [Algebra U S'] [Algebra O' S']
    [IsScalarTower U S S'] [IsScalarTower U O' S'] [Algebra.FormallyUnramified O U]
    [Algebra.IsPushout U O' S S'] (ϖ : O') (E' : Type*) [CommRing E'] [Algebra O' E'] [Algebra O E']
    [IsScalarTower O O' E'] [IsLocalization.Away ϖ E'] [Algebra.FormallyEtale O E']
    (L' : Type*) [CommRing L'] [Algebra S' L'] [IsLocalization.Away (algebraMap O' S' ϖ) L'] :
    ((algebraMap S' L').comp (algebraMap S S')).FormallyEtale := by
  let : Algebra O' L' := ((algebraMap S' L').comp (algebraMap O' S')).toAlgebra
  have : IsScalarTower O' S' L' := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra E' L' := (IsLocalization.Away.lift ϖ (g := algebraMap O' L')
    (IsLocalization.Away.algebraMap_isUnit (algebraMap O' S' ϖ))).toAlgebra
  have : IsScalarTower O' E' L' := .of_algebraMap_eq fun x ↦
    (IsLocalization.Away.lift_eq ϖ _ x).symm
  have h : Algebra.IsPushout O' E' S' L' := by
    have : IsLocalization (Algebra.algebraMapSubmonoid S' (.powers ϖ)) L' := by
      rwa [Algebra.algebraMapSubmonoid_powers]
    exact (Algebra.isPushout_of_isLocalization (.powers ϖ) E' S' L').symm
  let : Algebra U E' := ((algebraMap O' E').comp (algebraMap U O')).toAlgebra
  have : IsScalarTower U O' E' := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra S L' := ((algebraMap S' L').comp (algebraMap S S')).toAlgebra
  have : IsScalarTower S S' L' := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra U L' := ((algebraMap S' L').comp (algebraMap U S')).toAlgebra
  have : IsScalarTower U S' L' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower U S L' := .to₁₂₄ U S S' L'
  have : IsScalarTower U O' L' := .to₁₂₄ U O' S' L'
  have : IsScalarTower U E' L' := .to₁₃₄ U O' E' L'
  have : IsScalarTower O U E' := .to₁₂₄ O U O' E'
  have : Algebra.IsPushout U S E' L' := ((Algebra.IsPushout.comp_iff U O' S S').2 h).symm
  have : Algebra.FormallyEtale U E' := .of_restrictScalars (R := O)
  exact (RingHom.formallyEtale_algebraMap (R := S) (S := L')).2
    (.of_equiv (Algebra.IsPushout.equiv U S E' L'))

variable {O O' : Type*} [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O'] [Algebra O O']
  [Module.Finite O O'] {π : O} {π' : O'}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  [IsAdicComplete (Ideal.span {π}) O]
  [Fact (maximalIdeal O' = Ideal.span {π'})] [Fact (π' ∈ nonZeroDivisors O')]
  {S S' A : Type*} [CommRing S] [Algebra O S] [CommRing S'] [Algebra O' S'] [Algebra O S']
  [IsScalarTower O O' S'] [CommRing A] [Algebra O A] {ρ : S →ₐ[O] A}

/-- The case of `TauCeti.IsStrictLift.formallyEtale_map` in which `S` and `S'` are strict lifts of
the same algebra. -/
private theorem formallyEtale_map_id [Algebra O' A] [IsScalarTower O O' A]
    {ρ' : S' →ₐ[O'] A} (hρ : IsStrictLift π ρ) (hρ' : IsStrictLift π' ρ')
    (E' : Type*) [CommRing E'] [Algebra O' E'] [Algebra O E'] [IsScalarTower O O' E']
    [IsLocalization.Away π' E'] [Algebra.FormallyEtale O E']
    (L' : Type*) [CommRing L'] [Algebra S' L'] [IsLocalization.Away (algebraMap O' S' π') L'] :
    ((algebraMap S' L').comp (hρ.map hρ' (AlgHom.id O A) : S →+* S')).FormallyEtale := by
  -- The residue field `k'` of `O'` acts on `A`, and `U = W_π(k')` is a strict lift of it over `O`.
  have hker : maximalIdeal O' ≤ RingHom.ker (algebraMap O' A) := by
    rw [(Fact.out : maximalIdeal O' = Ideal.span {π'}), Ideal.span_singleton_le_iff_mem]
    exact hρ'.algebraMap_eq_zero
  let : Algebra (ResidueField O') A := (residueFieldLift (algebraMap O' A) hker).toAlgebra
  have : IsScalarTower O' (ResidueField O') A :=
    .of_algebraMap_eq fun x ↦ (residueFieldLift_residue _ hker x).symm
  -- The extension `O → O'` is local, `O'` is free over `O`, and so it is complete.
  have := IsLocalRing.isLocalHom_algebraMap_of_isIntegral O O'
  have : Finite (ResidueField O') := Module.finite_of_finite (ResidueField O)
  have : Module.Free O O' := Module.free_of_maximalIdeal_eq_span_singleton (r := π) (s := π')
    Fact.out Fact.out Fact.out
  have : IsAdicComplete (Ideal.span {π'}) O' :=
    isAdicComplete_span_uniformizer (π := π) Fact.out Fact.out
  let U := RamifiedWittVector π (ResidueField O')
  have hU : IsStrictLift π (RamifiedWittVector.ghostComponent 0 : U →ₐ[O] ResidueField O') :=
    isStrictLift_ghostComponent_zero_residueField
  have : Module.Finite O (ResidueField O') := .trans O' _
  have := hU.formallyUnramified
  let := hU.coefficientAlgebra π'
  have := hU.isScalarTower_coefficientAlgebra π'
  let := hU.liftAlgebra hρ
  have := hU.isScalarTower_liftAlgebra hρ
  let c := hρ.map hρ' (AlgHom.id O A)
  let : Algebra S S' := (c : S →+* S').toAlgebra
  let : Algebra U S' := ((c : S →+* S').comp (algebraMap U S)).toAlgebra
  have : IsScalarTower U S S' := .of_algebraMap_eq fun _ ↦ rfl
  have hUS (u : U) : c (algebraMap U S u) = algebraMap O' S' (algebraMap U O' u) := by
    have h₁ := hU.coefficientMapEquiv_tmul hρ hρ' 1 (algebraMap U S u)
    have h₂ := hU.coefficientMapEquiv_tmul hρ hρ' (algebraMap U O' u) 1
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, h₂] at h₁
    simpa [c, Algebra.algebraMap_eq_smul_one u] using h₁.symm
  have : IsScalarTower U O' S' := .of_algebraMap_eq fun u ↦ hUS u
  -- The square `U → O' → S'`, `U → S → S'` is a pushout.
  have : Algebra.IsPushout U O' S S' := by
    refine ⟨.of_equiv (hU.coefficientMapEquiv hρ hρ').toLinearEquiv fun s ↦ ?_⟩
    exact (hU.coefficientMapEquiv_tmul hρ hρ' 1 s).trans (by
      rw [map_one, one_mul, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
        RingHom.algebraMap_toAlgebra, RingHom.coe_coe])
  exact formallyEtale_of_isPushout (O := O) (U := U) π' E' L'

/-- **The map of strict lifts is formally étale after inverting `π'` if the extension of
coefficients is.** Let `O` be complete and `O → O'` a finite extension with `E' = O'[1/π']` formally
étale over `O`. Let `S` and `S'` be strict lifts of `A` over `O` and of `A'` over `O'`, and let
`ψ : A → A'` be an isomorphism over `O`. Then `L' = S'[1/π']` is formally étale over `S`, along the
map `S → S'` that lifts `ψ`. -/
theorem formallyEtale_map {A' : Type*} [CommRing A'] [Algebra O A'] [Algebra O' A']
    [IsScalarTower O O' A'] {ρ' : S' →ₐ[O'] A'} (hρ : IsStrictLift π ρ) (hρ' : IsStrictLift π' ρ')
    {ψ : A →ₐ[O] A'} (hψ : Function.Bijective ψ)
    (E' : Type*) [CommRing E'] [Algebra O' E'] [Algebra O E'] [IsScalarTower O O' E']
    [IsLocalization.Away π' E'] [Algebra.FormallyEtale O E']
    (L' : Type*) [CommRing L'] [Algebra S' L'] [IsLocalization.Away (algebraMap O' S' π') L'] :
    ((algebraMap S' L').comp (hρ.map hρ' ψ : S →+* S')).FormallyEtale := by
  have hψρ := hρ.algEquiv_comp (.ofBijective ψ hψ)
  rw [← hρ.eq_map hρ' (g := hψρ.map hρ' (AlgHom.id O A')) fun s ↦ by simp]
  exact hψρ.formallyEtale_map_id hρ' E' L'

end TauCeti.IsStrictLift
