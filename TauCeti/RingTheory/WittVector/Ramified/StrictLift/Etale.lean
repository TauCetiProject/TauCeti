/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Etale
public import TauCeti.RingTheory.WittVector.Ramified.StrictLift.Map

import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Multiplicity
import TauCeti.RingTheory.AdicCompletion.Regular.Basis
import TauCeti.RingTheory.Etale.BaseChange
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.WittVector.Ramified.StrictLift.CoefficientExtension
import TauCeti.RingTheory.WittVector.Ramified.StrictLift.Unramified

/-!
# Strict lifts under finite extensions of coefficients that are generically formally étale

Let `O → O'` be a finite extension of local rings with maximal ideals `(π)` and `(π')`, where `O` is
complete with finite residue field and `π` is a nonzerodivisor. Let `S` be a strict lift over
`O` of a perfect algebra `A`, and `S'` a strict lift over `O'` of an algebra `A'`. An isomorphism
`A ≃ A'` over `O` lifts to an `O`-algebra map `S → S'`. If `O'[1/π']` is formally étale over `O`,
then `S'[1/π']` is formally étale over `S`
(`TauCeti.IsStrictLift.formallyEtale_algebraMap_comp_map`).

For the ring of integers `O` of a local field and that of a finite extension, the hypothesis says
that the extension of fields is separable. It may be arbitrarily ramified, and no finiteness is
imposed on `A`.

For the proof, let `U` be the strict lift over `O` of the residue field `k'` of `O'`. It is finite
and formally unramified over `O` (`TauCeti.IsStrictLift.moduleFinite`,
`TauCeti.IsStrictLift.formallyUnramified`), so `O'[1/π']` is formally étale over `U` as well. As
`S'` is `O' ⊗[U] S` (`TauCeti.IsStrictLift.coefficientMapEquiv`), the map `S → S'[1/π']` is a base
change of `U → O'[1/π']` (`TauCeti.Algebra.FormallyEtale.of_isPushout_of_isLocalization`). This
uses that `O'` is free over `O`, which holds if `π'` is a nonzerodivisor. Otherwise `π'` is
nilpotent, and `S'[1/π']` is zero.

## Main results

* `TauCeti.IsStrictLift.formallyEtale_algebraMap_comp_map`: the map of strict lifts over `O → O'` is
  formally étale after inverting `π'`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), §1.2.1.
-/

public section

open IsLocalRing TensorProduct

namespace TauCeti.IsStrictLift

variable {O O' : Type*} [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O'] [Algebra O O']
  [Module.Finite O O'] {π : O} {π' : O'}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  [IsAdicComplete (Ideal.span {π}) O] [Fact (maximalIdeal O' = Ideal.span {π'})]
  {S S' A : Type*} [CommRing S] [Algebra O S] [CommRing S'] [Algebra O' S'] [Algebra O S']
  [IsScalarTower O O' S'] [CommRing A] [Algebra O A] {ρ : S →ₐ[O] A}

/-- The case of `TauCeti.IsStrictLift.formallyEtale_algebraMap_comp_map` in which `S` and `S'` are
strict lifts of the same algebra and `π'` is a nonzerodivisor. -/
private theorem formallyEtale_algebraMap_comp_map_id (hπ' : π' ∈ nonZeroDivisors O')
    [IsAdicComplete (Ideal.span {π'}) O'] [Algebra O' A] [IsScalarTower O O' A]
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
  -- The extension `O → O'` is local, and `O'` is free over `O`.
  have := IsLocalRing.isLocalHom_algebraMap_of_isIntegral O O'
  have : Finite (ResidueField O') := Module.finite_of_finite (ResidueField O)
  have : Fact (π' ∈ nonZeroDivisors O') := ⟨hπ'⟩
  have : Module.Free O O' := Module.free_of_maximalIdeal_eq_span_singleton (r := π) (s := π')
    Fact.out (IsLocalRing.mem_maximalIdeal_of_eq_span Fact.out) hπ'
  let U := RamifiedWittVector π (ResidueField O')
  have hU : IsStrictLift π (RamifiedWittVector.ghostComponent 0 : U →ₐ[O] ResidueField O') :=
    RamifiedWittVector.isStrictLift_ghostComponent_zero_of_finite _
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
  have : IsLocalization (Algebra.algebraMapSubmonoid S' (.powers π')) L' := by
    rwa [Algebra.algebraMapSubmonoid_powers]
  algebraize [(algebraMap S' L').comp (algebraMap S S')]
  exact RingHom.formallyEtale_algebraMap.2 <|
    Algebra.FormallyEtale.of_isPushout_of_isLocalization O U (S' := S') (.powers π') E' L'

/-- **The map of strict lifts is formally étale after inverting `π'` if the extension of
coefficients is.** Let `O` be complete and `O → O'` a finite extension with `E' = O'[1/π']` formally
étale over `O`. Let `S` and `S'` be strict lifts of `A` over `O` and of `A'` over `O'`, and let
`ψ : A → A'` be an isomorphism over `O`. Then `L' = S'[1/π']` is formally étale over `S`, along the
map `S → S'` that lifts `ψ`. -/
theorem formallyEtale_algebraMap_comp_map {A' : Type*} [CommRing A'] [Algebra O A']
    [Algebra O' A'] [IsScalarTower O O' A'] {ρ' : S' →ₐ[O'] A'} (hρ : IsStrictLift π ρ)
    (hρ' : IsStrictLift π' ρ') {ψ : A →ₐ[O] A'} (hψ : Function.Bijective ψ)
    (E' : Type*) [CommRing E'] [Algebra O' E'] [Algebra O E'] [IsScalarTower O O' E']
    [IsLocalization.Away π' E'] [Algebra.FormallyEtale O E']
    (L' : Type*) [CommRing L'] [Algebra S' L'] [IsLocalization.Away (algebraMap O' S' π') L'] :
    ((algebraMap S' L').comp (hρ.map hρ' ψ : S →+* S')).FormallyEtale := by
  have hψρ := hρ.algEquiv_comp (.ofBijective ψ hψ)
  rw [← hρ.eq_map hρ' (g := hψρ.map hρ' (AlgHom.id O A')) fun s ↦ by simp]
  have hO : maximalIdeal O = Ideal.span {π} := Fact.out
  have hO' : maximalIdeal O' = Ideal.span {π'} := Fact.out
  have : IsAdicComplete (maximalIdeal O) O := hO ▸ inferInstance
  have : IsAdicComplete (Ideal.span {π'}) O' := hO' ▸
    IsAdicComplete.of_finite_of_isLocalRing_of_fg O O' (hO ▸ Submodule.fg_span_singleton π)
  by_cases hπ' : π' ∈ nonZeroDivisors O'
  · exact hψρ.formallyEtale_algebraMap_comp_map_id hπ' hρ' E' L'
  · -- Otherwise `π'` is nilpotent, and `L'` is zero.
    have := IsLocalization.subsingleton (S := L') (M := .powers (algebraMap O' S' π'))
      ((IsLocalRing.isNilpotent_of_notMem_nonZeroDivisors hO' hπ').map (algebraMap O' S'))
    algebraize [(algebraMap S' L').comp (hψρ.map hρ' (AlgHom.id O A') : S →+* S')]
    exact RingHom.formallyEtale_algebraMap.2 inferInstance

end TauCeti.IsStrictLift
