/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Ring.Hom.InjSurj

/-!
# Finite algebras with the same generic rank

A domain over `R` whose generic fibre is finite and nonzero has a field as its generic fibre.
Consequently a map from it to a nonzero algebra embedded in its finite generic fibre is
generically an isomorphism as soon as the target's generic rank is at most the source's. In
particular the target is a domain, with the same fraction field, even when it was initially
allowed to have several components. Finiteness and faithfulness of the source are not assumed:
the rank bound forces them generically.
-/

public section

open scoped TensorProduct nonZeroDivisors

namespace TauCeti

variable {R K A B : Type*} [CommRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

private theorem faithfulSMul_of_finrank_genericFiber_pos
    (h : 0 < Module.finrank K (K ⊗[R] A)) : FaithfulSMul R A := by
  have := Module.nontrivial_of_finrank_pos h
  refine (faithfulSMul_iff_algebraMap_injective R A).mpr
    ((injective_iff_map_eq_zero _).mpr fun r hr ↦ IsFractionRing.injective R K ?_)
  have H : algebraMap R K r • (1 : K ⊗[R] A) = 0 := by
    rw [algebraMap_smul, Algebra.TensorProduct.one_def, ← TensorProduct.tmul_smul,
      Algebra.smul_def, hr, zero_mul, TensorProduct.tmul_zero]
  exact (map_zero (algebraMap R K)).symm ▸ (smul_eq_zero.mp H).resolve_right one_ne_zero

variable [IsDomain A]

private theorem isField_genericFiber (h : 0 < Module.finrank K (K ⊗[R] A)) :
    IsField (K ⊗[R] A) := by
  have := Module.finite_of_finrank_pos h
  have := faithfulSMul_of_finrank_genericFiber_pos h
  let _ := Algebra.TensorProduct.rightAlgebra (R := R) (A := K) (B := A)
  have : IsLocalization (Algebra.algebraMapSubmonoid A R⁰) (K ⊗[R] A) :=
    IsLocalization.tensorRight K R⁰
  have hM : Algebra.algebraMapSubmonoid A R⁰ ≤ A⁰ :=
    map_le_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective R A) le_rfl
  have : IsDomain (K ⊗[R] A) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hM
  exact IsField.of_isDomain_of_finite K _

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private theorem isFractionRing_genericFiber (h : 0 < Module.finrank K (K ⊗[R] A)) :
    IsFractionRing A (K ⊗[R] A) := by
  let _ := (isField_genericFiber h).toField
  have : IsLocalization (Algebra.algebraMapSubmonoid A R⁰) (K ⊗[R] A) :=
    IsLocalization.tensorRight K R⁰
  exact IsFractionRing.of_semifield_isLocalization (Algebra.algebraMapSubmonoid A R⁰) _

variable (K) (f : A →ₐ[R] B) [Nontrivial B] [Module.Finite K (K ⊗[R] B)]
  (hB : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B))
  (hd : Module.finrank K (K ⊗[R] B) ≤ Module.finrank K (K ⊗[R] A))

include hB hd

omit [IsFractionRing R K] [IsDomain A] in
private theorem finrank_genericFiber_pos : 0 < Module.finrank K (K ⊗[R] A) :=
  have : Nontrivial (K ⊗[R] B) := hB.nontrivial
  Module.finrank_pos.trans_le hd

include f

/-- The morphism on generic fibres is bijective whenever the target generic rank is at most
the source generic rank. -/
theorem bijective_genericFiber_of_finrank_le :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id K K) f) := by
  let φ := Algebra.TensorProduct.map (AlgHom.id K K) f
  let _ : Field (K ⊗[R] A) := (isField_genericFiber (finrank_genericFiber_pos K hB hd)).toField
  have := Module.finite_of_finrank_pos (finrank_genericFiber_pos K hB hd)
  have : Nontrivial (K ⊗[R] B) := hB.nontrivial
  have hi : Function.Injective φ := φ.toRingHom.injective
  have he := (LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) hi).antisymm hd
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩

/-- The total algebra is a domain: vertical components are excluded by injection into the
generic fibre, and the rank bound forces that fibre to be a field. -/
theorem isDomain_of_genericFiber_finrank_le : IsDomain B := by
  let φ := Algebra.TensorProduct.map (AlgHom.id K K) f
  have e := AlgEquiv.ofBijective φ (bijective_genericFiber_of_finrank_le K f hB hd)
  have : IsField (K ⊗[R] B) :=
    e.symm.toRingEquiv.isField (isField_genericFiber (finrank_genericFiber_pos K hB hd))
  let _ : Field (K ⊗[R] B) := this.toField
  exact hB.isDomain (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B)

/-- Every element of the target is the quotient of an element of the source by a nonzero
scalar from the base. -/
theorem exists_smul_mem_range_of_genericFiber_finrank_le (b : B) :
    ∃ r : R⁰, ∃ a : A, (r : R) • b = f a := by
  let φ := Algebra.TensorProduct.map (AlgHom.id K K) f
  obtain ⟨x, hx⟩ := (bijective_genericFiber_of_finrank_le K f hB hd).surjective
    (Algebra.TensorProduct.includeRight b)
  let _ := Algebra.TensorProduct.rightAlgebra (R := R) (A := K) (B := A)
  have : IsLocalization (Algebra.algebraMapSubmonoid A R⁰) (K ⊗[R] A) :=
    IsLocalization.tensorRight K R⁰
  obtain ⟨⟨a, _, ⟨r, hr, rfl⟩⟩, e⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid A R⁰) x
  refine ⟨⟨r, hr⟩, a, hB ?_⟩
  have H := congrArg φ e
  change φ (x * ((1 : K) ⊗ₜ[R] algebraMap R A r)) = φ ((1 : K) ⊗ₜ[R] a) at H
  rw [map_mul, show φ x = _ from hx] at H
  simpa [φ, Algebra.smul_def, mul_comm] using H

/-- The original map is injective as well. -/
theorem injective_of_genericFiber_finrank_le : Function.Injective f := by
  have := isFractionRing_genericFiber (finrank_genericFiber_pos K hB hd)
  intro x y e
  apply IsFractionRing.injective A (K ⊗[R] A)
  apply (bijective_genericFiber_of_finrank_le K f hB hd).injective
  change (1 : K) ⊗ₜ[R] f x = 1 ⊗ₜ[R] f y
  rw [e]

omit f in
/-- The fraction field of the target is also a fraction field of the source algebra. -/
theorem isFractionRing_of_genericFiber_finrank_le [Algebra A B] [IsScalarTower R A B] :
    IsFractionRing A (FractionRing B) := by
  let f := IsScalarTower.toAlgHom R A B
  have : IsDomain B := isDomain_of_genericFiber_finrank_le K f hB hd
  have : Nontrivial (K ⊗[R] B) := hB.nontrivial
  have := isFractionRing_genericFiber (finrank_genericFiber_pos K hB hd)
  have := isFractionRing_genericFiber (Module.finrank_pos (R := K) (M := K ⊗[R] B))
  let e := AlgEquiv.ofBijective (Algebra.TensorProduct.map (AlgHom.id K K) f)
    (bijective_genericFiber_of_finrank_le K f hB hd)
  let i := IsLocalization.algEquiv B⁰ (K ⊗[R] B) (FractionRing B)
  apply IsFractionRing.of_algEquiv (K := K ⊗[R] A)
  refine AlgEquiv.ofCommutes (e.toRingEquiv.trans i.toRingEquiv) fun a ↦ ?_
  change i (algebraMap B (K ⊗[R] B) (algebraMap A B a)) = _
  rw [i.commutes, ← IsScalarTower.algebraMap_apply]

end TauCeti
