/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.LinearAlgebra.Dimension.Localization
import TauCeti.Algebra.Algebra.Hom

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

variable [IsDomain A]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A domain over `R` has a field as its generic fibre if that fibre has positive finite
dimension over the fraction field `K` of `R`. -/
theorem isField_genericFiber (h : 0 < Module.finrank K (K ⊗[R] A)) :
    IsField (K ⊗[R] A) := by
  have := Module.finite_of_finrank_pos h
  have : FaithfulSMul R A := by
    by_contra hn
    exact h.ne' ((TensorProduct.isBaseChange R A K).finrank_eq.trans
      (Module.finrank_eq_zero_of_not_faithfulSMul hn))
  have : IsLocalization (Algebra.algebraMapSubmonoid A R⁰) (K ⊗[R] A) :=
    IsLocalization.tensorRight K R⁰
  have hM : Algebra.algebraMapSubmonoid A R⁰ ≤ A⁰ :=
    map_le_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective R A) le_rfl
  have : IsDomain (K ⊗[R] A) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hM
  exact IsField.of_isDomain_of_finite K _

/-- For a domain `A` over `R`, a generic fibre of positive finite dimension over
`K = Frac R` is a fraction field of `A`. -/
theorem isFractionRing_genericFiber (h : 0 < Module.finrank K (K ⊗[R] A)) :
    IsFractionRing A (K ⊗[R] A) := by
  let _ := (isField_genericFiber h).toField
  have : IsLocalization (Algebra.algebraMapSubmonoid A R⁰) (K ⊗[R] A) :=
    IsLocalization.tensorRight K R⁰
  exact IsFractionRing.of_semifield_isLocalization (Algebra.algebraMapSubmonoid A R⁰) _

variable (K) (f : A →ₐ[R] B) [Module.Finite K (K ⊗[R] B)]

/-- For a domain `A` and an algebra `B` with nonzero finite generic fibre over `K = Frac R`,
an `R`-algebra map `A → B` induces a bijection on generic fibres if the generic rank of `B`
is at most that of `A`. -/
theorem bijective_genericFiber_of_finrank_le [Nontrivial (K ⊗[R] B)]
    (hd : Module.finrank K (K ⊗[R] B) ≤ Module.finrank K (K ⊗[R] A)) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id K K) f) := by
  let φ := Algebra.TensorProduct.map (AlgHom.id K K) f
  have h : 0 < Module.finrank K (K ⊗[R] A) := Module.finrank_pos.trans_le hd
  let _ := (isField_genericFiber h).toField
  have := Module.finite_of_finrank_pos h
  have hi : Function.Injective φ := φ.toRingHom.injective
  have he := (LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) hi).antisymm hd
  exact φ.bijective_of_finrank_eq he

variable [Nontrivial B]
  (hB : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B))
  (hd : Module.finrank K (K ⊗[R] B) ≤ Module.finrank K (K ⊗[R] A))

include hB hd

include f in
/-- Let `A` be a domain over `R` mapping to a nonzero `R`-algebra `B` embedded in its
finite generic fibre. If the generic rank of `B` is at most that of `A`, then `B` is a domain. -/
theorem isDomain_of_genericFiber_finrank_le : IsDomain B := by
  have : Nontrivial (K ⊗[R] B) := hB.nontrivial
  let φ := Algebra.TensorProduct.map (AlgHom.id K K) f
  have e := AlgEquiv.ofBijective φ (bijective_genericFiber_of_finrank_le K f hd)
  have : IsField (K ⊗[R] B) :=
    e.symm.toRingEquiv.isField (isField_genericFiber (Module.finrank_pos.trans_le hd))
  let _ : Field (K ⊗[R] B) := this.toField
  exact hB.isDomain (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B)

/-- For a tower `R → A → B` with `A` a domain and `B` nonzero and embedded in its finite
generic fibre over `R`, the fraction field of `B` is a fraction field of `A` if the generic
rank of `B` is at most that of `A`. -/
theorem isFractionRing_of_genericFiber_finrank_le [Algebra A B] [IsScalarTower R A B]
    (L : Type*) [CommRing L] [Algebra B L] [Algebra A L] [IsScalarTower A B L]
    [IsFractionRing B L] :
    IsFractionRing A L := by
  let f := IsScalarTower.toAlgHom R A B
  have : IsDomain B := isDomain_of_genericFiber_finrank_le K f hB hd
  have : Nontrivial (K ⊗[R] B) := hB.nontrivial
  have := isFractionRing_genericFiber (Module.finrank_pos.trans_le hd)
  have := isFractionRing_genericFiber (Module.finrank_pos (R := K) (M := K ⊗[R] B))
  let e := AlgEquiv.ofBijective (Algebra.TensorProduct.map (AlgHom.id K K) f)
    (bijective_genericFiber_of_finrank_le K f hd)
  let i := IsLocalization.algEquiv B⁰ (K ⊗[R] B) L
  apply IsFractionRing.of_algEquiv (K := K ⊗[R] A)
  refine AlgEquiv.ofCommutes (e.toRingEquiv.trans i.toRingEquiv) fun a ↦ ?_
  have he : e (algebraMap A (K ⊗[R] A) a) = algebraMap B (K ⊗[R] B) (algebraMap A B a) := by
    simp [e, f, Algebra.TensorProduct.right_algebraMap_apply]
  rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv, he]
  rw [i.commutes, ← IsScalarTower.algebraMap_apply]

end TauCeti
