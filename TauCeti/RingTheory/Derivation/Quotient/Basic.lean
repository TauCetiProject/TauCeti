/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Derivations on quotient algebras

A derivation into a module over `A ⧸ I` descends to `A ⧸ I` precisely when it kills `I`.
`Derivation.liftQuotient` constructs this descent, retaining its value on representatives.
This is useful for presenting modules of differentials by equations.
-/

public section

namespace Derivation

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  (I : Ideal A) {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
  [Module (A ⧸ I) M] [IsScalarTower A (A ⧸ I) M]

/-- The additive map on `A ⧸ I` underlying `Derivation.liftQuotient`. It is a lift of `ℤ`-linear
maps, since `R` need not be a ring. -/
private def liftQuotientAux (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0) : A ⧸ I →ₗ[ℤ] M :=
  (I.restrictScalars ℤ).liftQ (D : A →+ M).toIntLinearMap (fun a ha ↦ by
    rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap]
    exact hD a ((I.restrictScalars_mem ℤ a).1 ha)) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv ℤ I).symm.toLinearMap

omit [Module (A ⧸ I) M] [IsScalarTower A (A ⧸ I) M] in
private theorem liftQuotientAux_mk (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0) (a : A) :
    D.liftQuotientAux I hD (Ideal.Quotient.mk I a) = D a := by
  rw [liftQuotientAux, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← Ideal.Quotient.mk_eq_mk,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply,
    AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_ofClass]

/-- Descend a derivation killing `I` to the quotient algebra `A ⧸ I`. -/
def liftQuotient (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0) :
    Derivation R (A ⧸ I) M where
  toFun := D.liftQuotientAux I hD
  map_add' := map_add _
  map_smul' r := Ideal.Quotient.mk_surjective.forall.2 fun a ↦ by
    rw [← Ideal.Quotient.mkₐ_eq_mk R, ← _root_.map_smul (Ideal.Quotient.mkₐ R I),
      Ideal.Quotient.mkₐ_eq_mk, liftQuotientAux_mk, liftQuotientAux_mk, map_smul, RingHom.id_apply]
  map_one_eq_zero' := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, ← map_one (Ideal.Quotient.mk I), liftQuotientAux_mk,
      map_one_eq_zero]
  leibniz' := Ideal.Quotient.mk_surjective.forall₂.2 fun a b ↦ by
    rw [LinearMap.coe_mk, AddHom.coe_mk, ← map_mul, liftQuotientAux_mk, liftQuotientAux_mk,
      liftQuotientAux_mk, leibniz, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul,
      algebraMap_smul]

/-- Descent preserves the value on every representative. -/
@[simp]
theorem liftQuotient_mk (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0) (a : A) :
    D.liftQuotient I hD (Ideal.Quotient.mk I a) = D a :=
  D.liftQuotientAux_mk I hD a

/-- A descended derivation is uniquely determined by its values on representatives. -/
theorem liftQuotient_unique (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0)
    (E : Derivation R (A ⧸ I) M) (hE : ∀ a, E (Ideal.Quotient.mk I a) = D a) :
    E = D.liftQuotient I hD := by
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hE a

end Derivation
