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

/-- Descend a derivation killing `I` to the quotient algebra `A ⧸ I`. -/
def liftQuotient (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0) : Derivation R (A ⧸ I) M :=
  -- by definition, `A ⧸ I` is the quotient of the additive group of `A` by `I.toAddSubgroup`
  let φ : A ⧸ I →+ M := QuotientAddGroup.lift I.toAddSubgroup (D : A →+ M) hD
  have hφ (a : A) : φ (Ideal.Quotient.mk I a) = D a := QuotientAddGroup.lift_mk ..
  { toFun := φ
    map_add' := map_add φ
    map_smul' r := Ideal.Quotient.mk_surjective.forall.2 fun a ↦ by
      rw [← Ideal.Quotient.mkₐ_eq_mk R, ← _root_.map_smul (Ideal.Quotient.mkₐ R I),
        Ideal.Quotient.mkₐ_eq_mk, hφ, hφ, map_smul, RingHom.id_apply]
    map_one_eq_zero' := by simpa using hφ 1
    leibniz' := Ideal.Quotient.mk_surjective.forall₂.2 fun a b ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ← map_mul, hφ, leibniz]
      simp only [← Ideal.Quotient.algebraMap_eq, algebraMap_smul] }

/-- Descent preserves the value on every representative. -/
@[simp]
theorem liftQuotient_mk (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0) (a : A) :
    D.liftQuotient I hD (Ideal.Quotient.mk I a) = D a :=
  -- by definition, this is the value of the lift to the quotient of the additive group
  QuotientAddGroup.lift_mk (φ := (D : A →+ M)) I.toAddSubgroup hD a

/-- A descended derivation is uniquely determined by its values on representatives. -/
theorem liftQuotient_unique (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0)
    (E : Derivation R (A ⧸ I) M) (hE : ∀ a, E (Ideal.Quotient.mk I a) = D a) :
    E = D.liftQuotient I hD := by
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hE a

end Derivation
