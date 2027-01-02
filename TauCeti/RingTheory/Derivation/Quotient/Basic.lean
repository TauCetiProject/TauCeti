/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.Module.LinearMap.Descend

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
noncomputable def liftQuotient (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0) :
    Derivation R (A ⧸ I) M :=
  let φ : A ⧸ I →ₗ[R] M := (Ideal.Quotient.mkₐ R I).toLinearMap.descend
    (Ideal.Quotient.mkₐ_surjective R I) D.toLinearMap fun x y h ↦ by
      rw [coeFn_coe, ← sub_eq_zero, ← map_sub]
      exact hD _ (Ideal.Quotient.eq.1 (by simpa using h))
  have hφ (a : A) : φ (Ideal.Quotient.mk I a) = D a := LinearMap.descend_apply ..
  { toLinearMap := φ
    map_one_eq_zero' := by simpa using hφ 1
    leibniz' := Ideal.Quotient.mk_surjective.forall₂.2 fun a b ↦ by
      simp only [← map_mul, hφ, leibniz]
      simp only [← Ideal.Quotient.algebraMap_eq, algebraMap_smul] }

/-- Descent preserves the value on every representative. -/
@[simp]
theorem liftQuotient_mk (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0) (a : A) :
    D.liftQuotient I hD (Ideal.Quotient.mk I a) = D a :=
  LinearMap.descend_apply ..

/-- A descended derivation is uniquely determined by its values on representatives. -/
theorem liftQuotient_unique (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0)
    (E : Derivation R (A ⧸ I) M) (hE : ∀ a, E (Ideal.Quotient.mk I a) = D a) :
    E = D.liftQuotient I hD := by
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hE, liftQuotient_mk]

end Derivation
