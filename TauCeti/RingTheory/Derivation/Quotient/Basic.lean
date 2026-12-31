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

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (I : Ideal A) {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
  [Module (A ⧸ I) M] [IsScalarTower A (A ⧸ I) M]

/-- Descend a derivation killing `I` to the quotient algebra `A ⧸ I`. -/
def liftQuotient (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0) :
    Derivation R (A ⧸ I) M where
  __ := ((I.restrictScalars R).liftQ D.toLinearMap (fun x hx ↦
    LinearMap.mem_ker.mpr (hD x ((I.restrictScalars_mem R x).mp hx)))).comp
      (Submodule.Quotient.restrictScalarsEquiv R I).symm.toLinearMap
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← Ideal.Quotient.mk_eq_mk, Submodule.Quotient.restrictScalarsEquiv_symm_mk,
      Submodule.liftQ_apply]
    exact (D.leibniz a b).trans (congrArg₂ (· + ·)
      (algebraMap_smul (A ⧸ I) a (D b)).symm (algebraMap_smul (A ⧸ I) b (D a)).symm)

/-- Descent preserves the value on every representative. -/
@[simp]
theorem liftQuotient_mk (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0) (a : A) :
    D.liftQuotient I hD (Ideal.Quotient.mk I a) = D a :=
  (rfl)

/-- A descended derivation is uniquely determined by its values on representatives. -/
theorem liftQuotient_unique (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0)
    (E : Derivation R (A ⧸ I) M) (hE : ∀ a, E (Ideal.Quotient.mk I a) = D a) :
    E = D.liftQuotient I hD := by
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hE a

/-- A derivation on `A ⧸ I` equals `D.liftQuotient I hD` if and only if it agrees with `D` on
representatives. -/
theorem eq_liftQuotient_iff (D : Derivation R A M) (hD : ∀ a ∈ I, D a = 0)
    (E : Derivation R (A ⧸ I) M) :
    E = D.liftQuotient I hD ↔ ∀ a, E (Ideal.Quotient.mk I a) = D a :=
  ⟨fun h a ↦ by rw [h, liftQuotient_mk], D.liftQuotient_unique I hD E⟩

/-- Descending the zero derivation to `A ⧸ I` gives the zero derivation. -/
@[simp]
theorem liftQuotient_zero :
    (0 : Derivation R A M).liftQuotient I (fun _ _ ↦ rfl) = 0 :=
  ((0 : Derivation R A M).liftQuotient_unique I _ 0 fun _ ↦ rfl).symm

/-- Descent to `A ⧸ I` preserves addition of derivations. -/
theorem liftQuotient_add (D₁ D₂ : Derivation R A M) (h₁ : ∀ a ∈ I, D₁ a = 0)
    (h₂ : ∀ a ∈ I, D₂ a = 0) :
    (D₁ + D₂).liftQuotient I (fun a ha ↦ by simp [h₁ a ha, h₂ a ha]) =
      D₁.liftQuotient I h₁ + D₂.liftQuotient I h₂ :=
  ((D₁ + D₂).liftQuotient_unique I _ _ fun a ↦ by simp).symm

/-- Descent to `A ⧸ I` preserves scalar multiplication by `A`. -/
theorem liftQuotient_smul [SMulCommClass R A M] [SMulCommClass R (A ⧸ I) M] (a : A)
    (D : Derivation R A M) (hD : ∀ b ∈ I, D b = 0) :
    (a • D).liftQuotient I (fun b hb ↦ by simp [hD b hb]) =
      (Ideal.Quotient.mk I a) • D.liftQuotient I hD :=
  ((a • D).liftQuotient_unique I _ _ fun b ↦ by
    simp only [smul_apply, liftQuotient_mk]
    exact algebraMap_smul (A ⧸ I) a (D b)).symm

end Derivation
