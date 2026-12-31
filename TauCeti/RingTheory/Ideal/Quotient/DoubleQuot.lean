/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Ideal.Quotient.Ker.Equiv

/-!
# Quotienting a noncommutative algebra twice

For a two-sided ideal of a quotient algebra, taking the further quotient amounts
to quotienting the original algebra by its inverse image. The composite of the
two quotient maps gives the comparison without commutativity of the algebra.
-/

public section

namespace DoubleQuot

variable (k : Type*) [CommSemiring k] {A : Type*} [Ring A] [Algebra k A]
  (I : Ideal A) [I.IsTwoSided] (K : Ideal (A ⧸ I)) [K.IsTwoSided]

/-- The third isomorphism theorem for algebras with the second ideal given downstairs. -/
noncomputable def quotQuotEquivQuotComapₐ :
    ((A ⧸ I) ⧸ K) ≃ₐ[k] A ⧸ K.comap (Ideal.Quotient.mk I) :=
  (TauCeti.Ideal.quotientAlgEquivOfKerEq
    (f := (Ideal.Quotient.mkₐ k K).comp (Ideal.Quotient.mkₐ k I))
    ((Ideal.Quotient.mkₐ_surjective k K).comp (Ideal.Quotient.mkₐ_surjective k I))
    (by rw [← AlgHom.comap_ker, Ideal.Quotient.mkₐ_ker, ← AlgHom.toRingHom_eq_coe,
      Ideal.Quotient.mkₐ_toRingHom])).symm

@[simp]
theorem quotQuotEquivQuotComapₐ_mk (x : A) :
    quotQuotEquivQuotComapₐ k I K (Ideal.Quotient.mk K (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk (K.comap (Ideal.Quotient.mk I)) x := by
  rw [quotQuotEquivQuotComapₐ]
  -- The composite of the two algebra maps evaluates to the nested quotient maps on x.
  exact TauCeti.Ideal.quotientAlgEquivOfKerEq_symm_apply _ _ x

@[simp]
theorem quotQuotEquivQuotComapₐ_symm_mk (x : A) :
    (quotQuotEquivQuotComapₐ k I K).symm (Ideal.Quotient.mk (K.comap (Ideal.Quotient.mk I)) x) =
      Ideal.Quotient.mk K (Ideal.Quotient.mk I x) := by
  rw [quotQuotEquivQuotComapₐ, AlgEquiv.symm_symm]
  -- As above, the composite sends x to its class modulo I and then K.
  exact TauCeti.Ideal.quotientAlgEquivOfKerEq_mk _ _ x

end DoubleQuot
