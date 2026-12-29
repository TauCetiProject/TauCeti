/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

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

private theorem ker_mkₐ_comp_mkₐ :
    RingHom.ker ((Ideal.Quotient.mkₐ k K).comp (Ideal.Quotient.mkₐ k I) :
      A →+* (A ⧸ I) ⧸ K) = K.comap (Ideal.Quotient.mk I) := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_comap, AlgHom.coe_toRingHom, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

/-- The third isomorphism theorem for algebras with the second ideal given downstairs. -/
noncomputable def quotQuotEquivQuotComapₐ :
    ((A ⧸ I) ⧸ K) ≃ₐ[k] A ⧸ K.comap (Ideal.Quotient.mk I) :=
  (Ideal.quotientKerAlgEquivOfSurjective
    (f := (Ideal.Quotient.mkₐ k K).comp (Ideal.Quotient.mkₐ k I))
    ((Ideal.Quotient.mkₐ_surjective k K).comp (Ideal.Quotient.mkₐ_surjective k I))).symm.trans
      (Ideal.quotientEquivAlgOfEq k (ker_mkₐ_comp_mkₐ k I K))

@[simp]
theorem quotQuotEquivQuotComapₐ_mk (x : A) :
    quotQuotEquivQuotComapₐ k I K (Ideal.Quotient.mk K (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk (K.comap (Ideal.Quotient.mk I)) x := by
  rw [quotQuotEquivQuotComapₐ, AlgEquiv.trans_apply]
  -- The composite of the two algebra maps evaluates to the nested quotient maps on x.
  refine (congrArg (Ideal.quotientEquivAlgOfEq k (ker_mkₐ_comp_mkₐ k I K))
    (Ideal.quotientKerAlgEquivOfSurjective_symm_apply
      (f := (Ideal.Quotient.mkₐ k K).comp (Ideal.Quotient.mkₐ k I))
      ((Ideal.Quotient.mkₐ_surjective k K).comp (Ideal.Quotient.mkₐ_surjective k I)) x)).trans ?_
  exact Ideal.quotientEquivAlgOfEq_mk k _ _

@[simp]
theorem quotQuotEquivQuotComapₐ_symm_mk (x : A) :
    (quotQuotEquivQuotComapₐ k I K).symm (Ideal.Quotient.mk (K.comap (Ideal.Quotient.mk I)) x) =
      Ideal.Quotient.mk K (Ideal.Quotient.mk I x) := by
  rw [AlgEquiv.symm_apply_eq, quotQuotEquivQuotComapₐ_mk]

end DoubleQuot
