/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.Quotient
public import TauCeti.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Reduction of a tensor product modulo an integer

The tensor product of the reductions over the reduced base is the reduction
of the tensor product. The equivalence is characterized on pure tensors.
-/

public noncomputable section

open TensorProduct

namespace Algebra.TensorProduct

variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] (m : ℕ)

local notation "M" X => Ideal.span {(m : X)}
local notation "D" X => X ⧸ M X
local notation "q" X => Ideal.Quotient.mk (M X)
local notation "r" X => Ideal.quotientMap (M X) (algebraMap R X) Ideal.span_natCast_le_comap

private theorem tower :
    letI := (r A).toAlgebra
    IsScalarTower R (D R) (D A) := by
  let := (r A).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R A (D A), RingHom.algebraMap_toAlgebra,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk]

private theorem sup_eq :
    (M A).map (includeLeft : A →ₐ[R] A ⊗[R] B).toRingHom ⊔
      (M B).map (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom = M (A ⊗[R] B) := by
  rw [Ideal.map_span_natCast, Ideal.map_span_natCast, sup_idem]

/-- Reduction of both factors and the base modulo the same integer. -/
def modNatCastEquiv :
    letI := (r A).toAlgebra
    letI := (r B).toAlgebra
    (D A) ⊗[D R] (D B) ≃ₐ[R] (D (A ⊗[R] B)) := by
  letI := (r A).toAlgebra
  letI := (r B).toAlgebra
  have := tower R A m
  have := tower R B m
  have : CompatibleSMul R (D R) (D A) (D B) :=
    CompatibleSMul.of_algebraMap_surjective _ _ Ideal.Quotient.mk_surjective
  exact (equivOfCompatibleSMul R (D R) R (D A) (D B)).trans <|
    (quotientTensorQuotientEquiv (A := R) (M A) (M B)).trans <|
      Ideal.quotientEquivAlgOfEq R (sup_eq R A B m)

theorem modNatCastEquiv_tmul (a : A) (b : B) :
    letI := (r A).toAlgebra
    letI := (r B).toAlgebra
    modNatCastEquiv R A B m ((q A) a ⊗ₜ[D R] (q B) b) = (q (A ⊗[R] B)) (a ⊗ₜ[R] b) := by
  let := (r A).toAlgebra
  let := (r B).toAlgebra
  rw [modNatCastEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
  change Ideal.quotientEquivAlgOfEq R (sup_eq R A B m)
    (quotientTensorQuotientEquiv (A := R) (M A) (M B) ((q A) a ⊗ₜ[R] (q B) b)) = _
  rw [quotientTensorQuotientEquiv_tmul]
  exact Ideal.quotientEquivAlgOfEq_mk R (sup_eq R A B m) _

end Algebra.TensorProduct
