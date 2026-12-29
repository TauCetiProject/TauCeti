/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearMap.BaseChange
public import TauCeti.RingTheory.Connection.Canonical
public import TauCeti.RingTheory.Connection.TensorProduct

/-!
# Pairings of modules with canonical connection

`TauCeti.ModuleConnection.isHorizontal_canonical_baseChange₂` proves that extending a
bilinear pairing over constants gives a horizontal map on the tensor product.

For example, let `H` be the cohomology grading of `TauCeti.KaehlerDeRham.isDGAlgebra K S`.
Taking the pairing `TensorProduct.curry (TauCeti.gradedMulMap H m n)` gives the cup product
`(a ⊗ x, b ⊗ y) ↦ ab ⊗ (x ∪ y)` in the constant-family model for the Gauss–Manin connection.

Identifying the geometric connection and cup product with this model is a separate step.
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

/-- Extending a bilinear map over constants gives a horizontal pairing for the canonical
connections. Only the two scalar coefficients contribute to the Leibniz rule. -/
theorem isHorizontal_canonical_baseChange₂ {R A Ω K M N P : Type*}
    [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid Ω] [Module A Ω] [Module R Ω]
    [CommSemiring K] [Algebra K A] [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]
    [AddCommMonoid P] [Module K P] (d : Derivation R A Ω)
    (hd : ∀ k : K, d (algebraMap K A k) = 0) (B : M →ₗ[K] N →ₗ[K] P) :
    ((canonical d hd M).tensor (canonical d hd N)).IsHorizontal (canonical d hd P)
      (TensorProduct.lift (B.baseChange₂ A)) := by
  refine (isHorizontal_lift_iff ..).2 fun x y ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, LinearMap.rTensor_add, hx, hx', add_add_add_comm]
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' =>
      simp only [map_add, LinearMap.add_apply, LinearMap.rTensor_add, hy, hy', add_add_add_comm]
    | tmul b n =>
      simp [Derivation.leibniz, tmul_add, smul_tmul', add_comm]

end TauCeti.ModuleConnection
