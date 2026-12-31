/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Tensor products with an ideal that is a module over another algebra

Let `k` be a commutative ring, let `I` be an ideal of a `k`-algebra `R`, and let `I` also be a
module over a `k`-algebra `A`. For a `k`-module `M` this file defines the map
`I ⊗[A] (A ⊗[k] M) → R ⊗[k] M` with `n ⊗ (a ⊗ m) ↦ (a • n) ⊗ m`.

The main case is a homomorphism `ψ : A → R ⧸ I`, where `A` acts on `I` by `a • n = r * n` for each
`r : R` that lifts `ψ a`. This hypothesis implies that `I` has square zero. In this case the map
sends `n ⊗ y` to `n • w` for each `w` in `R ⊗[k] M` with the same image as `y` in `(R ⧸ I) ⊗[k] M`.

## Main definitions

* `Ideal.tensorInclusion`: the map `I ⊗[A] (A ⊗[k] M) → R ⊗[k] M`.

## Main results

* `Ideal.mul_self_le_bot_of_forall_smul_eq`: if `A` acts on `I` through `ψ : A → R ⧸ I`, then `I`
  has square zero.
* `Ideal.tensorInclusion_tmul`: the value of the map at `n ⊗ y`, if `A` acts through `ψ`.
-/

public section

open TensorProduct

noncomputable section

namespace Ideal

variable {k R A : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
  (I : Ideal R) [Module A I] [IsScalarTower k A I] (M : Type*) [AddCommGroup M] [Module k M]

variable (k A) in
/-- The map `I ⊗[A] (A ⊗[k] M) → R ⊗[k] M` with `n ⊗ (a ⊗ m) ↦ (a • n) ⊗ m`, for an ideal `I` of `R`
that is a module over a `k`-algebra `A`. It need not be injective. -/
def tensorInclusion : I ⊗[A] (A ⊗[k] M) →ₗ[k] R ⊗[k] M :=
  (I.subtype.restrictScalars k).rTensor M ∘ₗ
    (AlgebraTensorModule.cancelBaseChange k A A I M).toLinearMap.restrictScalars k

variable {M}

@[simp]
theorem tensorInclusion_tmul_tmul (n : I) (a : A) (m : M) :
    tensorInclusion k A I M (n ⊗ₜ (a ⊗ₜ m)) = ((a • n : I) : R) ⊗ₜ m := by
  simp [tensorInclusion]

variable {I} {ψ : A →ₐ[k] R ⧸ I}
  (hψ : ∀ (a : A) (r : R) (n : I), Ideal.Quotient.mk I r = ψ a → ((a • n : I) : R) = r * n)

omit [IsScalarTower k A I] in
include hψ in
/-- If the action of `A` on the ideal `I` is given by lifts to `R` of the values of a homomorphism
`ψ : A → R ⧸ I`, then `I` has square zero, since the elements of `I` lift `ψ 0`. -/
theorem mul_self_le_bot_of_forall_smul_eq : I * I ≤ ⊥ :=
  Ideal.mul_le.2 fun r hr n hn ↦ by
    simpa using (hψ 0 r ⟨n, hn⟩ (by simpa [Ideal.Quotient.eq_zero_iff_mem] using hr)).symm

omit [IsScalarTower k A I] in
include hψ in
/-- If the action of `A` on the ideal `I` is given by lifts to `R` of the values of a homomorphism
`ψ : A → R ⧸ I` of `k`-algebras, then it is compatible with the action of `k`. -/
theorem isScalarTower_of_forall_smul_eq : IsScalarTower k A I :=
  .of_algebraMap_smul fun r n ↦ Subtype.ext <| by
    rw [hψ _ (algebraMap k R r) n (by simp), Submodule.coe_smul_of_tower, Algebra.smul_def]

include hψ in
/-- If `A` acts on the ideal `I` through `ψ : A → R ⧸ I`, then `tensorInclusion` sends `n ⊗ y` to
`n • w` for each `w` in `R ⊗[k] M` with the same image as `y` in `(R ⧸ I) ⊗[k] M`. -/
theorem tensorInclusion_tmul (n : I) {y : A ⊗[k] M} {w : R ⊗[k] M}
    (hw : (Ideal.Quotient.mkₐ k I).toLinearMap.rTensor M w = ψ.toLinearMap.rTensor M y) :
    tensorInclusion k A I M (n ⊗ₜ y) = (n : R) • w := by
  -- Multiplication by `n` is zero on `I`, so it is a linear map `μ` on `R ⧸ I`.
  let μ : R ⧸ I →ₗ[k] R := (Submodule.liftQ I (LinearMap.mulLeft R (n : R)) fun r hr ↦
    mul_self_le_bot_of_forall_smul_eq hψ (Ideal.mul_mem_mul n.property hr)).restrictScalars k
  -- This is the value of `Submodule.liftQ` at the class of `r`.
  have hμ (r : R) : μ (Ideal.Quotient.mk I r) = n * r := rfl
  have hw' : μ.rTensor M ((Ideal.Quotient.mkₐ k I).toLinearMap.rTensor M w) = (n : R) • w := by
    clear hw
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul r ξ => simp [hμ, smul_tmul']
  rw [← hw', hw]
  clear hw hw'
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul a ξ =>
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ψ a)
    simp [tensorInclusion_tmul_tmul, ← hr, hμ, hψ a r n hr, mul_comm]

end Ideal
