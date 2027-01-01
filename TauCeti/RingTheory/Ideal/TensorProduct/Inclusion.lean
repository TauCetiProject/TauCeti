/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.RingTheory.Ideal.Quotient.SquareZero

/-!
# Tensor products with an ideal that is a module over another algebra

Let `k` be a commutative semiring, let `I` be a left ideal of a `k`-algebra `R`, and let `I` also be
a module over a commutative `k`-algebra `A`. For a `k`-module `M` this file defines the map
`I ⊗[A] (A ⊗[k] M) → R ⊗[k] M` with `n ⊗ (a ⊗ m) ↦ (a • n) ⊗ m`.

The main case is a commutative ring `R` with a homomorphism `ψ : A → R ⧸ I`, where `A` acts on `I`
by `a • n = r * n` for each `r : R` that lifts `ψ a`. This hypothesis implies that `I` has square
zero, and `Ideal.moduleOfMulSelfLeBot` is such an action. In this case the map sends `n ⊗ y` to
`n • w` for each `w` in `R ⊗[k] M` with the same image as `y` in `(R ⧸ I) ⊗[k] M`.

## Main definitions

* `Ideal.tensorInclusion`: the map `I ⊗[A] (A ⊗[k] M) → R ⊗[k] M`.

## Main results

* `Ideal.tensorInclusion_tmul`: the value of the map at `n ⊗ y`, if `A` acts through `ψ`.
* `Ideal.tensorInclusion_lTensor`: the map intertwines linear maps over `A` and over `R` that agree
  over `R ⧸ I`.
-/

public section

open TensorProduct

noncomputable section

namespace Ideal

variable {k : Type*} [CommSemiring k]

section Semiring

variable {A R : Type*} [CommSemiring A] [Algebra k A] [Semiring R] [Algebra k R] (I : Ideal R)
  [Module A I] [IsScalarTower k A I] (M : Type*) [AddCommMonoid M] [Module k M]

variable (k A) in
/-- The map `I ⊗[A] (A ⊗[k] M) → R ⊗[k] M` with `n ⊗ (a ⊗ m) ↦ (a • n) ⊗ m`, for a left ideal `I` of
`R` that is a module over a commutative `k`-algebra `A`. It need not be injective. -/
def tensorInclusion : I ⊗[A] (A ⊗[k] M) →ₗ[k] R ⊗[k] M :=
  (I.subtype.restrictScalars k).rTensor M ∘ₗ
    (AlgebraTensorModule.cancelBaseChange k A A I M).toLinearMap.restrictScalars k

variable {M}

/-- The map is the composite of `I ⊗[A] (A ⊗[k] M) ≃ I ⊗[k] M` with the map that the inclusion of
`I` in `R` induces. -/
theorem tensorInclusion_apply (z : I ⊗[A] (A ⊗[k] M)) :
    tensorInclusion k A I M z = (I.subtype.restrictScalars k).rTensor M
      (AlgebraTensorModule.cancelBaseChange k A A I M z) :=
  (rfl)

@[simp]
theorem tensorInclusion_tmul_tmul (n : I) (a : A) (m : M) :
    tensorInclusion k A I M (n ⊗ₜ (a ⊗ₜ m)) = ((a • n : I) : R) ⊗ₜ m := by
  simp [tensorInclusion]

end Semiring

section CommRing

variable {A R : Type*} [CommSemiring A] [Algebra k A] [CommRing R] [Algebra k R] {I : Ideal R}
  [Module A I] [IsScalarTower k A I] {M : Type*} [AddCommMonoid M] [Module k M] {ψ : A →ₗ[k] R ⧸ I}
  (hψ : ∀ (a : A) (r : R) (n : I), Ideal.Quotient.mk I r = ψ a → ((a • n : I) : R) = r * n)

include hψ in
/-- If `A` acts on the ideal `I` through a linear map `ψ : A → R ⧸ I`, then `tensorInclusion` sends
`n ⊗ y` to `n • w` for each `w` in `R ⊗[k] M` with the same image as `y` in `(R ⧸ I) ⊗[k] M`. -/
theorem tensorInclusion_tmul (n : I) {y : A ⊗[k] M} {w : R ⊗[k] M}
    (hw : (Ideal.Quotient.mkₐ k I).toLinearMap.rTensor M w = ψ.rTensor M y) :
    tensorInclusion k A I M (n ⊗ₜ y) = (n : R) • w := by
  -- Multiplication by `n` is zero on `I`, so it is a linear map `μ` on `R ⧸ I`.
  let μ : R ⧸ I →ₗ[k] R := (Submodule.liftQ I (LinearMap.mulLeft R (n : R)) fun r hr ↦
    mul_self_le_bot_of_forall_smul_eq hψ (Ideal.mul_mem_mul n.property hr)).restrictScalars k
  -- This is the value of `Submodule.liftQ` at the class of `r`.
  have hμ (r : R) : μ (Ideal.Quotient.mk I r) = n * r := rfl
  have hw' : μ.rTensor M ((Ideal.Quotient.mkₐ k I).toLinearMap.rTensor M w) = (n : R) • w := by
    rw [← LinearMap.rTensor_comp_apply, AlgebraTensorModule.smul_eq_lsmul_rTensor]
    exact LinearMap.congr_fun (congrArg _ (LinearMap.ext hμ)) w
  rw [← hw', hw]
  clear hw hw'
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul a ξ =>
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ψ a)
    simp [tensorInclusion_tmul_tmul, ← hr, hμ, hψ a r n hr, mul_comm]

include hψ in
/-- Let `A` act on the ideal `I` through a linear map `ψ : A → R ⧸ I`. If a linear map `f` over `A`
and a linear map `g` over `R` agree over `R ⧸ I`, then `tensorInclusion` intertwines `I ⊗ f` with
`g`. -/
theorem tensorInclusion_lTensor {M' : Type*} [AddCommMonoid M'] [Module k M']
    {f : A ⊗[k] M →ₗ[A] A ⊗[k] M'} {g : R ⊗[k] M →ₗ[R] R ⊗[k] M'}
    (hfg : ∀ y w, (Ideal.Quotient.mkₐ k I).toLinearMap.rTensor M w = ψ.rTensor M y →
      (Ideal.Quotient.mkₐ k I).toLinearMap.rTensor M' (g w) = ψ.rTensor M' (f y))
    (z : I ⊗[A] (A ⊗[k] M)) :
    tensorInclusion k A I M' (f.lTensor I z) = g (tensorInclusion k A I M z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul n y =>
    obtain ⟨w, hw⟩ := LinearMap.rTensor_surjective M
      (g := (Ideal.Quotient.mkₐ k I).toLinearMap) (Ideal.Quotient.mkₐ_surjective k I)
      (ψ.rTensor M y)
    rw [tensorInclusion_tmul hψ n hw, LinearMap.lTensor_tmul, map_smul]
    exact tensorInclusion_tmul hψ n (hfg y w hw)

end CommRing

end Ideal
