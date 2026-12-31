/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Tensor products with an ideal that is a module over another algebra

Let `k` be a commutative semiring, let `I` be a left ideal of a `k`-algebra `R`, and let `I` also be
a module over a commutative `k`-algebra `A`. For a `k`-module `M` this file defines the map
`I ⊗[A] (A ⊗[k] M) → R ⊗[k] M` with `n ⊗ (a ⊗ m) ↦ (a • n) ⊗ m`.

The main case is a commutative ring `R` with a homomorphism `ψ : A → R ⧸ I`, where `A` acts on `I`
by `a • n = r * n` for each `r : R` that lifts `ψ a`. This hypothesis implies that `I` has square
zero, and conversely each `ψ` gives such an action if `I` has square zero. In this case the map
sends `n ⊗ y` to `n • w` for each `w` in `R ⊗[k] M` with the same image
as `y` in `(R ⧸ I) ⊗[k] M`.

## Main definitions

* `Ideal.tensorInclusion`: the map `I ⊗[A] (A ⊗[k] M) → R ⊗[k] M`.
* `Ideal.moduleOfMulSelfLeBot`: the action of `A` on an ideal `I` of square zero that a homomorphism
  `ψ : A → R ⧸ I` gives.

## Main results

* `Ideal.coe_moduleOfMulSelfLeBot_smul`: in this action, `a` acts as each `r : R` that lifts `ψ a`.
* `Ideal.mul_self_le_bot_of_forall_smul_eq`: if `A` acts on `I` through `ψ : A → R ⧸ I`, then `I`
  has square zero.
* `Ideal.tensorInclusion_tmul`: the value of the map at `n ⊗ y`, if `A` acts through `ψ`.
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

section Module

variable {A R : Type*} [Semiring A] [Ring R] {I : Ideal R} [I.IsTwoSided]

/-- A two-sided ideal `I` of square zero is a module over `R ⧸ I`, and so over each semiring `A` with
a homomorphism `ψ : A → R ⧸ I`. This is not an instance, since it depends on `ψ`. -/
abbrev moduleOfMulSelfLeBot (ψ : A →+* R ⧸ I) (hI : I * I ≤ ⊥) : Module A I :=
  letI : Module (R ⧸ I) I := Module.IsTorsionBySet.module fun n r ↦
    Subtype.ext (hI (Ideal.mul_mem_mul r.property n.property))
  Module.compHom I ψ

/-- In the action of `A` on `I` that `ψ : A → R ⧸ I` gives, an element `a` acts as the
multiplication by each `r : R` that lifts `ψ a`. -/
theorem coe_moduleOfMulSelfLeBot_smul (ψ : A →+* R ⧸ I) (hI : I * I ≤ ⊥) {a : A} {r : R}
    (hr : Ideal.Quotient.mk I r = ψ a) (n : I) :
    letI := moduleOfMulSelfLeBot ψ hI
    ((a • n : I) : R) = r * n := by
  let _ := Module.IsTorsionBySet.module (R := R) (M := I) (I := I) fun n r ↦
    Subtype.ext (hI (Ideal.mul_mem_mul r.property n.property))
  let _ := moduleOfMulSelfLeBot ψ hI
  -- This is the definition of `Module.compHom`.
  have h : a • n = ψ a • n := rfl
  rw [h, ← hr, Module.IsTorsionBySet.mk_smul, Submodule.coe_smul, smul_eq_mul]

end Module

section Quotient

variable {A R : Type*} [Semiring A] [Algebra k A] [Ring R] [Algebra k R] {I : Ideal R}
  [I.IsTwoSided] [Module A I] {ψ : A →ₐ[k] R ⧸ I}
  (hψ : ∀ (a : A) (r : R) (n : I), Ideal.Quotient.mk I r = ψ a → ((a • n : I) : R) = r * n)

include hψ in
/-- If the action of `A` on the two-sided ideal `I` is given by lifts to `R` of the values of a
homomorphism `ψ : A → R ⧸ I`, then `I` has square zero, since the elements of `I` lift `ψ 0`. -/
theorem mul_self_le_bot_of_forall_smul_eq : I * I ≤ ⊥ :=
  Ideal.mul_le.2 fun r hr n hn ↦ by
    simpa using (hψ 0 r ⟨n, hn⟩ (by simpa [Ideal.Quotient.eq_zero_iff_mem] using hr)).symm

include hψ in
/-- If the action of `A` on the two-sided ideal `I` is given by lifts to `R` of the values of a
homomorphism `ψ : A → R ⧸ I` of `k`-algebras, then it is compatible with the action of `k`. -/
theorem isScalarTower_of_forall_smul_eq : IsScalarTower k A I :=
  .of_algebraMap_smul fun r n ↦ Subtype.ext <| by
    rw [hψ _ (algebraMap k R r) n (by simp), Submodule.coe_smul_of_tower, Algebra.smul_def]

end Quotient

section CommRing

variable {A R : Type*} [CommSemiring A] [Algebra k A] [CommRing R] [Algebra k R] {I : Ideal R}
  [Module A I] [IsScalarTower k A I] {M : Type*} [AddCommMonoid M] [Module k M] {ψ : A →ₐ[k] R ⧸ I}
  (hψ : ∀ (a : A) (r : R) (n : I), Ideal.Quotient.mk I r = ψ a → ((a • n : I) : R) = r * n)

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
    rw [← LinearMap.rTensor_comp_apply, AlgebraTensorModule.smul_eq_lsmul_rTensor]
    exact LinearMap.congr_fun (congrArg _ (LinearMap.ext hμ)) w
  rw [← hw', hw]
  clear hw hw'
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul a ξ =>
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ψ a)
    simp [tensorInclusion_tmul_tmul, ← hr, hμ, hψ a r n hr, mul_comm]

end CommRing

end Ideal
