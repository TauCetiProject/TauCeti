/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Hopf

/-!
# The left braided adjoint action

Let `C : A → A ⊗_χ A` be a braided coproduct and `S : A → A` a linear map. The left braided
adjoint action of `u` on `x` is `m (id ⊗ S) (C u * (x ⊗ 1))`, where the product is taken in
`A ⊗_χ A`. If `C u = ∑ u₁ ⊗ u₂` with homogeneous `u₂` and `x` is homogeneous, this is
`∑ χ(|u₂|, |x|) u₁ x S(u₂)`. It is an action of the algebra `A` if `S 1 = 1`, if `S` preserves the
degrees, and if `S (x y) = χ(|x|, |y|) S y S x` on homogeneous elements.

## Main definitions and results

* `adjointAction`: the left braided adjoint action.
* `adjointAction_of_eq_sum`: its value for an expansion of the coproduct.
* `adjointAction_of_primitive`: a primitive element acts by the braided commutator.
* `adjointAction_one`, `adjointAction_mul`: the action of `1` and of a product.
* `adjointAction_mem_of_adjoin`: a submodule stable under the action of a set of generators is
  stable under the action.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti.BraidedTensorProduct

variable {R G A : Type*} [CommRing R] [AddCommMonoid G] [DecidableEq G] [Ring A] [Algebra R A]
  {𝒜 : G → Submodule R A} [GradedAlgebra 𝒜] {χ : AddChar G (AddChar G R)}
  (C : 𝒜 →ₐᵍ[R] grading 𝒜 𝒜 χ) (S : A →ₗ[R] A)

local notation "m" => TensorProduct.lift (LinearMap.mul R A)

/-- The left braided adjoint action: `u` sends `x` to `m (id ⊗ S) (C u * (x ⊗ 1))`. This is
`∑ χ(|u₂|, |x|) u₁ x S(u₂)` for homogeneous `x` and `C u = ∑ u₁ ⊗ u₂` with homogeneous `u₂`. -/
def adjointAction : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun u x ↦ m (S.lTensor A (C u * tmul 𝒜 𝒜 χ x 1).toTensorProduct))
    (fun u v x ↦ by simp [add_mul]) (fun c u x ↦ by simp)
    (fun u x y ↦ by simp [add_tmul, mul_add]) (fun c u x ↦ by simp)

theorem adjointAction_apply (u x : A) : adjointAction C S u x =
    m (S.lTensor A (C u * tmul 𝒜 𝒜 χ x 1).toTensorProduct) := (rfl)

/-- The adjoint action of `u` on a homogeneous element, for an expansion of `C u` in pure tensors
with homogeneous second factors. -/
theorem adjointAction_of_eq_sum {J : Type*} {u : A} {s : Finset J} {c : J → R} {a b : J → A}
    {d : J → G} (hu : C u = ∑ p ∈ s, c p • tmul 𝒜 𝒜 χ (a p) (b p)) (hb : ∀ p ∈ s, b p ∈ 𝒜 (d p))
    {g : G} {x : A} (hx : x ∈ 𝒜 g) :
    adjointAction C S u x = ∑ p ∈ s, (c p * χ (d p) g) • (a p * x * S (b p)) := by
  have h : C u * tmul 𝒜 𝒜 χ x 1 =
      ∑ p ∈ s, (c p * χ (d p) g) • tmul 𝒜 𝒜 χ (a p * x) (b p) := by
    rw [hu, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [smul_mul_assoc, tmul_mul_tmul_of_mem _ _ _ _ (hb p hp) hx, mul_one, smul_smul]
  rw [adjointAction_apply, h, ← ofLinearEquiv_symm_apply, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by simp

/-- If `S 1 = 1`, then a primitive element `u` of degree `h` with `S u = -u` acts on a homogeneous
element `x` by the braided commutator `u * x - χ(h, |x|) • (x * u)`. -/
theorem adjointAction_of_primitive {S : A →ₗ[R] A} (hS₁ : S 1 = 1) {u : A} {h : G} (hu : u ∈ 𝒜 h)
    (hC : C u = tmul 𝒜 𝒜 χ u 1 + tmul 𝒜 𝒜 χ 1 u) (hSu : S u = -u) {g : G} {x : A}
    (hx : x ∈ 𝒜 g) :
    adjointAction C S u x = u * x - χ h g • (x * u) := by
  rw [adjointAction_apply, hC, add_mul,
    tmul_mul_tmul_of_mem 𝒜 𝒜 χ _ (SetLike.one_mem_graded 𝒜) hx, tmul_mul_tmul_of_mem 𝒜 𝒜 χ _ hu hx]
  simp [hS₁, hSu, sub_eq_add_neg]

variable {S}

/-- If `S 1 = 1`, then `1` acts as the identity. -/
theorem adjointAction_one (hS₁ : S 1 = 1) (x : A) : adjointAction C S 1 x = x := by
  simp [adjointAction_apply, hS₁]

variable (hS : ∀ ⦃g h x y⦄, x ∈ 𝒜 g → y ∈ 𝒜 h → S (x * y) = χ g h • (S y * S x))
  (hdeg : ∀ ⦃g x⦄, x ∈ 𝒜 g → S x ∈ 𝒜 g)

include hS hdeg in
private theorem lift_mul_lTensor_mul_eq (z w : BraidedTensorProduct R 𝒜 𝒜 χ) :
    m (S.lTensor A (z * w).toTensorProduct) =
      m (S.lTensor A (z * tmul 𝒜 𝒜 χ (m (S.lTensor A w.toTensorProduct)) 1).toTensorProduct) := by
  induction w using BraidedTensorProduct.inductionOn with
  | add w w' hw hw' =>
    simp only [mul_add, toTensorProduct_add, map_add, add_tmul, hw, hw']
  | tmul x y =>
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add x x' hx hx' =>
      simp only [add_tmul, mul_add, toTensorProduct_add, map_add, hx, hx']
    | @homogeneous i x =>
      induction y using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add y y' hy hy' =>
        simp only [add_tmul, tmul_add, mul_add, toTensorProduct_add, map_add, hy, hy']
      | @homogeneous j y =>
        induction z using BraidedTensorProduct.inductionOn with
        | add z z' hz hz' => simp only [add_mul, toTensorProduct_add, map_add, hz, hz']
        | tmul a b =>
          induction b using DirectSum.Decomposition.inductionOn 𝒜 with
          | zero => simp
          | add b b' hb hb' => simp only [tmul_add, add_mul, toTensorProduct_add, map_add, hb, hb']
          | @homogeneous h b =>
            have hxy : m (S.lTensor A (tmul 𝒜 𝒜 χ (x : A) (y : A)).toTensorProduct) ∈
                𝒜 (i + j) := by
              simpa using SetLike.mul_mem_graded x.property (hdeg y.property)
            rw [tmul_mul_tmul_of_mem 𝒜 𝒜 χ _ b.property hxy,
              tmul_mul_tmul_of_mem 𝒜 𝒜 χ _ b.property x.property]
            simp [hS b.property y.property, AddChar.map_add_eq_mul, mul_assoc, smul_smul]

include hS hdeg in
/-- If `S` preserves the degrees and `S (x y) = χ(|x|, |y|) S y S x` on homogeneous elements, then
the adjoint action of a product is the composite of the actions. -/
theorem adjointAction_mul (u v x : A) :
    adjointAction C S (u * v) x = adjointAction C S u (adjointAction C S v x) := by
  rw [adjointAction_apply, map_mul, mul_assoc, lift_mul_lTensor_mul_eq hS hdeg,
    ← adjointAction_apply C S v, ← adjointAction_apply]

include hS hdeg in
/-- Let `S 1 = 1`, let `S` preserve the degrees and let `S (x y) = χ(|x|, |y|) S y S x` on
homogeneous elements. A submodule that is stable under the adjoint action of a set of generators of
the algebra is stable under the adjoint action of all elements. -/
theorem adjointAction_mem_of_adjoin (hS₁ : S 1 = 1) {E : Set A} (hE : Algebra.adjoin R E = ⊤)
    {N : Submodule R A} (h : ∀ e ∈ E, ∀ x ∈ N, adjointAction C S e x ∈ N) (u : A) {x : A}
    (hx : x ∈ N) : adjointAction C S u x ∈ N := by
  have hu : u ∈ Algebra.adjoin R E := hE ▸ Algebra.mem_top
  induction hu using Algebra.adjoin_induction generalizing x with
  | mem e he => exact h e he x hx
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, adjointAction_one C hS₁]
    exact N.smul_mem c hx
  | add u v _ _ hu hv =>
    rw [map_add, LinearMap.add_apply]
    exact N.add_mem (hu hx) (hv hx)
  | mul u v _ _ hu hv =>
    rw [adjointAction_mul C hS hdeg]
    exact hu (hv hx)

end TauCeti.BraidedTensorProduct
