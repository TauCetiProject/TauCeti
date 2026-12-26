/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

import TauCeti.LinearAlgebra.End.Adjoin
import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Antimultiplicative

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
* `adjointAction_apply_one`, `adjointAction_apply_one_eq_smul_one`: the action on `1`.
* `adjointAction_mem`: the action adds degrees.
* `adjointAction_mem_of_adjoin_eq_top`: a submodule stable under the action of a set of generators
  is stable under the action.

## References

* N. Andruskiewitsch and H.-J. Schneider, *Pointed Hopf algebras*, arXiv:math/0110136, §1.5, for
  the braided adjoint representation `ad_c` of a braided Hopf algebra and its value at a primitive
  element. The braiding here is `x ⊗ y ↦ χ(|x|, |y|) y ⊗ x`.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti.BraidedTensorProduct

section Semiring

variable {R G A : Type*} [CommSemiring R] [AddCommMonoid G] [DecidableEq G] [Semiring A]
  [Algebra R A] {𝒜 : G → Submodule R A} [GradedAlgebra 𝒜] {χ : AddChar G (AddChar G R)}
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

/-- The adjoint action on `1`: `u` sends `1` to `m (id ⊗ S) (C u)`. -/
@[simp]
theorem adjointAction_apply_one (u : A) :
    adjointAction C S u 1 = m (S.lTensor A (C u).toTensorProduct) := by
  rw [adjointAction_apply, ← one_def, mul_one]

/-- If the right antipode identity `m (id ⊗ S) (C u) = ε u` holds at `u`, then `u` sends `1` to
`ε u`. -/
theorem adjointAction_apply_one_eq_smul_one {ε : A → R} {u : A}
    (h : m (S.lTensor A (C u).toTensorProduct) = ε u • (1 : A)) :
    adjointAction C S u 1 = ε u • (1 : A) := by
  rw [adjointAction_apply_one, h]

variable {S}

/-- If `S 1 = 1`, then `1` acts as the identity. -/
@[simp]
theorem adjointAction_one (hS₁ : S 1 = 1) (x : A) : adjointAction C S 1 x = x := by
  simp [adjointAction_apply, hS₁]

variable (hS : ∀ ⦃g h x y⦄, x ∈ 𝒜 g → y ∈ 𝒜 h → S (x * y) = χ g h • (S y * S x))
  (hdeg : ∀ ⦃g x⦄, x ∈ 𝒜 g → S x ∈ 𝒜 g)

include hdeg in
/-- If `S` preserves the degrees, then an element of degree `g` sends degree `h` to degree
`g + h`. -/
theorem adjointAction_mem {g h : G} {u x : A} (hu : u ∈ 𝒜 g) (hx : x ∈ 𝒜 h) :
    adjointAction C S u x ∈ 𝒜 (g + h) := by
  have hx₁ : tmul 𝒜 𝒜 χ x 1 ∈ grading 𝒜 𝒜 χ h := by
    simpa using tmul_mem_grading 𝒜 𝒜 χ hx (SetLike.one_mem_graded 𝒜)
  rw [adjointAction_apply]
  exact lift_mul_lTensor_mem hdeg (SetLike.mul_mem_graded (C.map_mem hu) hx₁)

include hS hdeg in
private theorem lift_mul_lTensor_mul_eq (z w : BraidedTensorProduct R 𝒜 𝒜 χ) :
    m (S.lTensor A (z * w).toTensorProduct) =
      m (S.lTensor A (z * tmul 𝒜 𝒜 χ (m (S.lTensor A w.toTensorProduct)) 1).toTensorProduct) := by
  induction w using DirectSum.Decomposition.inductionOn (grading 𝒜 𝒜 χ) with
  | zero => simp
  | add w w' hw hw' => simp only [mul_add, toTensorProduct_add, map_add, add_tmul, hw, hw']
  | @homogeneous g w =>
    induction z using BraidedTensorProduct.inductionOn with
    | add z z' hz hz' => simp only [add_mul, toTensorProduct_add, map_add, hz, hz']
    | tmul a b =>
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add b b' hb hb' => simp only [tmul_add, add_mul, toTensorProduct_add, map_add, hb, hb']
      | @homogeneous h b =>
        rw [lift_mul_lTensor_tmul_mul_of_mem hS w.property a b.property,
          tmul_mul_tmul_of_mem 𝒜 𝒜 χ _ b.property (lift_mul_lTensor_mem hdeg w.property)]
        simp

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
theorem adjointAction_mem_of_adjoin_eq_top (hS₁ : S 1 = 1) {E : Set A}
    (hE : Algebra.adjoin R E = ⊤) {N : Submodule R A}
    (h : ∀ e ∈ E, ∀ x ∈ N, adjointAction C S e x ∈ N) (u : A) {x : A} (hx : x ∈ N) :
    adjointAction C S u x ∈ N := by
  let ρ : A →ₐ[R] Module.End R A := AlgHom.ofLinearMap (adjointAction C S)
    (LinearMap.ext (adjointAction_one C hS₁))
    fun u v ↦ LinearMap.ext (adjointAction_mul C hS hdeg u v)
  have hρ (u : A) : ρ u = adjointAction C S u := AlgHom.ofLinearMap_apply ..
  have hu : ρ u ∈ Algebra.adjoin R (ρ '' E) := by
    rw [← AlgHom.map_adjoin, hE]
    exact Subalgebra.mem_map.2 ⟨u, Algebra.mem_top, rfl⟩
  rw [← hρ]
  refine (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1
    (mem_invtSubmodule_of_mem_adjoin ?_ hu) x hx
  rintro _ ⟨e, he, rfl⟩
  exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun x hx ↦ hρ e ▸ h e he x hx

end Semiring

section Ring

variable {R G A : Type*} [CommSemiring R] [AddCommMonoid G] [DecidableEq G] [Ring A] [Algebra R A]
  {𝒜 : G → Submodule R A} [GradedAlgebra 𝒜] {χ : AddChar G (AddChar G R)}
  (C : 𝒜 →ₐᵍ[R] grading 𝒜 𝒜 χ)

/-- If `S 1 = 1`, then a primitive element `u` of degree `h` with `S u = -u` acts on a homogeneous
element `x` by the braided commutator `u * x - χ(h, |x|) • (x * u)`. -/
theorem adjointAction_of_primitive {S : A →ₗ[R] A} (hS₁ : S 1 = 1) {u : A} {h : G} (hu : u ∈ 𝒜 h)
    (hC : C u = tmul 𝒜 𝒜 χ u 1 + tmul 𝒜 𝒜 χ 1 u) (hSu : S u = -u) {g : G} {x : A}
    (hx : x ∈ 𝒜 g) :
    adjointAction C S u x = u * x - χ h g • (x * u) := by
  rw [adjointAction_apply, hC, add_mul,
    tmul_mul_tmul_of_mem 𝒜 𝒜 χ _ (SetLike.one_mem_graded 𝒜) hx, tmul_mul_tmul_of_mem 𝒜 𝒜 χ _ hu hx]
  simp [hS₁, hSu, sub_eq_add_neg]

end Ring

end TauCeti.BraidedTensorProduct
