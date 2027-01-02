/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# Braided tensor products and change of grading

Let `φ : G →+ H` be a homomorphism, `χ'` a bicharacter on `H` and `χ` its pullback to `G`. The
braided tensor product of two `G`-graded algebras for `χ` is isomorphic, by `a ⊗ b ↦ a ⊗ b`, to
their braided tensor product for `χ'`, where both algebras are graded by `H` through `φ`. Hence a
graded homomorphism to the first, such as a braided coproduct, gives one to the second. The
isomorphism is defined for two homomorphisms `φ` and `ψ`, one for each factor.

As an application, let `f : B → A` be an algebra homomorphism from a `G`-graded to an `H`-graded
algebra that maps homogeneous primitive generators of degrees `d i` to primitive elements of degrees
`φ (d i)`. Then `f` respects the braided coproducts for `χ` and `χ'`.

## Main definitions

* `TauCeti.BraidedTensorProduct.coarsenAlgEquiv`: the comparison isomorphism `a ⊗ b ↦ a ⊗ b`.
* `TauCeti.BraidedTensorProduct.coarsenHom`: a graded homomorphism to a braided tensor product,
  regraded through `φ`.

## Main results

* `TauCeti.BraidedTensorProduct.toTensorProduct_apply_eq_map_of_primitive`: homomorphisms that map
  primitive generators to primitive elements respect the braided coproducts.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti.BraidedTensorProduct

section Coarsen

variable {R G₁ G₂ H₁ H₂ A B : Type*} [CommSemiring R] [AddMonoid G₁] [AddMonoid G₂]
  [AddMonoid H₁] [AddMonoid H₂] [DecidableEq G₁] [DecidableEq G₂] [DecidableEq H₁] [DecidableEq H₂]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  (𝒜 : G₁ → Submodule R A) [GradedAlgebra 𝒜] (ℬ : G₂ → Submodule R B) [GradedAlgebra ℬ]
  {χ : AddChar G₂ (AddChar G₁ R)} {χ' : AddChar H₂ (AddChar H₁ R)} {φ : G₁ →+ H₁} {ψ : G₂ →+ H₂}
  (hχ : ∀ j i, χ j i = χ' (ψ j) (φ i))

include hχ in
/-- The linear isomorphism `a ⊗ b ↦ a ⊗ b` respects multiplication when `χ` is the pullback of `χ'`
along `φ` and `ψ`. -/
private theorem coarsenAlgEquiv_mul (x y : BraidedTensorProduct R 𝒜 ℬ χ) :
    ((ofLinearEquiv 𝒜 ℬ χ).symm.trans
        (ofLinearEquiv (coarsenGrading 𝒜 φ) (coarsenGrading ℬ ψ) χ')) (x * y) =
      ((ofLinearEquiv 𝒜 ℬ χ).symm.trans
          (ofLinearEquiv (coarsenGrading 𝒜 φ) (coarsenGrading ℬ ψ) χ')) x *
        ((ofLinearEquiv 𝒜 ℬ χ).symm.trans
          (ofLinearEquiv (coarsenGrading 𝒜 φ) (coarsenGrading ℬ ψ) χ')) y := by
  -- As for `equivGradedTensorProduct`, whose construction is followed here, the linear isomorphism
  -- agrees with the homomorphism given by the universal property of the braided tensor product.
  let f : BraidedTensorProduct R 𝒜 ℬ χ →ₐ[R]
      BraidedTensorProduct R (coarsenGrading 𝒜 φ) (coarsenGrading ℬ ψ) χ' :=
    lift 𝒜 ℬ χ (includeLeft _ _ χ') (includeRight _ _ χ') fun i j _ ha _ hb ↦ by
      rw [hχ, includeRight_mul_includeLeft_of_mem _ _ χ' (mem_coarsenGrading_of_mem φ ha)
        (mem_coarsenGrading_of_mem ψ hb)]
  have hf : ((ofLinearEquiv 𝒜 ℬ χ).symm.trans
      (ofLinearEquiv (coarsenGrading 𝒜 φ) (coarsenGrading ℬ ψ) χ')).toLinearMap =
        f.toLinearMap := by
    refine linearMap_ext fun a b ↦ ?_
    rw [AlgHom.toLinearMap_apply, lift_tmul, includeLeft_apply, includeRight_apply,
      tmul_one_mul_one_tmul]
    apply ext
    simp
  have h (z : BraidedTensorProduct R 𝒜 ℬ χ) := DFunLike.congr_fun hf z
  simp only [LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply] at h
  rw [h, h, h, map_mul]

/-- The isomorphism `a ⊗ b ↦ a ⊗ b` from the braided tensor product for the pullback of a
bicharacter along `φ` and `ψ` to the braided tensor product of the algebras regraded through `φ`
and `ψ`. -/
def coarsenAlgEquiv : BraidedTensorProduct R 𝒜 ℬ χ ≃ₐ[R]
    BraidedTensorProduct R (coarsenGrading 𝒜 φ) (coarsenGrading ℬ ψ) χ' :=
  AlgEquiv.ofLinearEquiv ((ofLinearEquiv 𝒜 ℬ χ).symm.trans (ofLinearEquiv _ _ χ'))
    (coarsenAlgEquiv_mul 𝒜 ℬ hχ)

/-- The comparison isomorphism is the identity on the underlying tensor product. -/
@[simp]
theorem toTensorProduct_coarsenAlgEquiv (x : BraidedTensorProduct R 𝒜 ℬ χ) :
    (coarsenAlgEquiv 𝒜 ℬ hχ x).toTensorProduct = x.toTensorProduct := by
  simp [coarsenAlgEquiv]

/-- The inverse of the comparison isomorphism is the identity on the underlying tensor product. -/
@[simp]
theorem toTensorProduct_coarsenAlgEquiv_symm
    (x : BraidedTensorProduct R (coarsenGrading 𝒜 φ) (coarsenGrading ℬ ψ) χ') :
    ((coarsenAlgEquiv 𝒜 ℬ hχ).symm x).toTensorProduct = x.toTensorProduct := by
  rw [← toTensorProduct_coarsenAlgEquiv 𝒜 ℬ hχ, AlgEquiv.apply_symm_apply]

@[simp]
theorem coarsenAlgEquiv_tmul (a : A) (b : B) : coarsenAlgEquiv 𝒜 ℬ hχ (tmul 𝒜 ℬ χ a b) =
    tmul (coarsenGrading 𝒜 φ) (coarsenGrading ℬ ψ) χ' a b := by
  apply ext
  simp

@[simp]
theorem coarsenAlgEquiv_symm_tmul (a : A) (b : B) :
    (coarsenAlgEquiv 𝒜 ℬ hχ).symm (tmul (coarsenGrading 𝒜 φ) (coarsenGrading ℬ ψ) χ' a b) =
      tmul 𝒜 ℬ χ a b := by
  rw [AlgEquiv.symm_apply_eq, coarsenAlgEquiv_tmul]

end Coarsen

section Grading

variable {R G H A B : Type*} [CommSemiring R] [AddMonoid G] [AddMonoid H]
  [DecidableEq G] [DecidableEq H] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  (𝒜 : G → Submodule R A) [GradedAlgebra 𝒜] (ℬ : G → Submodule R B) [GradedAlgebra ℬ]
  {χ : AddChar G (AddChar G R)} {χ' : AddChar H (AddChar H R)} {φ : G →+ H}
  (hχ : ∀ j i, χ j i = χ' (φ j) (φ i))

/-- The comparison isomorphism carries total degree `g` to total degree `φ g`. The grading monoids
need not be commutative. -/
theorem coarsenAlgEquiv_mem_grading {g : G} {x : BraidedTensorProduct R 𝒜 ℬ χ}
    (hx : x ∈ grading 𝒜 ℬ χ g) :
    coarsenAlgEquiv 𝒜 ℬ hχ x ∈ grading (coarsenGrading 𝒜 φ) (coarsenGrading ℬ φ) χ' (φ g) := by
  refine grading_induction hx (fun i j hij a ha b hb ↦ ?_) (by simp) fun y z hy hz ↦ ?_
  · rw [coarsenAlgEquiv_tmul, ← hij, map_add]
    exact tmul_mem_grading _ _ χ' (mem_coarsenGrading_of_mem φ ha) (mem_coarsenGrading_of_mem φ hb)
  · simpa only [map_add] using Submodule.add_mem _ hy hz

end Grading

section Hom

variable {R G H A B C : Type*} [CommSemiring R] [AddCommMonoid G] [AddCommMonoid H]
  [DecidableEq G] [DecidableEq H] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C]
  {𝒜 : G → Submodule R A} [GradedAlgebra 𝒜] {ℬ : G → Submodule R B} [GradedAlgebra ℬ]
  {𝒞 : G → Submodule R C} [GradedAlgebra 𝒞]
  {χ : AddChar G (AddChar G R)} {χ' : AddChar H (AddChar H R)} {φ : G →+ H}
  (hχ : ∀ j i, χ j i = χ' (φ j) (φ i))

/-- A graded homomorphism to a braided tensor product, regraded through `φ`. -/
def coarsenHom (Δ : 𝒞 →ₐᵍ[R] grading 𝒜 ℬ χ) :
    coarsenGrading 𝒞 φ →ₐᵍ[R] grading (coarsenGrading 𝒜 φ) (coarsenGrading ℬ φ) χ' where
  toAlgHom := (coarsenAlgEquiv 𝒜 ℬ hχ).toAlgHom.comp Δ.toAlgHom
  map_mem {k x} hx := by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply]
    refine coarsenGrading_induction hx (fun i hi y hy ↦ ?_) (by simp) fun y z hy hz ↦ ?_
    · rw [← hi]
      exact coarsenAlgEquiv_mem_grading 𝒜 ℬ hχ (Δ.map_mem hy)
    · simpa only [map_add] using Submodule.add_mem _ hy hz

@[simp]
theorem coarsenHom_apply (Δ : 𝒞 →ₐᵍ[R] grading 𝒜 ℬ χ) (c : C) :
    coarsenHom hχ Δ c = coarsenAlgEquiv 𝒜 ℬ hχ (Δ c) :=
  (rfl)

end Hom

section Primitive

variable {R G H I A B : Type*} [CommSemiring R] [AddMonoid G] [AddMonoid H] [DecidableEq G]
  [DecidableEq H] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {ℬ : G → Submodule R B} [GradedAlgebra ℬ] {𝒜 : H → Submodule R A} [GradedAlgebra 𝒜]
  {χ : AddChar G (AddChar G R)} {χ' : AddChar H (AddChar H R)} {φ : G →+ H}

/-- **A homomorphism that maps primitive generators to primitive elements respects the braided
coproducts.** Let `B` be graded by `G` and generated by elements `e i` of degrees `d i`, and let `A`
be graded by `H`. Let `χ` be the pullback of the bicharacter `χ'` along `φ : G →+ H`. Let `C` and
`Δ` be algebra homomorphisms from `B` and `A` to their braided tensor squares for `χ` and `χ'`.
Suppose that `f : B → A` maps `e i` to an element of degree `φ (d i)`, and that `e i` is primitive
for `C` and `f (e i)` for `Δ`. Then `Δ (f x) = (f ⊗ f) (C x)` in `A ⊗ A`. -/
theorem toTensorProduct_apply_eq_map_of_primitive (hχ : ∀ j i, χ j i = χ' (φ j) (φ i))
    {e : I → B} {d : I → G} (hgen : Algebra.adjoin R (Set.range e) = ⊤) (he : ∀ i, e i ∈ ℬ (d i))
    {C : B →ₐ[R] BraidedTensorProduct R ℬ ℬ χ}
    (hC : ∀ i, C (e i) = tmul ℬ ℬ χ (e i) 1 + tmul ℬ ℬ χ 1 (e i)) {f : B →ₐ[R] A}
    (hf : ∀ i, f (e i) ∈ 𝒜 (φ (d i))) {Δ : A →ₐ[R] BraidedTensorProduct R 𝒜 𝒜 χ'}
    (hΔ : ∀ i, Δ (f (e i)) = tmul 𝒜 𝒜 χ' (f (e i)) 1 + tmul 𝒜 𝒜 χ' 1 (f (e i))) (x : B) :
    (Δ (f x)).toTensorProduct =
      TensorProduct.map f.toLinearMap f.toLinearMap (C x).toTensorProduct := by
  -- `f` as a graded homomorphism, for `B` graded by `H`.
  let F : coarsenGrading ℬ φ →ₐᵍ[R] 𝒜 := GradedAlgHom.ofAdjoinRangeEqTop f hgen
    (deg := fun i ↦ φ (d i)) (fun i ↦ mem_coarsenGrading_of_mem φ (he i)) hf
  have hF (y : B) : F y = f y := congrFun (GradedAlgHom.coe_ofAdjoinRangeEqTop f _ _ hf) y
  have hF' : F.toAlgHom.toLinearMap = f.toLinearMap := LinearMap.ext fun y ↦ by
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom, hF]
  have h : Δ.comp f = ((map χ' F F).comp (coarsenAlgEquiv ℬ ℬ hχ).toAlgHom).comp C := by
    refine AlgHom.ext_of_adjoin_eq_top hgen ?_
    rintro _ ⟨i, rfl⟩
    simp [hΔ, hC, hF]
  have hx : Δ (f x) = map χ' F F (coarsenAlgEquiv ℬ ℬ hχ (C x)) := by
    simpa using DFunLike.congr_fun h x
  rw [hx, toTensorProduct_map, toTensorProduct_coarsenAlgEquiv, hF']

end Primitive

end TauCeti.BraidedTensorProduct
