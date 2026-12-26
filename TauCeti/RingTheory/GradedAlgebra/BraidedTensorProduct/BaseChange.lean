/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.GradedAlgebra.BaseChange
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

import TauCeti.Algebra.GradedFunLike
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Base change of braided tensor products

Let `A` and `B` be graded algebras over a commutative semiring `R`, let `χ` be a bicharacter with
values in `R`, and let `S` be a commutative `R`-algebra. If `χ'` is the bicharacter with values in
`S` obtained from `χ`, then `S ⊗ (A ⊗_χ B)` is the braided tensor product of `S ⊗ A` and `S ⊗ B`
for `χ'`. Hence a graded homomorphism `C → A ⊗_χ B`, for instance a braided coproduct, has a base
change `S ⊗ C → (S ⊗ A) ⊗_χ' (S ⊗ B)`.

## Main definitions

* `TauCeti.BraidedTensorProduct.baseChangeEquiv`: the isomorphism of `S`-algebras
  `S ⊗ (A ⊗_χ B) ≃ (S ⊗ A) ⊗_χ' (S ⊗ B)`.
* `TauCeti.BraidedTensorProduct.baseChangeGraded` and
  `TauCeti.BraidedTensorProduct.baseChangeSymmGraded`: this isomorphism and its inverse as
  homomorphisms of graded algebras.
* `TauCeti.BraidedTensorProduct.baseChangeHom`: the base change of a graded homomorphism to a
  braided tensor product.

## Main results

* `TauCeti.BraidedTensorProduct.mapBigraded_comp_baseChangeEquiv` and
  `TauCeti.BraidedTensorProduct.mapGraded_comp_baseChangeGraded`: base change commutes with the
  functoriality of braided tensor products.
* `TauCeti.BraidedTensorProduct.baseChangeEquiv_mem_bigrading_iff` and
  `TauCeti.BraidedTensorProduct.baseChangeEquiv_mem_grading_iff`: the isomorphism identifies the
  homogeneous pieces of both sides.
* `TauCeti.BraidedTensorProduct.exists_baseChangeHom_eq_of_injective`: a graded homomorphism over an
  extension of the base ring descends when its values on generators do, if the braided tensor
  product embeds in its base change. `TauCeti.BraidedTensorProduct.exists_baseChangeHom_eq` is the
  case of a flat tensor product and an injective extension, and
  `TauCeti.BraidedTensorProduct.baseChangeHom_injective` gives uniqueness.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti

namespace BraidedTensorProduct

section Equiv

variable {R S G₁ G₂ A B : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddMonoid G₁] [AddMonoid G₂] [DecidableEq G₁] [DecidableEq G₂]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  (𝒜 : G₁ → Submodule R A) [GradedAlgebra 𝒜] (ℬ : G₂ → Submodule R B) [GradedAlgebra ℬ]
  {χ : AddChar G₂ (AddChar G₁ R)} {χ' : AddChar G₂ (AddChar G₁ S)}
  (hχ : ∀ j i, χ' j i = algebraMap R S (χ j i))

variable (χ χ') in
/-- The linear isomorphism underlying `baseChangeEquiv`. -/
private def baseChangeLinearEquiv :
    S ⊗[R] BraidedTensorProduct R 𝒜 ℬ χ ≃ₗ[S]
      BraidedTensorProduct S (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ' :=
  ((ofLinearEquiv 𝒜 ℬ χ).symm.baseChange R S _ _).trans
    ((TensorProduct.AlgebraTensorModule.distribBaseChange R S A B).trans
      (ofLinearEquiv (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ'))

omit [DecidableEq G₁] [DecidableEq G₂] [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
private theorem baseChangeLinearEquiv_tmul (s : S) (a : A) (b : B) :
    baseChangeLinearEquiv 𝒜 ℬ χ χ' (s ⊗ₜ tmul 𝒜 ℬ χ a b) = tmul _ _ χ' (s ⊗ₜ a) (1 ⊗ₜ b) := by
  simp [baseChangeLinearEquiv]

include hχ in
/-- The linear isomorphism `baseChangeLinearEquiv` is multiplicative. -/
private theorem baseChangeLinearEquiv_mul (x y : S ⊗[R] BraidedTensorProduct R 𝒜 ℬ χ) :
    baseChangeLinearEquiv 𝒜 ℬ χ χ' (x * y) =
      baseChangeLinearEquiv 𝒜 ℬ χ χ' x * baseChangeLinearEquiv 𝒜 ℬ χ χ' y := by
  let 𝒜' := fun i ↦ (𝒜 i).baseChange S
  let ℬ' := fun j ↦ (ℬ j).baseChange S
  -- the target, viewed as an algebra over `R`
  let : Algebra R (BraidedTensorProduct S 𝒜' ℬ' χ') :=
    Algebra.compHom _ (algebraMap R S)
  have : IsScalarTower R S (BraidedTensorProduct S 𝒜' ℬ' χ') :=
    .of_algebraMap_eq fun _ ↦ rfl
  -- the homomorphism given by the universal property of the braided tensor product
  let F : BraidedTensorProduct R 𝒜 ℬ χ →ₐ[R] BraidedTensorProduct S 𝒜' ℬ' χ' :=
    lift 𝒜 ℬ χ (((includeLeft 𝒜' ℬ' χ').restrictScalars R).comp Algebra.TensorProduct.includeRight)
      (((includeRight 𝒜' ℬ' χ').restrictScalars R).comp Algebra.TensorProduct.includeRight)
      fun i j a ha b hb ↦ by
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          Algebra.TensorProduct.includeRight_apply]
        rw [includeRight_mul_includeLeft_of_mem 𝒜' ℬ' χ'
          (Submodule.tmul_mem_baseChange_of_mem 1 ha) (Submodule.tmul_mem_baseChange_of_mem 1 hb),
          hχ, algebraMap_smul]
  -- the linear isomorphism is the scalar extension of `F`, hence multiplicative
  have hF : (baseChangeLinearEquiv 𝒜 ℬ χ χ').toLinearMap =
      (AlgHom.liftEquiv R S _ _ F).toLinearMap := by
    refine LinearMap.ext_one_tmul fun z ↦ ?_
    induction z using BraidedTensorProduct.inductionOn with
    | tmul a b => simp [F, 𝒜', ℬ', baseChangeLinearEquiv_tmul]
    | add z w hz hw => rw [TensorProduct.tmul_add, map_add, map_add, hz, hw]
  have hF_apply (z : S ⊗[R] BraidedTensorProduct R 𝒜 ℬ χ) :
      baseChangeLinearEquiv 𝒜 ℬ χ χ' z = AlgHom.liftEquiv R S _ _ F z := congr($hF z)
  rw [hF_apply, hF_apply, hF_apply, map_mul]

/-- Base change of braided tensor products: `S ⊗ (A ⊗_χ B) ≃ (S ⊗ A) ⊗_χ' (S ⊗ B)` for the
bicharacter `χ'` with values in `S` obtained from `χ`. On the underlying tensor products it is
Mathlib's `TensorProduct.AlgebraTensorModule.distribBaseChange`, and its counterpart for untwisted
tensor products is `TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv`. -/
def baseChangeEquiv :
    S ⊗[R] BraidedTensorProduct R 𝒜 ℬ χ ≃ₐ[S]
      BraidedTensorProduct S (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ' :=
  AlgEquiv.ofLinearEquiv (baseChangeLinearEquiv 𝒜 ℬ χ χ') (baseChangeLinearEquiv_mul 𝒜 ℬ hχ)

@[simp]
theorem baseChangeEquiv_tmul (s : S) (a : A) (b : B) :
    baseChangeEquiv 𝒜 ℬ hχ (s ⊗ₜ tmul 𝒜 ℬ χ a b) = tmul _ _ χ' (s ⊗ₜ a) (1 ⊗ₜ b) :=
  baseChangeLinearEquiv_tmul 𝒜 ℬ s a b

@[simp]
theorem baseChangeEquiv_symm_tmul (s t : S) (a : A) (b : B) :
    (baseChangeEquiv 𝒜 ℬ hχ).symm (tmul _ _ χ' (s ⊗ₜ a) (t ⊗ₜ b)) =
      (s * t) ⊗ₜ tmul 𝒜 ℬ χ a b := by
  simp [baseChangeEquiv, baseChangeLinearEquiv,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]

/-- On the underlying tensor products, `baseChangeEquiv` is the distributivity isomorphism. -/
@[simp]
theorem toTensorProduct_baseChangeEquiv_tmul (s : S) (z : BraidedTensorProduct R 𝒜 ℬ χ) :
    (baseChangeEquiv 𝒜 ℬ hχ (s ⊗ₜ z)).toTensorProduct =
      TensorProduct.AlgebraTensorModule.distribBaseChange R S A B (s ⊗ₜ z.toTensorProduct) := by
  induction z using BraidedTensorProduct.inductionOn with
  | tmul a b => simp
  | add z w hz hw =>
    rw [TensorProduct.tmul_add, map_add, toTensorProduct_add, hz, hw, toTensorProduct_add,
      TensorProduct.tmul_add, map_add]

/-- Base change commutes with the functoriality of braided tensor products: the isomorphisms
`baseChangeEquiv` are natural in both factors. -/
theorem mapBigraded_comp_baseChangeEquiv {A' B' : Type*} [Semiring A'] [Algebra R A'] [Semiring B']
    [Algebra R B'] {𝒜' : G₁ → Submodule R A'} [GradedAlgebra 𝒜'] {ℬ' : G₂ → Submodule R B'}
    [GradedAlgebra ℬ'] (f : 𝒜 →ₐᵍ[R] 𝒜') (g : ℬ →ₐᵍ[R] ℬ') :
    (mapBigraded χ' (f.baseChange S) (g.baseChange S)).toAlgHom.comp
        (baseChangeEquiv 𝒜 ℬ hχ).toAlgHom =
      (baseChangeEquiv 𝒜' ℬ' hχ).toAlgHom.comp ((mapBigraded χ f g).baseChange S).toAlgHom := by
  refine AlgHom.toLinearMap_injective (LinearMap.ext_one_tmul fun x ↦ ?_)
  induction x using BraidedTensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

/-- `baseChangeEquiv` sends `s ⊗ x` into the piece of bidegree `p` if `x` has bidegree `p`. -/
theorem baseChangeEquiv_mem_bigrading {p : G₁ × G₂} {x : BraidedTensorProduct R 𝒜 ℬ χ}
    (hx : x ∈ bigrading 𝒜 ℬ χ p) (s : S) :
    baseChangeEquiv 𝒜 ℬ hχ (s ⊗ₜ x) ∈
      bigrading (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ' p := by
  refine bigrading_induction hx (fun a ha b hb ↦ ?_) (by simp) fun y z hy hz ↦ ?_
  · rw [baseChangeEquiv_tmul]
    exact tmul_mem_bigrading _ _ χ' (Submodule.tmul_mem_baseChange_of_mem s ha)
      (Submodule.tmul_mem_baseChange_of_mem 1 hb)
  · rw [TensorProduct.tmul_add, map_add]
    exact add_mem hy hz

/-- `baseChangeEquiv` identifies the base change of the piece of bidegree `p` with the piece of
bidegree `p` of the target. -/
@[simp]
theorem baseChangeEquiv_mem_bigrading_iff {p : G₁ × G₂}
    {z : S ⊗[R] BraidedTensorProduct R 𝒜 ℬ χ} :
    baseChangeEquiv 𝒜 ℬ hχ z ∈
        bigrading (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ' p ↔
      z ∈ (bigrading 𝒜 ℬ χ p).baseChange S :=
  Graded.map_mem_iff_of_injective_of_map_mem (fun p ↦ (bigrading 𝒜 ℬ χ p).baseChange S) _
    (baseChangeEquiv 𝒜 ℬ hχ) (baseChangeEquiv 𝒜 ℬ hχ).injective fun _ _ hz ↦
      (baseChangeEquiv 𝒜 ℬ hχ).toLinearMap.map_mem_of_mem_baseChange
        (fun _ hx ↦ baseChangeEquiv_mem_bigrading 𝒜 ℬ hχ hx 1) hz

end Equiv

section Grading

variable {R S G A B : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddMonoid G] [DecidableEq G] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {𝒜 : G → Submodule R A} [GradedAlgebra 𝒜] {ℬ : G → Submodule R B} [GradedAlgebra ℬ]
  {χ : AddChar G (AddChar G R)} {χ' : AddChar G (AddChar G S)}
  (hχ : ∀ j i, χ' j i = algebraMap R S (χ j i))

/-- `baseChangeEquiv` sends `s ⊗ x` into the piece of total degree `k` if `x` has total degree
`k`. -/
theorem baseChangeEquiv_mem_grading {k : G} {x : BraidedTensorProduct R 𝒜 ℬ χ}
    (hx : x ∈ grading 𝒜 ℬ χ k) (s : S) :
    baseChangeEquiv 𝒜 ℬ hχ (s ⊗ₜ x) ∈
      grading (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ' k := by
  rw [grading_eq_coarsenGrading] at hx ⊢
  refine coarsenGrading_induction hx (fun p hp y hy ↦ ?_) (by simp) fun y z hy hz ↦ ?_
  · exact hp ▸ mem_coarsenGrading_of_mem _ (baseChangeEquiv_mem_bigrading 𝒜 ℬ hχ hy s)
  · rw [TensorProduct.tmul_add, map_add]
    exact add_mem hy hz

/-- `baseChangeEquiv` identifies the base change of the piece of total degree `k` with the piece of
total degree `k` of the target. -/
@[simp]
theorem baseChangeEquiv_mem_grading_iff {k : G} {z : S ⊗[R] BraidedTensorProduct R 𝒜 ℬ χ} :
    baseChangeEquiv 𝒜 ℬ hχ z ∈
        grading (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ' k ↔
      z ∈ (grading 𝒜 ℬ χ k).baseChange S :=
  Graded.map_mem_iff_of_injective_of_map_mem (fun k ↦ (grading 𝒜 ℬ χ k).baseChange S) _
    (baseChangeEquiv 𝒜 ℬ hχ) (baseChangeEquiv 𝒜 ℬ hχ).injective fun _ _ hz ↦
      (baseChangeEquiv 𝒜 ℬ hχ).toLinearMap.map_mem_of_mem_baseChange
        (fun _ hx ↦ baseChangeEquiv_mem_grading hχ hx 1) hz

end Grading

section Hom

variable {R S G A B C : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid G] [DecidableEq G] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C]
  {𝒜 : G → Submodule R A} [GradedAlgebra 𝒜] {ℬ : G → Submodule R B} [GradedAlgebra ℬ]
  {𝒞 : G → Submodule R C} [GradedAlgebra 𝒞]
  {χ : AddChar G (AddChar G R)} {χ' : AddChar G (AddChar G S)}
  (hχ : ∀ j i, χ' j i = algebraMap R S (χ j i))

variable (𝒜 ℬ) in
/-- `baseChangeEquiv` as a homomorphism of graded algebras, for the total gradings. -/
def baseChangeGraded :
    (fun k ↦ (grading 𝒜 ℬ χ k).baseChange S) →ₐᵍ[S]
      grading (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ' where
  toAlgHom := (baseChangeEquiv 𝒜 ℬ hχ).toAlgHom
  map_mem hz := (baseChangeEquiv_mem_grading_iff hχ).mpr hz

variable (𝒜 ℬ) in
/-- The inverse of `baseChangeEquiv` as a homomorphism of graded algebras, for the total
gradings. -/
def baseChangeSymmGraded :
    grading (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ' →ₐᵍ[S]
      fun k ↦ (grading 𝒜 ℬ χ k).baseChange S where
  toAlgHom := (baseChangeEquiv 𝒜 ℬ hχ).symm.toAlgHom
  map_mem {_ z} hz := (baseChangeEquiv_mem_grading_iff hχ).mp <|
    ((baseChangeEquiv 𝒜 ℬ hχ).apply_symm_apply z).symm ▸ hz

@[simp]
theorem baseChangeGraded_apply (z : S ⊗[R] BraidedTensorProduct R 𝒜 ℬ χ) :
    baseChangeGraded 𝒜 ℬ hχ z = baseChangeEquiv 𝒜 ℬ hχ z := (rfl)

@[simp]
theorem baseChangeSymmGraded_apply
    (z : BraidedTensorProduct S (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ') :
    baseChangeSymmGraded 𝒜 ℬ hχ z = (baseChangeEquiv 𝒜 ℬ hχ).symm z := (rfl)

@[simp]
theorem baseChangeGraded_toAlgHom :
    (baseChangeGraded 𝒜 ℬ hχ).toAlgHom = (baseChangeEquiv 𝒜 ℬ hχ).toAlgHom := (rfl)

@[simp]
theorem baseChangeSymmGraded_toAlgHom :
    (baseChangeSymmGraded 𝒜 ℬ hχ).toAlgHom = (baseChangeEquiv 𝒜 ℬ hχ).symm.toAlgHom := (rfl)

@[simp]
theorem baseChangeGraded_comp_baseChangeSymmGraded :
    (baseChangeGraded 𝒜 ℬ hχ).comp (baseChangeSymmGraded 𝒜 ℬ hχ) = .id S _ :=
  GradedAlgHom.ext fun z ↦ by simp

@[simp]
theorem baseChangeSymmGraded_comp_baseChangeGraded :
    (baseChangeSymmGraded 𝒜 ℬ hχ).comp (baseChangeGraded 𝒜 ℬ hχ) = .id S _ :=
  GradedAlgHom.ext fun z ↦ by simp

/-- `mapBigraded_comp_baseChangeEquiv` for the total gradings, as an equality of homomorphisms of
graded algebras. -/
theorem mapGraded_comp_baseChangeGraded {A' B' : Type*} [Semiring A'] [Algebra R A']
    [Semiring B'] [Algebra R B'] {𝒜' : G → Submodule R A'} [GradedAlgebra 𝒜']
    {ℬ' : G → Submodule R B'} [GradedAlgebra ℬ'] (f : 𝒜 →ₐᵍ[R] 𝒜') (g : ℬ →ₐᵍ[R] ℬ') :
    (mapGraded χ' (f.baseChange S) (g.baseChange S)).comp (baseChangeGraded 𝒜 ℬ hχ) =
      (baseChangeGraded 𝒜' ℬ' hχ).comp ((mapGraded χ f g).baseChange S) :=
  GradedAlgHom.coe_toAlgHom_injective <| by
    simpa [GradedAlgHom.comp_toAlgHom] using mapBigraded_comp_baseChangeEquiv 𝒜 ℬ hχ f g

/-- The base change `S ⊗ C → (S ⊗ A) ⊗_χ' (S ⊗ B)` of a graded homomorphism `C → A ⊗_χ B`, for the
bicharacter `χ'` with values in `S` obtained from `χ`. -/
def baseChangeHom (Δ : 𝒞 →ₐᵍ[R] grading 𝒜 ℬ χ) :
    (fun i ↦ (𝒞 i).baseChange S) →ₐᵍ[S]
      grading (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ' :=
  (baseChangeGraded 𝒜 ℬ hχ).comp (Δ.baseChange S)

theorem baseChangeHom_def (Δ : 𝒞 →ₐᵍ[R] grading 𝒜 ℬ χ) :
    baseChangeHom hχ Δ = (baseChangeGraded 𝒜 ℬ hχ).comp (Δ.baseChange S) := (rfl)

@[simp]
theorem baseChangeHom_toAlgHom (Δ : 𝒞 →ₐᵍ[R] grading 𝒜 ℬ χ) :
    (baseChangeHom hχ Δ).toAlgHom = (baseChangeEquiv 𝒜 ℬ hχ).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id S S) Δ.toAlgHom) := by
  rw [baseChangeHom, GradedAlgHom.comp_toAlgHom, baseChangeGraded_toAlgHom,
    GradedAlgHom.baseChange_toAlgHom]

@[simp]
theorem baseChangeHom_tmul (Δ : 𝒞 →ₐᵍ[R] grading 𝒜 ℬ χ) (s : S) (c : C) :
    baseChangeHom hχ Δ (s ⊗ₜ c) = baseChangeEquiv 𝒜 ℬ hχ (s ⊗ₜ Δ c) := by
  rw [baseChangeHom, GradedAlgHom.comp_apply, GradedAlgHom.baseChange_tmul,
    baseChangeGraded_apply]

/-- If `A ⊗_χ B → S ⊗ (A ⊗_χ B)` is injective, then a graded homomorphism `C → A ⊗_χ B` is
determined by its base change to `S`. -/
theorem baseChangeHom_injective
    (hinj : Function.Injective (Algebra.TensorProduct.includeRight :
      BraidedTensorProduct R 𝒜 ℬ χ →ₐ[R] S ⊗[R] BraidedTensorProduct R 𝒜 ℬ χ)) :
    Function.Injective (baseChangeHom (𝒞 := 𝒞) (𝒜 := 𝒜) (ℬ := ℬ) hχ) := fun _ _ h ↦
  GradedAlgHom.baseChange_injective hinj <|
    (GradedAlgHom.cancel_left (f := baseChangeGraded 𝒜 ℬ hχ)
      (baseChangeEquiv 𝒜 ℬ hχ).injective).mp h

/-- **Descent of a coproduct.** Let `χ'` be the bicharacter with values in `S` obtained from `χ`.
Suppose that `A ⊗_χ B → S ⊗ (A ⊗_χ B)` is injective, and let `Δ` be a graded homomorphism
`S ⊗ C → (S ⊗ A) ⊗_χ' (S ⊗ B)`. If `C` is generated as an algebra by elements `x i` such that
`Δ (1 ⊗ x i)` is the image of `1 ⊗ y i` under `baseChangeEquiv`, for elements `y i` of `A ⊗_χ B`,
then `Δ` is the base change of a graded homomorphism `C → A ⊗_χ B`, which sends `x i` to `y i`. The
`x i` need not be homogeneous. The homomorphism is unique by `baseChangeHom_injective`. -/
theorem exists_baseChangeHom_eq_of_injective
    (hinj : Function.Injective (Algebra.TensorProduct.includeRight :
      BraidedTensorProduct R 𝒜 ℬ χ →ₐ[R] S ⊗[R] BraidedTensorProduct R 𝒜 ℬ χ))
    (Δ : (fun i ↦ (𝒞 i).baseChange S) →ₐᵍ[S]
      grading (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ')
    {κ : Type*} {x : κ → C} (hx : Algebra.adjoin R (Set.range x) = ⊤)
    {y : κ → BraidedTensorProduct R 𝒜 ℬ χ}
    (h : ∀ i, Δ (1 ⊗ₜ x i) = baseChangeEquiv 𝒜 ℬ hχ (1 ⊗ₜ y i)) :
    ∃ Δ₀ : 𝒞 →ₐᵍ[R] grading 𝒜 ℬ χ, baseChangeHom hχ Δ₀ = Δ ∧ ∀ i, Δ₀ (x i) = y i := by
  -- descend the composite of `Δ` with the inverse of `baseChangeEquiv`
  obtain ⟨Δ₀, hΔ₀, hy⟩ := GradedAlgHom.exists_baseChange_eq_of_injective hinj
    ((baseChangeSymmGraded 𝒜 ℬ hχ).comp Δ) hx (y := y) fun i ↦ by
      rw [GradedAlgHom.comp_apply, h, baseChangeSymmGraded_apply, AlgEquiv.symm_apply_apply]
  refine ⟨Δ₀, ?_, hy⟩
  rw [baseChangeHom, hΔ₀, ← GradedAlgHom.comp_assoc, baseChangeGraded_comp_baseChangeSymmGraded,
    GradedAlgHom.id_comp]

/-- `exists_baseChangeHom_eq_of_injective` when `R → S` is injective and `A ⊗ B` is flat over
`R`. -/
theorem exists_baseChangeHom_eq (hinj : Function.Injective (algebraMap R S))
    [Module.Flat R (A ⊗[R] B)]
    (Δ : (fun i ↦ (𝒞 i).baseChange S) →ₐᵍ[S]
      grading (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ')
    {κ : Type*} {x : κ → C} (hx : Algebra.adjoin R (Set.range x) = ⊤)
    {y : κ → BraidedTensorProduct R 𝒜 ℬ χ}
    (h : ∀ i, Δ (1 ⊗ₜ x i) = baseChangeEquiv 𝒜 ℬ hχ (1 ⊗ₜ y i)) :
    ∃ Δ₀ : 𝒞 →ₐᵍ[R] grading 𝒜 ℬ χ, baseChangeHom hχ Δ₀ = Δ ∧ ∀ i, Δ₀ (x i) = y i :=
  have : Module.Flat R (BraidedTensorProduct R 𝒜 ℬ χ) :=
    Module.Flat.of_linearEquiv (ofLinearEquiv 𝒜 ℬ χ).symm
  exists_baseChangeHom_eq_of_injective hχ (Algebra.TensorProduct.includeRight_injective hinj)
    Δ hx h

end Hom

end BraidedTensorProduct

end TauCeti
