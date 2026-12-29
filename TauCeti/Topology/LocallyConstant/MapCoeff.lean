/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Topology.LocallyConstant.Algebra

import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.Topology.LocallyConstant.Free

/-!
# Change of coefficients for homomorphisms into locally constant functions

Let `B` be an algebra, not necessarily commutative, over a commutative ring `A`, let `W` be an
abelian group and `X` a topological space. Composition with the structure map `A → B` is an
`A`-linear map `Hom_ℤ(W, C(X, A)) → Hom_ℤ(W, C(X, B))`, where `C(X, -)` denotes locally constant
functions.

If `W` is free and `B` is finitely presented as an `A`-module, this map exhibits
`Hom_ℤ(W, C(X, B))` as the extension of scalars of `Hom_ℤ(W, C(X, A))`: a basis of `W` identifies
the two sides with products of copies of `C(X, A)` and `C(X, B) = B ⊗[A] C(X, A)`, and tensoring
with a finitely presented module commutes with products.

## Main definitions and results

* `TauCeti.locallyConstantHomMapCoeff`: the change of coefficients
  `Hom_ℤ(W, C(X, A)) →ₗ[A] Hom_ℤ(W, C(X, B))`.
* `TauCeti.locallyConstantHomBaseChange`: the equivalence
  `B ⊗[A] Hom_ℤ(W, C(X, A)) ≃ₗ[B] Hom_ℤ(W, C(X, B))`.
* `TauCeti.locallyConstantHomLift`, `TauCeti.locallyConstantHomMapCoeff_ext`: an `A`-linear map
  from `Hom_ℤ(W, C(X, A))` to a `B`-module extends uniquely to a `B`-linear map on
  `Hom_ℤ(W, C(X, B))`.
-/

public section

open TensorProduct

namespace TauCeti

section MapCoeff

variable (A B : Type*) [CommSemiring A] [Semiring B] [Algebra A B]
  (W : Type*) [AddMonoid W] (X : Type*) [TopologicalSpace X]

/-- Postcomposition with the structure map of `B` sends additive monoid homomorphisms from
`W` to `LocallyConstant X A` to those from `W` to `LocallyConstant X B`, linearly over `A`. -/
def locallyConstantHomMapCoeff :
    (W →+ LocallyConstant X A) →ₗ[A] (W →+ LocallyConstant X B) where
  toFun μ := (LocallyConstant.mapₗ A (Algebra.linearMap A B)).toAddMonoidHom.comp μ
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable {W X} in
@[simp]
theorem locallyConstantHomMapCoeff_apply_apply_apply (μ : W →+ LocallyConstant X A) (w : W)
    (x : X) : locallyConstantHomMapCoeff A B W X μ w x = algebraMap A B (μ w x) := by
  simp [locallyConstantHomMapCoeff]

variable {W X} in
/-- The change of coefficients commutes with pullback along a continuous map. -/
theorem locallyConstantHomMapCoeff_comapAddMonoidHom_comp {Y : Type*} [TopologicalSpace Y]
    (g : C(Y, X)) (μ : W →+ LocallyConstant X A) :
    locallyConstantHomMapCoeff A B W Y ((LocallyConstant.comapAddMonoidHom g).comp μ) =
      (LocallyConstant.comapAddMonoidHom g).comp (locallyConstantHomMapCoeff A B W X μ) := by
  ext
  simp

end MapCoeff

section BaseChange

variable (A B : Type*) [CommRing A] [Ring B] [Algebra A B]
  (W : Type*) [AddCommGroup W] (X : Type*) [TopologicalSpace X]

variable [Module.FinitePresentation A B] [Module.Free ℤ W]

private theorem bijective_tensorSMul_comp_baseChange_mapCoeff :
    Function.Bijective (tensorSMul A B (W →+ LocallyConstant X B) ∘ₗ
      (locallyConstantHomMapCoeff A B W X).baseChange B) := by
  let b := Module.Free.chooseBasis ℤ W
  let I := Module.Free.ChooseBasisIndex ℤ W
  let eA : (W →+ LocallyConstant X A) ≃ₗ[A] (I → LocallyConstant X A) :=
    addMonoidHomLequivInt A ≪≫ₗ (b.constr A).symm
  let eB : (W →+ LocallyConstant X B) ≃ₗ[A] (I → LocallyConstant X B) :=
    addMonoidHomLequivInt A ≪≫ₗ (b.constr A).symm
  have heA (μ) (i : I) : eA μ i = μ (b i) := by simp [eA]
  have heB (μ) (i : I) : eB μ i = μ (b i) := by simp [eB]
  -- in coordinates, the map is the comparison of `B ⊗[A] -` with products
  have h (t : B ⊗[A] (W →+ LocallyConstant X A)) :
      eB ((tensorSMul A B (W →+ LocallyConstant X B) ∘ₗ
        (locallyConstantHomMapCoeff A B W X).baseChange B) t) =
        Pi.map (fun _ ↦ locallyConstantScalarRightHom A A B X)
          (piRightHom A A B (fun _ : I ↦ LocallyConstant X A) (eA.lTensor B t)) := by
    induction t using TensorProduct.inductionOn with
    | tmul c μ =>
      ext i x
      simp [heA, heB, Algebra.smul_def, Algebra.commutes]
    | add s t hs ht =>
      ext i x
      simpa using congrArg₂ (· + ·) (congrArg (fun f ↦ f i x) hs) (congrArg (fun f ↦ f i x) ht)
  rw [← eB.bijective.of_comp_iff']
  refine (congrArg Function.Bijective (funext h)).mpr ?_
  exact ((Function.Bijective.piMap fun _ ↦
    locallyConstantScalarRightHom_bijective_of_discreteQuotient A A B X fun Q ↦
      piScalarRightHom_bijective_of_finitePresentation A A B Q).comp
    (piRightHom_bijective_of_finitePresentation A)).comp (eA.lTensor B).bijective

/-- For a free abelian group `W`, a topological space `X` and an `A`-algebra `B` which is finitely
presented as an `A`-module, `Hom_ℤ(W, C(X, B))` is the extension of scalars of
`Hom_ℤ(W, C(X, A))`, by `b ⊗ μ ↦ b • μ`. -/
noncomputable def locallyConstantHomBaseChange :
    B ⊗[A] (W →+ LocallyConstant X A) ≃ₗ[B] (W →+ LocallyConstant X B) :=
  .ofBijective _ (bijective_tensorSMul_comp_baseChange_mapCoeff A B W X)

variable {W X}

@[simp]
theorem locallyConstantHomBaseChange_tmul (c : B) (μ : W →+ LocallyConstant X A) :
    locallyConstantHomBaseChange A B W X (c ⊗ₜ μ) =
      c • locallyConstantHomMapCoeff A B W X μ := by
  simp [locallyConstantHomBaseChange]

@[simp]
theorem locallyConstantHomBaseChange_symm_mapCoeff (μ : W →+ LocallyConstant X A) :
    (locallyConstantHomBaseChange A B W X).symm (locallyConstantHomMapCoeff A B W X μ) =
      1 ⊗ₜ μ := by
  simp [LinearEquiv.symm_apply_eq]

variable {B} {N : Type*} [AddCommMonoid N] [Module B N]

/-- Two `B`-linear maps out of `Hom_ℤ(W, C(X, B))` agree if they agree on the image of
`Hom_ℤ(W, C(X, A))`. -/
theorem locallyConstantHomMapCoeff_ext {f g : (W →+ LocallyConstant X B) →ₗ[B] N}
    (h : ∀ μ, f (locallyConstantHomMapCoeff A B W X μ) =
      g (locallyConstantHomMapCoeff A B W X μ)) : f = g :=
  (LinearMap.cancel_right (locallyConstantHomBaseChange A B W X).surjective).1 <|
    LinearMap.ext_one_tmul fun μ ↦ by simp [h]

variable [Module A N] [IsScalarTower A B N]

/-- The extension of an `A`-linear map from `Hom_ℤ(W, C(X, A))` to a `B`-module to a `B`-linear map
on `Hom_ℤ(W, C(X, B))`. -/
noncomputable def locallyConstantHomLift (φ : (W →+ LocallyConstant X A) →ₗ[A] N) :
    (W →+ LocallyConstant X B) →ₗ[B] N :=
  (tensorSMul A B N ∘ₗ φ.baseChange B) ∘ₗ (locallyConstantHomBaseChange A B W X).symm.toLinearMap

@[simp]
theorem locallyConstantHomLift_mapCoeff (φ : (W →+ LocallyConstant X A) →ₗ[A] N)
    (μ : W →+ LocallyConstant X A) :
    locallyConstantHomLift A φ (locallyConstantHomMapCoeff A B W X μ) = φ μ := by
  simp [locallyConstantHomLift]

end BaseChange

end TauCeti
