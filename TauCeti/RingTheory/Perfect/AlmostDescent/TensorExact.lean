/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.MaximalIdealTensor
import TauCeti.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Tensor exactness with almost coefficients

Let `V` be a valuation domain whose maximal ideal `𝔪` is not finitely generated and lies in the
radical of every nonzero principal ideal. Let `M₁ → M₂ → P → 0` be an exact sequence of
`S`-modules, with `P` an `S`-algebra, whose first map stays injective after tensoring with an
algebra `D`. If `P ⊗ D` is reduced, the first map also stays injective after tensoring with
`D ⊗ (N ⊗ 𝔪)` for any `V`-module `N`. These are the almost coefficients of almost
descent for perfect algebras.

* `TauCeti.rTensor_tensor_maximalIdeal_injective_of_exact`: injectivity after tensoring with
  `D ⊗ (N ⊗ 𝔪)`.

## Provenance

Adapted from `New.Variety.rTensor_perfectAlmostCoeff_injective` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

open TensorProduct LinearMap IsLocalRing

namespace TauCeti

universe u

variable {V S D P N : Type*} {M₁ M₂ : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
  [CommRing S] [Algebra V S] [CommRing D] [Algebra S D] [Algebra V D] [IsScalarTower V S D]
  [CommRing P] [Algebra S P] [Algebra V P] [IsScalarTower V S P]
  [AddCommGroup M₁] [Module V M₁] [Module S M₁] [IsScalarTower V S M₁]
  [AddCommGroup M₂] [Module V M₂] [Module S M₂] [IsScalarTower V S M₂]
  [AddCommGroup N] [Module V N]

/-- Let `V` be a valuation domain whose maximal ideal `𝔪` is not finitely generated and lies in the
radical of every nonzero principal ideal, and `M₁ → M₂ → P → 0` an exact sequence of `S`-modules,
with `P` an `S`-algebra such that `P ⊗ D` is reduced. If `M₁ → M₂` stays injective after tensoring
with `D`, it stays injective after tensoring with `D ⊗ (N ⊗ 𝔪)`. -/
theorem rTensor_tensor_maximalIdeal_injective_of_exact [IsReduced (P ⊗[S] D)]
    (hfg : ¬ (maximalIdeal V).FG)
    (hrad : ∀ t : V, t ≠ 0 → maximalIdeal V ≤ (Ideal.span {t}).radical)
    {f : M₁ →ₗ[S] M₂} {g : M₂ →ₗ[S] P} (he : Function.Exact f g)
    (hg : Function.Surjective g) (hf : Function.Injective (f.rTensor D)) :
    Function.Injective (f.rTensor (D ⊗[V] (N ⊗[V] maximalIdeal V))) := by
  let J := maximalIdeal V
  have : Module.IsTorsionFree V (J ⊗[V] (P ⊗[S] D)) :=
    ValuationRing.isTorsionFree_maximalIdeal_tensorProduct_of_isReduced hfg hrad
  have : Module.Flat V (J ⊗[V] (P ⊗[S] D)) := inferInstance
  let fD := (f.rTensor D).restrictScalars V
  let gD := (g.rTensor D).restrictScalars V
  have hsurj : Function.Surjective (gD.lTensor J) :=
    LinearMap.lTensor_surjective J (LinearMap.rTensor_surjective D hg)
  have hinj : Function.Injective (fD.lTensor J) :=
    Module.Flat.lTensor_preserves_injective_linearMap fD hf
  have hexactD : Function.Exact fD gD := rTensor_exact D he hg
  have hexact : Function.Exact (fD.lTensor J) (gD.lTensor J) :=
    lTensor_exact J hexactD (LinearMap.rTensor_surjective D hg)
  have hN := LinearMap.lTensor_injective_of_exact_of_flat _ hsurj _ hinj hexact N
  let e (M : Type u) [AddCommGroup M] [Module V M] [Module S M] [IsScalarTower V S M] :
      (M ⊗[S] (D ⊗[V] (N ⊗[V] J))) ≃ₗ[V] (N ⊗[V] (J ⊗[V] (M ⊗[S] D))) :=
    ((AlgebraTensorModule.assoc V S S M D (N ⊗[V] J)).symm.restrictScalars V) ≪≫ₗ
      TensorProduct.comm V _ _ ≪≫ₗ TensorProduct.assoc V N J _
  have hcomm : (e M₂).toLinearMap ∘ₗ
      (f.rTensor (D ⊗[V] (N ⊗[V] J))).restrictScalars V =
      ((fD.lTensor J).lTensor N) ∘ₗ (e M₁).toLinearMap := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul m x =>
      induction x using TensorProduct.inductionOn with
      | tmul d y =>
        induction y using TensorProduct.inductionOn with
        | tmul n j => simp [e, fD]
        | add a b ha hb => simp only [tmul_add, _root_.map_add, ha, hb]
      | add a b ha hb => simp only [tmul_add, _root_.map_add, ha, hb]
    | add a b ha hb => simp only [_root_.map_add, ha, hb]
  intro x y hxy
  apply (e M₁).injective
  apply hN
  exact (LinearMap.congr_fun hcomm x).symm.trans
    ((congrArg (e M₂) hxy).trans (LinearMap.congr_fun hcomm y))

end TauCeti
