/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Line
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.SchurComplement

/-!
# Determinant lines of block operators and of their Schur complements

Let `M = (A B; C D) : E₁ × E₂ → F₁ × F₂` be a block operator whose upper left block
`A : E₁ ≃L F₁` is invertible, with Schur complement `S = D - C A⁻¹ B`. The kernel of `M` is the
kernel of `S`, through `x ↦ x₂` (`ContinuousLinearEquiv.kerCoprodProdCoprodEquiv`), and the
cokernel of `M` is the cokernel of `S`, through `[y] ↦ [y₂ - C A⁻¹ y₁]`
(`ContinuousLinearEquiv.cokerCoprodProdCoprodEquiv`). These induce the isomorphism of determinant
lines

`det M = det (ker M) ⊗ (det (coker M))^* ≃ det (ker S) ⊗ (det (coker S))^* = det S`

(`ContinuousLinearEquiv.detLineCoprodProdCoprodEquiv`). When `S`, hence `M`, is bijective, it
respects the trivializations given by bijectivity
(`ContinuousLinearEquiv.detLineEquivOfBijective_detLineCoprodProdCoprodEquiv`).

That this isomorphism carries continuous orientations of families of Schur complements to
continuous orientations of the block operators is proved in
`TauCeti.Analysis.Fredholm.DeterminantLine.SchurComplement`.

## Main definitions and results

* `ContinuousLinearEquiv.detLineCoprodProdCoprodEquiv`: `det M ≃ det S`, with its value
  `ContinuousLinearEquiv.detLineCoprodProdCoprodEquiv_tmul`.
* `ContinuousLinearEquiv.detLineEquivOfBijective_detLineCoprodProdCoprodEquiv`,
  `ContinuousLinearEquiv.detLineCoprodProdCoprodEquiv_detLineEquivOfBijective_symm_one`: for
  bijective `S` the isomorphism respects the trivializations given by bijectivity.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (determinant line bundles).
* F. Zhang (ed.), *The Schur Complement and Its Applications*, Numerical Methods and
  Algorithms 4, Springer, 2005, Chapter 1.
-/

public section

open Module TensorProduct

namespace ContinuousLinearEquiv

variable {R E₁ E₂ F₁ F₂ : Type*} [CommRing R]
  [TopologicalSpace E₁] [AddCommGroup E₁] [Module R E₁]
  [TopologicalSpace E₂] [AddCommGroup E₂] [Module R E₂]
  [TopologicalSpace F₁] [AddCommGroup F₁] [Module R F₁] [ContinuousAdd F₁]
  [TopologicalSpace F₂] [AddCommGroup F₂] [Module R F₂] [IsTopologicalAddGroup F₂]

variable (A : E₁ ≃L[R] F₁) (B : E₂ →L[R] F₁) (C : E₁ →L[R] F₂) (D : E₂ →L[R] F₂)

/-- The **determinant line of a block operator** `M = (A B; C D)` whose upper left block `A` is
invertible **is the determinant line of its Schur complement** `S = D - C A⁻¹ B`. The isomorphism
is induced by the identifications `ker M ≃ ker S`, `x ↦ x₂`, and `coker M ≃ coker S`,
`[y] ↦ [y₂ - C A⁻¹ y₁]`. -/
noncomputable def detLineCoprodProdCoprodEquiv :
    ((((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) : E₁ × E₂ →L[R] F₁ × F₂) :
        E₁ × E₂ →ₗ[R] F₁ × F₂).detLine ≃ₗ[R]
      ((A.schurComplement B C D : E₂ →L[R] F₂) : E₂ →ₗ[R] F₂).detLine :=
  LinearMap.detLineCongrKerCoker (A.kerCoprodProdCoprodEquiv B C D)
    (A.cokerCoprodProdCoprodEquiv B C D)

theorem detLineCoprodProdCoprodEquiv_def :
    A.detLineCoprodProdCoprodEquiv B C D = LinearMap.detLineCongrKerCoker
      (A.kerCoprodProdCoprodEquiv B C D) (A.cokerCoprodProdCoprodEquiv B C D) :=
  (rfl)

/-- `ContinuousLinearEquiv.detLineCoprodProdCoprodEquiv` on pure tensors: the kernel factor is
transported along `x ↦ x₂`, and the functional on the cokernel line along the inverse of
`[y] ↦ [y₂ - C A⁻¹ y₁]`. -/
theorem detLineCoprodProdCoprodEquiv_tmul
    (x : TauCeti.detLine R (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)).ker)
    (φ : Dual R (TauCeti.detLine R
      ((F₁ × F₂) ⧸ (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)).range))) :
    A.detLineCoprodProdCoprodEquiv B C D (x ⊗ₜ φ) =
      (A.kerCoprodProdCoprodEquiv B C D).detLineCongr x ⊗ₜ
        (φ ∘ₗ (A.cokerCoprodProdCoprodEquiv B C D).detLineCongr.symm.toLinearMap) :=
  LinearMap.detLineCongrKerCoker_tmul _ _ x φ

/-- **Bijective trivializations.** When the Schur complement `S`, and so the block operator `M`,
is bijective, the isomorphism `det M ≃ det S` commutes with the identifications of both
determinant lines with the scalars given by bijectivity. -/
theorem detLineEquivOfBijective_detLineCoprodProdCoprodEquiv [Nontrivial R]
    (hS : Function.Bijective (A.schurComplement B C D))
    (x : ((((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) : E₁ × E₂ →L[R] F₁ × F₂) :
      E₁ × E₂ →ₗ[R] F₁ × F₂).detLine) :
    LinearMap.detLineEquivOfBijective (f := ((A.schurComplement B C D : E₂ →L[R] F₂) :
        E₂ →ₗ[R] F₂)) hS (A.detLineCoprodProdCoprodEquiv B C D x) =
      LinearMap.detLineEquivOfBijective (f := ((((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) :
        E₁ × E₂ →L[R] F₁ × F₂) : E₁ × E₂ →ₗ[R] F₁ × F₂))
        ((A.bijective_coprod_prod_coprod_iff B C D).2 hS) x :=
  LinearMap.detLineEquivOfBijective_detLineCongrKerCoker _ hS _ _ x

/-- When the Schur complement `S`, and so the block operator `M`, is bijective, the isomorphism
`det M ≃ det S` sends the generator of `det M` given by bijectivity to that of `det S`. -/
theorem detLineCoprodProdCoprodEquiv_detLineEquivOfBijective_symm_one [Nontrivial R]
    (hS : Function.Bijective (A.schurComplement B C D)) :
    A.detLineCoprodProdCoprodEquiv B C D ((LinearMap.detLineEquivOfBijective
        (f := ((((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) : E₁ × E₂ →L[R] F₁ × F₂) :
          E₁ × E₂ →ₗ[R] F₁ × F₂)) ((A.bijective_coprod_prod_coprod_iff B C D).2 hS)).symm 1) =
      (LinearMap.detLineEquivOfBijective (f := ((A.schurComplement B C D : E₂ →L[R] F₂) :
        E₂ →ₗ[R] F₂)) hS).symm 1 := by
  rw [LinearEquiv.eq_symm_apply, detLineEquivOfBijective_detLineCoprodProdCoprodEquiv A B C D hS,
    LinearEquiv.apply_symm_apply]

end ContinuousLinearEquiv
