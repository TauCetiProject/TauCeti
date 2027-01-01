/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Complexification
public import TauCeti.Topology.Algebra.Module.ComplexSmulI

/-!
# Complex-linear maps into a complexification are real-linear maps

Let `W` be a complex topological vector space and `D` a real one. A continuous complex-linear map
`ℓ : W → ℂ ⊗[ℝ] D` is determined by its real part `Re ∘ ℓ : W → D`, and every continuous real-linear
map `r : W → D` is the real part of exactly one such `ℓ`, namely

`ℓ w = 1 ⊗ r w - i ⊗ r (i w)`.

This is the isomorphism `TauCeti.homRealPartEquiv` of real topological vector spaces from
`W →L[ℂ] ℂ ⊗[ℝ] D` to `W →L[ℝ] D`. For `D = ℝ` it is the classical correspondence between complex
functionals and their real parts (`StrongDual.extendRCLike`). It exchanges the complex structure
`ℓ ↦ i ℓ` with `r ↦ r ∘ i` (`TauCeti.homRealPartEquiv_smul_apply`).

## Main declarations

* `TauCeti.homRealPartEquiv`: taking real parts, as an isomorphism of topological vector spaces.
* `TauCeti.homRealPartEquiv_symm_apply_apply`: the formula for its inverse.

## References

* W. Rudin, *Functional Analysis*, second edition, McGraw-Hill, 1991, §3.1 (complex functionals and
  their real parts).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable {W D : Type*} [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]
  [TopologicalSpace W] [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]
  [TopologicalSpace (ℂ ⊗[ℝ] D)] [IsComplexificationTopology D]

variable [ContinuousSMul ℂ W] [IsTopologicalAddGroup D]

/-- The complex-linear map `w ↦ 1 ⊗ r w - i ⊗ r (i w)` with real part `r`. -/
private def homOfRealPart (r : W →L[ℝ] D) : W →L[ℂ] ℂ ⊗[ℝ] D :=
  (oneTmulCLM D ∘L r - ITmulCLM D ∘L r ∘L (Complex.smulIEquiv W : W →L[ℝ] W)).complexOfMapISmul
    fun w ↦ by
      simp [smul_smul, TensorProduct.smul_tmul', TensorProduct.tmul_neg, smul_sub,
        TensorProduct.neg_tmul]
      abel

private theorem homOfRealPart_apply (r : W →L[ℝ] D) (w : W) :
    homOfRealPart r w = 1 ⊗ₜ[ℝ] r w - Complex.I ⊗ₜ[ℝ] r (Complex.I • w) := by
  simp [homOfRealPart]

variable [ContinuousSMul ℝ D]

/-- **Complex-linear maps into a complexification are real-linear maps**: taking the real part
`Re ∘ ℓ` of `ℓ : W →L[ℂ] ℂ ⊗[ℝ] D` is an isomorphism of real topological vector spaces onto
`W →L[ℝ] D`. -/
def homRealPartEquiv : (W →L[ℂ] ℂ ⊗[ℝ] D) ≃L[ℝ] (W →L[ℝ] D) where
  toFun ℓ := realPartCLM D ∘L ℓ.restrictScalars ℝ
  invFun := homOfRealPart
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv ℓ := by
    ext w
    refine complexification_ext ?_ ?_ <;> simp [homOfRealPart_apply]
  right_inv r := by
    ext w
    simp [homOfRealPart_apply]
  continuous_toFun := ((realPartCLM D).postcomp W).continuous.comp
    (ContinuousLinearMap.continuous_restrictScalars ℝ)
  continuous_invFun := by
    refine (ContinuousLinearMap.isEmbedding_restrictScalars ℝ).continuous_iff.2 ?_
    refine (((oneTmulCLM D).postcomp W - (ITmulCLM D).postcomp W ∘L
      ContinuousLinearMap.precomp D (Complex.smulIEquiv W : W →L[ℝ] W)).continuous).congr
        fun r ↦ ?_
    ext w
    simp [homOfRealPart_apply]

/-- The isomorphism `homRealPartEquiv` takes the real part of the values. -/
@[simp]
theorem homRealPartEquiv_apply_apply (ℓ : W →L[ℂ] ℂ ⊗[ℝ] D) (w : W) :
    homRealPartEquiv ℓ w = realPart D (ℓ w) :=
  realPartCLM_apply _

/-- The complex-linear map with real part `r` is `w ↦ 1 ⊗ r w - i ⊗ r (i w)`. -/
theorem homRealPartEquiv_symm_apply_apply (r : W →L[ℝ] D) (w : W) :
    homRealPartEquiv.symm r w = 1 ⊗ₜ[ℝ] r w - Complex.I ⊗ₜ[ℝ] r (Complex.I • w) :=
  homOfRealPart_apply r w

/-- The complex-linear map with real part `r` has real part `r`. -/
@[simp]
theorem realPart_homRealPartEquiv_symm_apply (r : W →L[ℝ] D) (w : W) :
    realPart D (homRealPartEquiv.symm r w) = r w := by
  rw [← homRealPartEquiv_apply_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The complex-linear map with real part `r` has imaginary part `-r ∘ i`. -/
@[simp]
theorem imaginaryPart_homRealPartEquiv_symm_apply (r : W →L[ℝ] D) (w : W) :
    imaginaryPart D (homRealPartEquiv.symm r w) = -r (Complex.I • w) := by
  simp [homRealPartEquiv_symm_apply_apply]

/-- Multiplying a complex-linear map by a complex number `c` precomposes its real part with
multiplication by `c`. -/
theorem homRealPartEquiv_smul_apply (c : ℂ) (ℓ : W →L[ℂ] ℂ ⊗[ℝ] D) (w : W) :
    homRealPartEquiv (c • ℓ) w = homRealPartEquiv ℓ (c • w) := by
  rw [homRealPartEquiv_apply_apply, homRealPartEquiv_apply_apply, map_smul, smul_apply]

end TauCeti
