/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorComplexification
public import TauCeti.Topology.VectorBundle.Complexification
public import TauCeti.Topology.VectorBundle.Riemannian.DirectSum

/-!
# The Hermitian metric on the complexification of a real vector bundle

Let `E → B` be a real vector bundle with fibre inner products whose norm is continuous on the total
space (`TauCeti.ContinuousFiberNorm`). The fibres `ℂ ⊗[ℝ] E x` of its complexification
(`TauCeti.Topology.VectorBundle.Complexification`) carry the Hermitian inner product
`TensorProduct.complexInnerProductSpace` with `‖s + i t‖² = ‖s‖² + ‖t‖²`. This file shows that the
norm is continuous on the total space, so the complexification is a Hermitian vector bundle, and
identifies

* the real bundle underlying `ℂ ⊗ E` with the orthogonal sum `E ⊕ E`, by the real and imaginary
  parts;
* the complexification of `E₁ ⊕ E₂` with the orthogonal sum of the complexifications.

The corresponding smooth metric is `Bundle.ContMDiffRiemannianMetric.complexification`.

## Main definitions

* `TauCeti.complexificationIsometryHermitianSum`: the real-linear isometries
  `ℂ ⊗ Eₓ ≃ Eₓ ⊕ Eₓ`, `s + i t ↦ (s, t)`.
* `TauCeti.complexificationHermitianSumEquiv`: the complex linear equivalences
  `ℂ ⊗ (E₁ ⊕ E₂)ₓ ≃ (ℂ ⊗ E₁)ₓ ⊕ (ℂ ⊗ E₂)ₓ`.

## Main results

* `TauCeti.instContinuousFiberNormComplexification`: the fibre norm of `ℂ ⊗ E` is continuous.
* `TauCeti.continuous_totalSpaceMk_complexificationIsometryHermitianSum`,
  `TauCeti.continuous_totalSpaceMk_complexificationHermitianSumEquiv`: the equivalences above are
  continuous on total spaces.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §15 (the complexification of a real vector bundle).
-/

public section

noncomputable section

open Bundle
open scoped TensorProduct InnerProductSpace

namespace TauCeti

attribute [local instance] TensorProduct.complexInnerProductSpace

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The Hermitian metric of the complexification is continuous.** If the fibre norm of `E` is
continuous on the total space, then so is the norm `‖s + i t‖ = √(‖s‖² + ‖t‖²)` on the fibres of
`ℂ ⊗ E`. -/
instance instContinuousFiberNormComplexification [ContinuousFiberNorm F E] :
    ContinuousFiberNorm (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x where
  continuous_norm := by
    have h := continuous_complexification_totalSpace_iff.1
      (continuous_id (X := TotalSpace (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x))
    refine ((h.1.norm_bundle_of_continuousFiberNorm.pow 2).add
      (h.2.norm_bundle_of_continuousFiberNorm.pow 2)).sqrt.congr fun p ↦ ?_
    exact (congrArg Real.sqrt
      (TensorProduct.norm_sq_eq_norm_realPart_sq_add_norm_imaginaryPart_sq p.snd).symm).trans
      (Real.sqrt_sq (norm_nonneg _))

/-! ### The underlying real bundle -/

variable (E) in
/-- **The real bundle underlying `ℂ ⊗ E` is `E ⊕ E`**, on the fibre over `x`: the real-linear
isometric equivalence `s + i t ↦ (s, t)`. -/
def complexificationIsometryHermitianSum (x : B) :
    ℂ ⊗[ℝ] E x ≃ₗᵢ[ℝ] HermitianSum ℝ E E x where
  toLinearEquiv := (complexificationEquivProd (E x)).toLinearEquiv.trans
    (HermitianSum.toProd x).symm
  norm_map' u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [HermitianSum.norm_sq_apply x,
      TensorProduct.norm_sq_eq_norm_realPart_sq_add_norm_imaginaryPart_sq]
    simp

omit [TopologicalSpace B] in
/-- The components of `complexificationIsometryHermitianSum` are the real and imaginary parts. -/
@[simp]
theorem toProd_complexificationIsometryHermitianSum (x : B) (u : ℂ ⊗[ℝ] E x) :
    HermitianSum.toProd x (complexificationIsometryHermitianSum E x u) =
      (realPart (E x) u, imaginaryPart (E x) u) := by
  simp [complexificationIsometryHermitianSum]

/-- The equivalences `ℂ ⊗ Eₓ ≃ Eₓ ⊕ Eₓ` are continuous on total spaces. -/
theorem continuous_totalSpaceMk_complexificationIsometryHermitianSum :
    Continuous fun u : TotalSpace (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x ↦
      TotalSpace.mk' (F × F) (E := HermitianSum ℝ E E) u.proj
        (complexificationIsometryHermitianSum E u.proj u.snd) := by
  have h := continuous_complexification_totalSpace_iff.1
    (continuous_id (X := TotalSpace (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x))
  refine (FiberBundle.Prod.isInducing_diag F E F E).continuous_iff.2 ((h.1.prodMk h.2).congr
    fun u ↦ ?_)
  have hu := toProd_complexificationIsometryHermitianSum u.proj u.snd
  exact Prod.ext (congrArg (TotalSpace.mk u.proj) (congrArg Prod.fst hu).symm)
    (congrArg (TotalSpace.mk u.proj) (congrArg Prod.snd hu).symm)

/-! ### The complexification of a direct sum -/

section DirectSum

variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : B → Type*} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]

variable (E E₂) in
/-- The complex linear map `ℂ ⊗ (E₁ ⊕ E₂)ₓ → (ℂ ⊗ E₁)ₓ ⊕ (ℂ ⊗ E₂)ₓ` whose components are the
complexifications of the projections. -/
private def complexificationHermitianSumMap (x : B) :
    ℂ ⊗[ℝ] HermitianSum ℝ E E₂ x →L[ℂ]
      HermitianSum ℂ (fun x ↦ ℂ ⊗[ℝ] E x) (fun x ↦ ℂ ⊗[ℝ] E₂ x) x :=
  (HermitianSum.toProdL x).symm.toContinuousLinearMap ∘L
    ((HermitianSum.fstL ℝ E E₂ x).baseChangeComplex.prod
      (HermitianSum.sndL ℝ E E₂ x).baseChangeComplex)

variable (E E₂) in
/-- **The complexification of `E₁ ⊕ E₂` is `(ℂ ⊗ E₁) ⊕ (ℂ ⊗ E₂)`**, on the fibre over `x`: the
complex linear equivalence whose components are the complexifications of the projections. -/
def complexificationHermitianSumEquiv (x : B) :
    ℂ ⊗[ℝ] HermitianSum ℝ E E₂ x ≃L[ℂ]
      HermitianSum ℂ (fun x ↦ ℂ ⊗[ℝ] E x) (fun x ↦ ℂ ⊗[ℝ] E₂ x) x :=
  .ofContinuousLinearMap (complexificationHermitianSumMap E E₂ x)
    (((HermitianSum.inl (E₁ := E) ℝ E₂ x).toContinuousLinearMap.baseChangeComplex.coprod
      (HermitianSum.inr (E₂ := E₂) ℝ E x).toContinuousLinearMap.baseChangeComplex) ∘L
        (HermitianSum.toProdL x).toContinuousLinearMap)
    (ContinuousLinearMap.ext fun v ↦ by
      refine (HermitianSum.toProd x).injective (Prod.ext ?_ ?_) <;>
        apply complexification_ext <;> simp [complexificationHermitianSumMap])
    (ContinuousLinearMap.ext fun u ↦ by
      apply complexification_ext <;>
        simp [complexificationHermitianSumMap, HermitianSum.inl_add_inr])

omit [TopologicalSpace B] in
/-- The components of `complexificationHermitianSumEquiv` are the complexifications of the
projections. -/
@[simp]
theorem toProd_complexificationHermitianSumEquiv (x : B) (u : ℂ ⊗[ℝ] HermitianSum ℝ E E₂ x) :
    HermitianSum.toProd x (complexificationHermitianSumEquiv E E₂ x u) =
      ((HermitianSum.fstL ℝ E E₂ x).baseChangeComplex u,
        (HermitianSum.sndL ℝ E E₂ x).baseChangeComplex u) := by
  simp [complexificationHermitianSumEquiv, complexificationHermitianSumMap]

/-- The equivalences `ℂ ⊗ (E₁ ⊕ E₂)ₓ ≃ (ℂ ⊗ E₁)ₓ ⊕ (ℂ ⊗ E₂)ₓ` are continuous on total spaces. -/
theorem continuous_totalSpaceMk_complexificationHermitianSumEquiv :
    Continuous fun u : TotalSpace (Complexification (F × F₂))
        fun x ↦ ℂ ⊗[ℝ] HermitianSum ℝ E E₂ x ↦
      TotalSpace.mk' (Complexification F × Complexification F₂)
        (E := HermitianSum ℂ (fun x ↦ ℂ ⊗[ℝ] E x) (fun x ↦ ℂ ⊗[ℝ] E₂ x)) u.proj
        (complexificationHermitianSumEquiv E E₂ u.proj u.snd) := by
  refine (FiberBundle.Prod.isInducing_diag _ _ _ _).continuous_iff.2 ?_
  have h := (FiberBundle.Prod.isInducing_diag F E F₂ E₂).continuous
  have h₁ : Continuous fun v : TotalSpace (F × F₂) (HermitianSum ℝ E E₂) ↦
      TotalSpace.mk' F (id v.proj) (HermitianSum.fstL ℝ E E₂ v.proj v.snd) :=
    (continuous_fst.comp h).congr fun _ ↦ by rw [HermitianSum.fstL_apply]; rfl
  have h₂ : Continuous fun v : TotalSpace (F × F₂) (HermitianSum ℝ E E₂) ↦
      TotalSpace.mk' F₂ (id v.proj) (HermitianSum.sndL ℝ E E₂ v.proj v.snd) :=
    (continuous_snd.comp h).congr fun _ ↦ by rw [HermitianSum.sndL_apply]; rfl
  refine ((continuous_totalSpaceMk_baseChangeComplex h₁).prodMk
    (continuous_totalSpaceMk_baseChangeComplex h₂)).congr fun u ↦ ?_
  have hu := toProd_complexificationHermitianSumEquiv u.proj u.snd
  exact Prod.ext (congrArg (TotalSpace.mk u.proj) (congrArg Prod.fst hu).symm)
    (congrArg (TotalSpace.mk u.proj) (congrArg Prod.snd hu).symm)

end DirectSum

end TauCeti
