/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification.Tensor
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

omit [TopologicalSpace B] in
/-- The inverse of `complexificationIsometryHermitianSum` is `(s, t) ↦ s + i t`. -/
@[simp]
theorem complexificationIsometryHermitianSum_symm_apply (x : B) (v : HermitianSum ℝ E E x) :
    (complexificationIsometryHermitianSum E x).symm v =
      1 ⊗ₜ[ℝ] (HermitianSum.toProd x v).1 + Complex.I ⊗ₜ[ℝ] (HermitianSum.toProd x v).2 := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  refine (HermitianSum.toProd x).injective ?_
  rw [toProd_complexificationIsometryHermitianSum]
  simp

/-- The equivalences `ℂ ⊗ Eₓ ≃ Eₓ ⊕ Eₓ` are continuous on total spaces. -/
theorem continuous_totalSpaceMk_complexificationIsometryHermitianSum :
    Continuous fun u : TotalSpace (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x ↦
      TotalSpace.mk' (F × F) (E := HermitianSum ℝ E E) u.proj
        (complexificationIsometryHermitianSum E u.proj u.snd) := by
  -- The total space of `HermitianSum` is by definition that of `E ×ᵇ E`.
  refine (complexificationTotalSpaceHomeomorphProd F E).continuous.congr fun u ↦ ?_
  rw [complexificationTotalSpaceHomeomorphProd_apply,
    ← toProd_complexificationIsometryHermitianSum, HermitianSum.toProd_apply]
  rfl

/-- **The Hermitian metric of the complexification is continuous.** If the fibre norm of `E` is
continuous on the total space, then so is the norm `‖s + i t‖ = √(‖s‖² + ‖t‖²)` on the fibres of
`ℂ ⊗ E`. -/
instance instContinuousFiberNormComplexification [ContinuousFiberNorm F E] :
    ContinuousFiberNorm (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x where
  continuous_norm := by
    -- `ℂ ⊗ E → E ⊕ E` is continuous and isometric on the fibres.
    exact (continuous_totalSpaceMk_complexificationIsometryHermitianSum (F := F)
      (E := E)).norm_bundle_of_continuousFiberNorm.congr fun u ↦
        (complexificationIsometryHermitianSum E u.proj).norm_map u.snd

/-! ### The complexification of a direct sum -/

section DirectSum

variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : B → Type*} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]

variable (E E₂) in
/-- The equivalence `complexificationHermitianSumEquiv`, without its continuity: the distributivity
`TensorProduct.prodRight` of the tensor product. -/
private def complexificationHermitianSumLinearEquiv (x : B) :
    ℂ ⊗[ℝ] HermitianSum ℝ E E₂ x ≃ₗ[ℂ]
      HermitianSum ℂ (fun x ↦ ℂ ⊗[ℝ] E x) (fun x ↦ ℂ ⊗[ℝ] E₂ x) x :=
  ((HermitianSum.toProd (𝕜 := ℝ) (E₁ := E) (E₂ := E₂) x).baseChange ℝ ℂ _ _).trans
    ((TensorProduct.prodRight ℝ ℂ ℂ (E x) (E₂ x)).trans
      (HermitianSum.toProd (𝕜 := ℂ) (E₁ := fun x ↦ ℂ ⊗[ℝ] E x) (E₂ := fun x ↦ ℂ ⊗[ℝ] E₂ x) x).symm)

omit [TopologicalSpace B] in
private theorem toProd_complexificationHermitianSumLinearEquiv (x : B)
    (u : ℂ ⊗[ℝ] HermitianSum ℝ E E₂ x) :
    HermitianSum.toProd x (complexificationHermitianSumLinearEquiv E E₂ x u) =
      ((HermitianSum.fstL ℝ E E₂ x).baseChangeComplex u,
        (HermitianSum.sndL ℝ E E₂ x).baseChangeComplex u) := by
  induction u with
  | tmul c w => simp [complexificationHermitianSumLinearEquiv]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add, Prod.mk_add_mk]

omit [TopologicalSpace B] in
private theorem complexificationHermitianSumLinearEquiv_symm_apply (x : B)
    (v : HermitianSum ℂ (fun x ↦ ℂ ⊗[ℝ] E x) (fun x ↦ ℂ ⊗[ℝ] E₂ x) x) :
    (complexificationHermitianSumLinearEquiv E E₂ x).symm v =
      (HermitianSum.inl (E₁ := E) ℝ E₂ x).toContinuousLinearMap.baseChangeComplex
          (HermitianSum.toProd x v).1 +
        (HermitianSum.inr (E₂ := E₂) ℝ E x).toContinuousLinearMap.baseChangeComplex
          (HermitianSum.toProd x v).2 := by
  rw [LinearEquiv.symm_apply_eq]
  refine (HermitianSum.toProd x).injective ?_
  rw [toProd_complexificationHermitianSumLinearEquiv]
  refine Prod.ext ?_ ?_ <;> apply complexification_ext <;> simp

variable (E E₂) in
/-- **The complexification of `E₁ ⊕ E₂` is `(ℂ ⊗ E₁) ⊕ (ℂ ⊗ E₂)`**, on the fibre over `x`: the
complex linear equivalence whose components are the complexifications of the projections. -/
def complexificationHermitianSumEquiv (x : B) :
    ℂ ⊗[ℝ] HermitianSum ℝ E E₂ x ≃L[ℂ]
      HermitianSum ℂ (fun x ↦ ℂ ⊗[ℝ] E x) (fun x ↦ ℂ ⊗[ℝ] E₂ x) x where
  toLinearEquiv := complexificationHermitianSumLinearEquiv E E₂ x
  continuous_toFun := ((HermitianSum.toProdL x).symm.continuous.comp
    ((HermitianSum.fstL ℝ E E₂ x).baseChangeComplex.prod
      (HermitianSum.sndL ℝ E E₂ x).baseChangeComplex).continuous).congr fun u ↦
        (HermitianSum.toProd x).injective <| by
          simp [toProd_complexificationHermitianSumLinearEquiv]
  continuous_invFun := by
    refine (((HermitianSum.inl (E₁ := E) ℝ E₂ x).toContinuousLinearMap.baseChangeComplex.coprod
      (HermitianSum.inr (E₂ := E₂) ℝ E x).toContinuousLinearMap.baseChangeComplex).continuous.comp
        (HermitianSum.toProdL x).continuous).congr fun v ↦
          Eq.trans ?_ (complexificationHermitianSumLinearEquiv_symm_apply x v).symm
    simp

omit [TopologicalSpace B] in
/-- The components of `complexificationHermitianSumEquiv` are the complexifications of the
projections. -/
@[simp]
theorem toProd_complexificationHermitianSumEquiv (x : B) (u : ℂ ⊗[ℝ] HermitianSum ℝ E E₂ x) :
    HermitianSum.toProd x (complexificationHermitianSumEquiv E E₂ x u) =
      ((HermitianSum.fstL ℝ E E₂ x).baseChangeComplex u,
        (HermitianSum.sndL ℝ E E₂ x).baseChangeComplex u) :=
  toProd_complexificationHermitianSumLinearEquiv x u

omit [TopologicalSpace B] in
/-- The inverse of `complexificationHermitianSumEquiv` is the sum of the complexifications of the
inclusions. -/
@[simp]
theorem complexificationHermitianSumEquiv_symm_apply (x : B)
    (v : HermitianSum ℂ (fun x ↦ ℂ ⊗[ℝ] E x) (fun x ↦ ℂ ⊗[ℝ] E₂ x) x) :
    (complexificationHermitianSumEquiv E E₂ x).symm v =
      (HermitianSum.inl (E₁ := E) ℝ E₂ x).toContinuousLinearMap.baseChangeComplex
          (HermitianSum.toProd x v).1 +
        (HermitianSum.inr (E₂ := E₂) ℝ E x).toContinuousLinearMap.baseChangeComplex
          (HermitianSum.toProd x v).2 :=
  complexificationHermitianSumLinearEquiv_symm_apply x v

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
  refine (h₁.totalSpaceMk_baseChangeComplex.prodMk
    h₂.totalSpaceMk_baseChangeComplex).congr fun u ↦ ?_
  have hu := toProd_complexificationHermitianSumEquiv u.proj u.snd
  exact Prod.ext (congrArg (TotalSpace.mk u.proj) (congrArg Prod.fst hu).symm)
    (congrArg (TotalSpace.mk u.proj) (congrArg Prod.snd hu).symm)

end DirectSum

end TauCeti
