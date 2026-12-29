/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Prod
public import TauCeti.Topology.VectorBundle.Associated.Basic
public import TauCeti.Topology.VectorBundle.TensorProduct.Basic
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# Tensor products of associated vector bundles

Let `P → B` be a principal `G`-bundle and `Q → B` a principal `H`-bundle, with linear actions of
`G` on `F₁` and of `H` on `F₂`. If `G × H` acts on `F` and `e : F ≃ F₁ ⊗ F₂` is equivariant, that is
`e ((g, h) w) = (g ⊗ h) (e w)`, then the bundle associated to the fibre product `P ×_B Q` with fibre
`F` is the tensor product of the two associated bundles:

`(P ×_B Q) ×_{G × H} F ≅ (P ×_G F₁) ⊗ (Q ×_H F₂)`, `[(p, q), w] ↦ ([p, ·] ⊗ [q, ·]) (e w)`.

For a line `F` on which `G × H` acts by the product of a character of `G` and a character of `H`,
this says that the line of a product of characters is the tensor product of the lines.

## Main definitions

* `TauCeti.AssociatedBundle.fiberProdTensorEquiv`: the fibrewise continuous linear equivalence
  `(P ×_B Q) ×_{G × H} F ≃ (P ×_G F₁) ⊗ (Q ×_H F₂)`.

## Main results

* `TauCeti.AssociatedBundle.fiberProdTensorEquiv_mk`: its value in every pair of frames `p`, `q`.
* `TauCeti.AssociatedBundle.fiberProdTensorEquiv_symm_tmul`: the inverse on pure tensors,
  `[p, v] ⊗ [q, w] ↦ [(p, q), e⁻¹ (v ⊗ w)]`.
* `TauCeti.AssociatedBundle.continuous_fiberProdTensorEquiv` and
  `TauCeti.AssociatedBundle.continuous_fiberProdTensorEquiv_symm`: continuity on total spaces.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 5, §6 (tensor products of vector bundles).
-/

public section

noncomputable section

open Bundle MulOpposite TauCeti.PrincipalBundle
open scoped TensorProduct TauCeti.ModuleTopology

namespace TauCeti.AssociatedBundle

variable {𝕜 B G H F F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [TopologicalSpace B] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [DistribMulAction (G × H) F] [SMulCommClass (G × H) 𝕜 F] [ContinuousSMul (G × H) F]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [DistribMulAction G F₁] [SMulCommClass G 𝕜 F₁] [ContinuousSMul G F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [DistribMulAction H F₂] [SMulCommClass H 𝕜 F₂] [ContinuousSMul H F₂]
  {e : F ≃ₗ[𝕜] F₁ ⊗[𝕜] F₂}

variable (G H e) in
/-- The model equivalence `e` read in a pair of frames, `w ↦ ([p, ·] ⊗ [q, ·]) (e w)`. -/
private def tensorFrame {b : B} (p : P b) (q : Q b) :
    F ≃ₗ[𝕜] AssociatedBundle G P F₁ b ⊗[𝕜] AssociatedBundle H Q F₂ b :=
  e ≪≫ₗ TensorProduct.congr (mkContinuousLinearEquiv 𝕜 G (F := F₁) p).toLinearEquiv
    (mkContinuousLinearEquiv 𝕜 H (F := F₂) q).toLinearEquiv

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [DistribMulAction (G × H) F]
  [SMulCommClass (G × H) 𝕜 F] [ContinuousSMul (G × H) F] in
private theorem tensorFrame_apply {b : B} (p : P b) (q : Q b) (w : F) :
    tensorFrame G H e p q w =
      TensorProduct.map (mkContinuousLinearEquiv 𝕜 G (F := F₁) p).toLinearMap
        (mkContinuousLinearEquiv 𝕜 H (F := F₂) q).toLinearMap (e w) := by
  rw [tensorFrame, LinearEquiv.trans_apply, ← LinearEquiv.coe_toLinearMap,
    TensorProduct.toLinearMap_congr]

variable (G H P Q e) in
/-- The linear map descended from the frame maps `tensorFrame G H e p q`. -/
private def tensorDescend (b : B) : AssociatedBundle (G × H) (FiberProd P Q) F b →ₗ[𝕜]
    AssociatedBundle G P F₁ b ⊗[𝕜] AssociatedBundle H Q F₂ b :=
  descendLinearMap 𝕜 (G × H) (FiberProd P Q) fun z ↦ (tensorFrame G H e z.fst z.snd).toLinearMap

variable (he : ∀ (g : G) (h : H) (w : F), e ((g, h) • w) =
  TensorProduct.map (DistribSMul.toLinearMap 𝕜 F₁ g) (DistribSMul.toLinearMap 𝕜 F₂ h) (e w))
include he

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
/-- For an equivariant `e`, the descended map is `tensorFrame G H e p q` in every pair of frames,
since the frames `(p g, q h)` and `(p, q)` differ by the action of `(g, h)` on the model. -/
private theorem tensorDescend_mk {b : B} (p : P b) (q : Q b) (w : F) :
    tensorDescend G H P Q e b (mk (G × H) (FiberProd.mk p q) w) = tensorFrame G H e p q w := by
  refine (descendLinearMap_mk (fun z g v ↦ ?_) (FiberProd.mk p q) w).trans (by simp)
  obtain ⟨g, h⟩ := g
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, tensorFrame_apply,
    tensorFrame_apply, he, ← LinearMap.comp_apply, ← TensorProduct.map_comp, FiberProd.fst_smul,
    FiberProd.snd_smul, unop_op]
  congr 2 <;> ext v <;> simp [mk_smul]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
private theorem tensorDescend_bijective (b : B) :
    Function.Bijective (tensorDescend G H P Q e b) := by
  let p := (FiberBundle.homeomorphAt G P b).symm 1
  let q := (FiberBundle.homeomorphAt H Q b).symm 1
  refine (Function.Bijective.of_comp_iff _ (mk_bijective (F := F) (FiberProd.mk p q))).1 ?_
  convert (tensorFrame G H e p q).bijective using 1
  exact funext (tensorDescend_mk he p q)

variable (P Q) in
/-- **The bundle associated to a fibre product is a tensor product**: for an equivariant linear
equivalence `e : F ≃ F₁ ⊗ F₂`, the fibrewise continuous linear equivalence
`(P ×_B Q) ×_{G × H} F ≃ (P ×_G F₁) ⊗ (Q ×_H F₂)` with `[(p, q), w] ↦ ([p, ·] ⊗ [q, ·]) (e w)` in
every pair of frames `p`, `q` (`TauCeti.AssociatedBundle.fiberProdTensorEquiv_mk`). -/
def fiberProdTensorEquiv (b : B) :
    AssociatedBundle (G × H) (FiberProd P Q) F b ≃L[𝕜]
      AssociatedBundle G P F₁ b ⊗[𝕜] AssociatedBundle H Q F₂ b :=
  (LinearEquiv.ofBijective (tensorDescend G H P Q e b)
    (tensorDescend_bijective he b)).toContinuousLinearEquivOfIsModuleTopology

/-- **The tensor comparison in a pair of frames**: `[(p, q), w] ↦ ([p, ·] ⊗ [q, ·]) (e w)`. -/
@[simp]
theorem fiberProdTensorEquiv_mk {b : B} (p : P b) (q : Q b) (w : F) :
    fiberProdTensorEquiv P Q he b (mk (G × H) (FiberProd.mk p q) w) =
      TensorProduct.map (mkContinuousLinearEquiv 𝕜 G (F := F₁) p).toLinearMap
        (mkContinuousLinearEquiv 𝕜 H (F := F₂) q).toLinearMap (e w) := by
  rw [fiberProdTensorEquiv, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology,
    LinearEquiv.ofBijective_apply, tensorDescend_mk he, tensorFrame_apply]

/-- **The inverse tensor comparison on pure tensors**:
`[p, v] ⊗ [q, w] ↦ [(p, q), e⁻¹ (v ⊗ w)]`. -/
@[simp]
theorem fiberProdTensorEquiv_symm_tmul {b : B} (p : P b) (q : Q b) (v : F₁) (w : F₂) :
    (fiberProdTensorEquiv P Q he b).symm (mk G p v ⊗ₜ[𝕜] mk H q w) =
      mk (G × H) (FiberProd.mk p q) (e.symm (v ⊗ₜ[𝕜] w)) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, fiberProdTensorEquiv_mk he]
  simp

variable [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂]

/-- **The tensor comparison is continuous** on total spaces. -/
theorem continuous_fiberProdTensorEquiv :
    Continuous fun v : TotalSpace F (AssociatedBundle (G × H) (FiberProd P Q) F) ↦
      TotalSpace.mk' (ProjectiveTensor 𝕜 F₁ F₂)
        (E := fun b ↦ AssociatedBundle G P F₁ b ⊗[𝕜] AssociatedBundle H Q F₂ b)
        v.proj (fiberProdTensorEquiv P Q he v.proj v.snd) := by
  refine (isOpenQuotientMap_totalSpaceMk_mk (G × H) (FiberProd P Q) F).continuous_comp_iff.1 ?_
  -- Expand `e w` in the basis `b₁ i ⊗ b₂ j`: the coordinates are continuous in `w`, and the classes
  -- `[p, b₁ i]` and `[q, b₂ j]` are continuous in `(p, q)`.
  let b₁ := Module.finBasis 𝕜 F₁
  let b₂ := Module.finBasis 𝕜 F₂
  have hc (i) : Continuous fun w ↦ (b₁.tensorProduct b₂).repr (e w) i :=
    (((b₁.tensorProduct b₂).coord i) ∘ₗ e.toLinearMap).continuous_of_finiteDimensional
  have h₁ (i) : Continuous fun y : TotalSpace (G × H) (FiberProd P Q) × F ↦
      TotalSpace.mk' F₁ (E := AssociatedBundle G P F₁) y.1.proj (mk G y.1.snd.fst (b₁ i)) :=
    (FiberProd.continuous_totalSpaceMk_fst.comp continuous_fst).totalSpaceMk_associatedBundleMk
      continuous_const
  have h₂ (j) : Continuous fun y : TotalSpace (G × H) (FiberProd P Q) × F ↦
      TotalSpace.mk' F₂ (E := AssociatedBundle H Q F₂) y.1.proj (mk H y.1.snd.snd (b₂ j)) :=
    (FiberProd.continuous_totalSpaceMk_snd.comp continuous_fst).totalSpaceMk_associatedBundleMk
      continuous_const
  have hterm (i) : Continuous fun y : TotalSpace (G × H) (FiberProd P Q) × F ↦
      TotalSpace.mk' (ProjectiveTensor 𝕜 F₁ F₂)
        (E := fun b ↦ AssociatedBundle G P F₁ b ⊗[𝕜] AssociatedBundle H Q F₂ b) y.1.proj
        ((b₁.tensorProduct b₂).repr (e y.2) i •
          (mk G y.1.snd.fst (b₁ i.1) ⊗ₜ[𝕜] mk H y.1.snd.snd (b₂ i.2))) :=
    ((hc i).comp continuous_snd).smul_totalSpace ((h₁ i.1).tmul_section (h₂ i.2))
  have h := Continuous.sum_totalSpace 𝕜 Finset.univ _
    ((FiberBundle.continuous_proj (G × H) (FiberProd P Q)).comp continuous_fst) fun i _ ↦ hterm i
  refine h.congr fun y ↦ congrArg (TotalSpace.mk _) ?_
  refine Eq.trans ?_ (fiberProdTensorEquiv_mk he y.1.snd.fst y.1.snd.snd y.2).symm
  conv_rhs => rw [← (b₁.tensorProduct b₂).sum_repr (e y.2), map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Module.Basis.tensorProduct_apply']

/-- **The inverse tensor comparison is continuous** on total spaces. -/
theorem continuous_fiberProdTensorEquiv_symm :
    Continuous fun v : TotalSpace (ProjectiveTensor 𝕜 F₁ F₂)
        (fun b ↦ AssociatedBundle G P F₁ b ⊗[𝕜] AssociatedBundle H Q F₂ b) ↦
      TotalSpace.mk' F (E := AssociatedBundle (G × H) (FiberProd P Q) F) v.proj
        ((fiberProdTensorEquiv P Q he v.proj).symm v.snd) :=
  -- The inverse of a continuous fibrewise linear equivalence of finite-rank bundles.
  continuous_bundle_symm (fiberProdTensorEquiv P Q he) (continuous_fiberProdTensorEquiv he)

end TauCeti.AssociatedBundle
