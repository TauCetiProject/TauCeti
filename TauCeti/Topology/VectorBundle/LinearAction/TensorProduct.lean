/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.LinearAction.Hom
public import TauCeti.Topology.VectorBundle.TensorProduct.Operations

/-!
# Tensor products of `G`-vector bundles

Let a group `G` act on two vector bundles `E₁ → M` and `E₂ → M` of finite rank by linear
isomorphisms of the fibres covering one action on `M` (`TauCeti.LinearBundleAction`). Then `G` acts
on the fibrewise tensor product `y ↦ E₁ y ⊗ E₂ y`
(`TauCeti.Topology.VectorBundle.TensorProduct.Basic`) by tensor products of the fibre maps: `g` maps
`v ⊗ w` over `g⁻¹ • y` to `Φ₁ g y v ⊗ Φ₂ g y w` over `y`
(`TauCeti.LinearBundleAction.tensorProduct`).

The continuity of the action on the total space of the tensor product, which the definition of a
`G`-vector bundle requires, is checked in charts. Read in trivializations, the inverse fibre maps of
the two factors form continuous families of operators in `(g, y)`
(`TauCeti.LinearBundleAction.continuousOn_continuousLinearMapAt_comp_symm_comp_symmL`), and the
chart expression of the inverse fibre map of the tensor product is the projective tensor product of
these two families, which depends continuously on them.

The fibrewise symmetry of tensor products and the contraction of a dual vector with a vector are
equivariant for these actions
(`TauCeti.LinearBundleAction.bundleTensorCommEquiv_tensorProduct_apply` and
`TauCeti.LinearBundleAction.bundleDualTensorHom_tensorProduct_apply`).

## Main definitions

* `TauCeti.LinearBundleAction.tensorProduct`: the action on the tensor product of two `G`-vector
  bundles of finite rank.

## Main results

* `TauCeti.LinearBundleAction.tensorProduct_apply_tmul`,
  `TauCeti.LinearBundleAction.tensorProduct_symm_apply_tmul`: the fibre maps of the tensor product
  on pure tensors.
* `TauCeti.LinearBundleAction.bundleTensorCommEquiv_tensorProduct_apply`: swapping the factors
  intertwines the actions on `E₁ ⊗ E₂` and `E₂ ⊗ E₁`.
* `TauCeti.LinearBundleAction.bundleDualTensorHom_tensorProduct_apply`: the contraction
  `E₁* ⊗ E₂ → Hom(E₁, E₂)` intertwines the action on `E₁* ⊗ E₂` with the action on homomorphisms.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (`G`-vector bundles and the
  operations on them).
-/

public section

noncomputable section

open Bundle Set
open scoped Topology TensorProduct

namespace TauCeti

namespace LinearBundleAction

variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace M]
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M]

section TensorProduct

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {E₁ E₂ : M → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
  (Φ₁ : LinearBundleAction 𝕜 F₁ E₁ G) (Φ₂ : LinearBundleAction 𝕜 F₂ E₂ G)

local notation "PF₁F₂" => ProjectiveTensor 𝕜 F₁ F₂
local notation "TE₁E₂" => fun x : M ↦ E₁ x ⊗[𝕜] E₂ x

omit [TopologicalSpace M] [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)] in
/-- Tensor products of linear equivalences between fibres over equal points agree on equal points
of the total space, when the factors do. -/
private theorem congr_apply_eq_of_totalSpaceMk_eq {a b c : M} (hab : a = b)
    (φ₁ : E₁ a ≃ₗ[𝕜] E₁ c) (ψ₁ : E₁ b ≃ₗ[𝕜] E₁ c) (φ₂ : E₂ a ≃ₗ[𝕜] E₂ c) (ψ₂ : E₂ b ≃ₗ[𝕜] E₂ c)
    (h₁ : ∀ u u', TotalSpace.mk' F₁ a u = TotalSpace.mk' F₁ b u' → φ₁ u = ψ₁ u')
    (h₂ : ∀ u u', TotalSpace.mk' F₂ a u = TotalSpace.mk' F₂ b u' → φ₂ u = ψ₂ u')
    {t : E₁ a ⊗[𝕜] E₂ a} {t' : E₁ b ⊗[𝕜] E₂ b}
    (ht : TotalSpace.mk' PF₁F₂ (E := TE₁E₂) a t = TotalSpace.mk' PF₁F₂ (E := TE₁E₂) b t') :
    _root_.TensorProduct.congr φ₁ φ₂ t = _root_.TensorProduct.congr ψ₁ ψ₂ t' := by
  subst hab
  obtain rfl := TotalSpace.mk_inj.1 ht
  obtain rfl : φ₁ = ψ₁ := LinearEquiv.ext fun u ↦ h₁ u u rfl
  obtain rfl : φ₂ = ψ₂ := LinearEquiv.ext fun u ↦ h₂ u u rfl
  rfl

omit [TopologicalSpace M] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂]
  [NormedSpace 𝕜 F₂] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂]
  [VectorBundle 𝕜 F₂ E₂] in
/-- On one fibre, the fibrewise tensor product of the fibre maps of `g` is the tensor product of
the two linear equivalences. -/
private theorem bundleTensorCongr_apply_eq_congr (g : G) (y : M)
    (t : E₁ (g⁻¹ • y) ⊗[𝕜] E₂ (g⁻¹ • y)) :
    bundleTensorCongr (E₁ := fun x ↦ E₁ (g⁻¹ • x)) (E₂ := fun x ↦ E₂ (g⁻¹ • x)) (Φ₁ g) (Φ₂ g) y t =
      _root_.TensorProduct.congr (Φ₁ g y).toLinearEquiv (Φ₂ g y).toLinearEquiv t := by
  induction t using _root_.TensorProduct.inductionOn with
  | tmul v w => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- **Continuity of the action on the tensor product.** For bundles of finite rank over a complete
field, the map sending `g` and a tensor `t` over `y` to the tensor
`((Φ₁ g y)⁻¹ ⊗ (Φ₂ g y)⁻¹) t` over `g⁻¹ • y` is continuous on `G` times the total space of the
tensor product bundle. -/
private theorem continuous_tensorProductSymm [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    [FiniteDimensional 𝕜 F₂] :
    Continuous fun q : G × TotalSpace PF₁F₂ TE₁E₂ ↦
      TotalSpace.mk' PF₁F₂ (E := TE₁E₂) (q.1⁻¹ • q.2.proj)
        (bundleTensorCongr (E₁' := fun x ↦ E₁ (q.1⁻¹ • x)) (E₂' := fun x ↦ E₂ (q.1⁻¹ • x))
          (fun x ↦ (Φ₁ q.1 x).symm) (fun x ↦ (Φ₂ q.1 x).symm) q.2.proj q.2.snd) := by
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  rw [continuousAt_tensorProduct_bundle]
  have hproj : Continuous fun q : G × TotalSpace PF₁F₂ TE₁E₂ ↦ (q.1, q.2.proj) :=
    continuous_fst.prodMk ((FiberBundle.continuous_proj _ _).comp continuous_snd)
  refine ⟨(Φ₁.continuous_inv_smul.comp hproj).continuousAt, ?_⟩
  set y₀ := q₀.2.proj
  set x₀ := q₀.1⁻¹ • y₀
  set a₁ := trivializationAt F₁ E₁ x₀
  set a₂ := trivializationAt F₂ E₂ x₀
  set b₁ := trivializationAt F₁ E₁ y₀
  set b₂ := trivializationAt F₂ E₂ y₀
  -- The set of pairs `(g, y)` on which all four charts are defined is a neighbourhood of
  -- `(g₀, y₀)`.
  have hU : {p : G × M | p.2 ∈ b₁.baseSet ∩ b₂.baseSet ∧ p.1⁻¹ • p.2 ∈ a₁.baseSet ∩ a₂.baseSet}
      ∈ 𝓝 (q₀.1, y₀) :=
    ((continuous_snd.isOpen_preimage _ (b₁.open_baseSet.inter b₂.open_baseSet)).inter
      (Φ₁.continuous_inv_smul.isOpen_preimage _ (a₁.open_baseSet.inter a₂.open_baseSet))).mem_nhds
      ⟨⟨mem_baseSet_trivializationAt F₁ E₁ y₀, mem_baseSet_trivializationAt F₂ E₂ y₀⟩,
        mem_baseSet_trivializationAt F₁ E₁ x₀, mem_baseSet_trivializationAt F₂ E₂ x₀⟩
  -- The inverse fibre maps of the two factors read in charts, and the tensor read in the chart
  -- at `y₀`.
  have hA₁ := ((Φ₁.continuousOn_continuousLinearMapAt_comp_symm_comp_symmL a₁ b₁).continuousAt
    (Filter.mem_of_superset hU fun p hp ↦ ⟨hp.1.1, hp.2.1⟩)).comp_of_eq hproj.continuousAt rfl
  have hA₂ := ((Φ₂.continuousOn_continuousLinearMapAt_comp_symm_comp_symmL a₂ b₂).continuousAt
    (Filter.mem_of_superset hU fun p hp ↦ ⟨hp.1.2, hp.2.2⟩)).comp_of_eq hproj.continuousAt rfl
  have hu : ContinuousAt (fun q : G × TotalSpace PF₁F₂ TE₁E₂ ↦
      TensorProduct.inCoordinates F₁ E₁ F₂ E₂ y₀ q.2.proj y₀ q.2.proj q.2.snd) q₀ :=
    ((continuousAt_tensorProduct_bundle (fun p : TotalSpace PF₁F₂ TE₁E₂ ↦ p) (x₀ := q₀.2)).1
      continuousAt_id).2.comp_of_eq continuous_snd.continuousAt rfl
  refine ((((ProjectiveTensor.mapLBilinear 𝕜 F₁ F₁ F₂ F₂).continuous.continuousAt.comp
    hA₁).clm_apply hA₂).clm_apply hu).congr ?_
  filter_upwards [hproj.continuousAt.preimage_mem_nhds hU] with q hq
  obtain ⟨g, y, t⟩ := q
  obtain ⟨⟨hy₁, hy₂⟩, -⟩ : (y ∈ b₁.baseSet ∧ y ∈ b₂.baseSet) ∧ _ := hq
  dsimp only [Function.comp_apply]
  -- Both sides are linear in the tensor `t`; on pure tensors the chart maps at `y` cancel.
  induction t using _root_.TensorProduct.inductionOn with
  | tmul v w =>
    simp only [ProjectiveTensor.mapLBilinear_apply, TensorProduct.inCoordinates_tmul,
      ProjectiveTensor.mapL_tmul, bundleTensorCongr_tmul]
    simp [b₁.symmL_apply hy₁, b₂.symmL_apply hy₂, b₁.symm_linearMapAt hy₁,
      b₂.symm_linearMapAt hy₂, b₁, b₂, a₁, a₂, x₀, y₀]
  | add t t' ht ht' => simp only [map_add, ht, ht']

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂]

/-- **The tensor product of two `G`-vector bundles.** For actions `Φ₁` and `Φ₂` of `G` on bundles
`E₁` and `E₂` of finite rank over a complete field, `g` maps a tensor over `g⁻¹ • y` to its image
under the tensor product `Φ₁ g y ⊗ Φ₂ g y` of the fibre maps, so `v ⊗ w ↦ Φ₁ g y v ⊗ Φ₂ g y w`. -/
def tensorProduct : LinearBundleAction 𝕜 PF₁F₂ TE₁E₂ G where
  toFun g := bundleTensorCongr (E₁ := fun x ↦ E₁ (g⁻¹ • x)) (E₂ := fun x ↦ E₂ (g⁻¹ • x))
    (Φ₁ g) (Φ₂ g)
  map_one' s y := by
    have hy : (1 : G)⁻¹ • y = y := by rw [inv_one, one_smul]
    -- Compare with the identity of the fibre over `y`, using that `1` acts trivially on vectors.
    have h := congr_apply_eq_of_totalSpaceMk_eq (F₁ := F₁) (F₂ := F₂) hy
      (Φ₁ 1 y).toLinearEquiv (.refl 𝕜 _) (Φ₂ 1 y).toLinearEquiv (.refl 𝕜 _)
      (fun u u' huu' ↦ Φ₁.apply_one_of_totalSpaceMk_eq y huu')
      (fun u u' huu' ↦ Φ₂.apply_one_of_totalSpaceMk_eq y huu')
      (congrArg (fun x ↦ TotalSpace.mk' PF₁F₂ (E := TE₁E₂) x (s x)) hy)
    simpa only [bundleTensorCongr_apply_eq_congr, _root_.TensorProduct.congr_refl_refl,
      LinearEquiv.refl_apply] using h
  map_mul' g h s y := by
    have hgh : (g * h)⁻¹ • y = h⁻¹ • g⁻¹ • y := by rw [mul_inv_rev, mul_smul]
    have key := congr_apply_eq_of_totalSpaceMk_eq (F₁ := F₁) (F₂ := F₂) hgh
      (Φ₁ (g * h) y).toLinearEquiv ((Φ₁ h (g⁻¹ • y)).toLinearEquiv.trans (Φ₁ g y).toLinearEquiv)
      (Φ₂ (g * h) y).toLinearEquiv ((Φ₂ h (g⁻¹ • y)).toLinearEquiv.trans (Φ₂ g y).toLinearEquiv)
      (fun u u' huu' ↦ Φ₁.apply_mul_of_totalSpaceMk_eq g h y huu')
      (fun u u' huu' ↦ Φ₂.apply_mul_of_totalSpaceMk_eq g h y huu')
      (congrArg (fun x ↦ TotalSpace.mk' PF₁F₂ (E := TE₁E₂) x (s x)) hgh)
    rw [_root_.TensorProduct.congr_trans] at key
    simpa only [bundleTensorCongr_apply_eq_congr, LinearEquiv.trans_apply] using key
  continuous_symm' := by
    simpa only [bundleTensorCongr_symm] using Φ₁.continuous_tensorProductSymm Φ₂

/-- The fibre maps of the tensor product are the fibrewise tensor products of the fibre maps of
the factors. -/
theorem tensorProduct_apply (g : G) (y : M) (t : E₁ (g⁻¹ • y) ⊗[𝕜] E₂ (g⁻¹ • y)) :
    Φ₁.tensorProduct Φ₂ g y t =
      bundleTensorCongr (E₁ := fun x ↦ E₁ (g⁻¹ • x)) (E₂ := fun x ↦ E₂ (g⁻¹ • x))
        (Φ₁ g) (Φ₂ g) y t :=
  (rfl)

/-- The inverse fibre maps of the tensor product are the fibrewise tensor products of the inverse
fibre maps of the factors. -/
theorem tensorProduct_symm_apply (g : G) (y : M) (t : E₁ y ⊗[𝕜] E₂ y) :
    (Φ₁.tensorProduct Φ₂ g y).symm t =
      bundleTensorCongr (E₁' := fun x ↦ E₁ (g⁻¹ • x)) (E₂' := fun x ↦ E₂ (g⁻¹ • x))
        (fun x ↦ (Φ₁ g x).symm) (fun x ↦ (Φ₂ g x).symm) y t :=
  DFunLike.congr_fun (bundleTensorCongr_symm (E₁ := fun x ↦ E₁ (g⁻¹ • x))
    (E₂ := fun x ↦ E₂ (g⁻¹ • x)) (Φ₁ g) (Φ₂ g) y) t

/-- The fibre map of the tensor product on a pure tensor. -/
@[simp]
theorem tensorProduct_apply_tmul (g : G) (y : M) (v : E₁ (g⁻¹ • y)) (w : E₂ (g⁻¹ • y)) :
    Φ₁.tensorProduct Φ₂ g y (v ⊗ₜ[𝕜] w) = Φ₁ g y v ⊗ₜ[𝕜] Φ₂ g y w := by
  simp [tensorProduct_apply]

/-- The inverse fibre map of the tensor product on a pure tensor. -/
@[simp]
theorem tensorProduct_symm_apply_tmul (g : G) (y : M) (v : E₁ y) (w : E₂ y) :
    (Φ₁.tensorProduct Φ₂ g y).symm (v ⊗ₜ[𝕜] w) = (Φ₁ g y).symm v ⊗ₜ[𝕜] (Φ₂ g y).symm w := by
  simp [tensorProduct_symm_apply]

/-- **Swapping the factors is equivariant.** The fibrewise symmetry `E₁ ⊗ E₂ ≅ E₂ ⊗ E₁` intertwines
the actions on the two tensor products. -/
theorem bundleTensorCommEquiv_tensorProduct_apply
    [∀ x, TopologicalSpace (E₂ x ⊗[𝕜] E₁ x)] [∀ x, IsModuleTopology 𝕜 (E₂ x ⊗[𝕜] E₁ x)]
    (g : G) (y : M) (t : E₁ (g⁻¹ • y) ⊗[𝕜] E₂ (g⁻¹ • y)) :
    bundleTensorCommEquiv y (Φ₁.tensorProduct Φ₂ g y t) =
      Φ₂.tensorProduct Φ₁ g y (bundleTensorCommEquiv (g⁻¹ • y) t) := by
  induction t using _root_.TensorProduct.inductionOn with
  | tmul v w => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']

end TensorProduct

section DualTensorHom

variable [ContinuousInv G] [CompleteSpace 𝕜] {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
  [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [FiniteDimensional 𝕜 F₂] {E₁ E₂ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, NormedSpace 𝕜 (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, NormedSpace 𝕜 (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, TopologicalSpace (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x)]
  [∀ x, IsModuleTopology 𝕜 (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x)]
  (Φ₁ : LinearBundleAction 𝕜 F₁ E₁ G) (Φ₂ : LinearBundleAction 𝕜 F₂ E₂ G)

/-- **The contraction `E₁* ⊗ E₂ → Hom(E₁, E₂)` is equivariant.** The fibrewise map sending
`φ ⊗ w` to `v ↦ φ v • w` intertwines the action on the tensor product of the dual of `E₁` with
`E₂` and the action on homomorphisms from `E₁` to `E₂`. -/
theorem bundleDualTensorHom_tensorProduct_apply (g : G) (y : M)
    (t : StrongDual 𝕜 (E₁ (g⁻¹ • y)) ⊗[𝕜] E₂ (g⁻¹ • y)) :
    bundleDualTensorHom y (Φ₁.dual.tensorProduct Φ₂ g y t) =
      Φ₁.hom Φ₂ g y (bundleDualTensorHom (g⁻¹ • y) t) := by
  induction t using _root_.TensorProduct.inductionOn with
  | tmul φ w =>
    ext v
    simp
  | add t t' ht ht' => simp only [map_add, ht, ht']

end DualTensorHom

end LinearBundleAction

end TauCeti
