/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.ContinuousSection
public import TauCeti.Topology.VectorBundle.TensorProduct.Operations
import TauCeti.Topology.FiberBundle.Trivial
import TauCeti.Topology.VectorBundle.ContinuousSection.Span
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivial

/-!
# Continuous sections of a tensor product of vector bundles

Let `E₁` and `E₂` be vector bundles of finite rank over `B`. Two continuous sections `s` of `E₁` and
`t` of `E₂` have a fibrewise tensor product `x ↦ s x ⊗ₜ t x`, a continuous section of `E₁ ⊗ E₂`
(`TauCeti.ContinuousSection.tmul`). This is bilinear over the ring `C(B, 𝕜)` of continuous scalar
functions, so it induces a `C(B, 𝕜)`-linear map

`Γ(E₁) ⊗[C(B, 𝕜)] Γ(E₂) → Γ(E₁ ⊗ E₂)`

(`TauCeti.ContinuousSection.tensorProductMap`). Over a compact normal base and over `ℝ` or `ℂ` it is
an isomorphism (`TauCeti.ContinuousSection.tensorEquiv`): the passage from vector bundles to modules
of sections turns the tensor product of bundles into the tensor product of modules. It is natural in
both bundles and compatible with the symmetry and associativity isomorphisms on the two sides.

The inverse is explicit. Suppose that there are finitely many sections `sᵢ` of `E₁` and `φᵢ` of its
dual bundle with `∑ i, φᵢ(x)(v) • sᵢ(x) = v` for all `v` in `E₁ x`. Contracting the first factor
with `φᵢ` is a bundle map `cᵢ : E₁ ⊗ E₂ → E₂`, and the inverse sends a section `t` to
`∑ i, sᵢ ⊗ₜ cᵢ(t)`. This step holds over any base and any complete scalar field
(`TauCeti.ContinuousSection.tensorProductMap_bijective_of_sum_smul_apply_eq`); compactness,
normality and real or complex scalars enter only through the existence of such sections
(`TauCeti.ContinuousSection.exists_sum_smul_apply_eq`).

## Main definitions

* `TauCeti.ContinuousSection.tmul`: the fibrewise tensor product of two continuous sections.
* `TauCeti.ContinuousSection.tensorProductMap`: the comparison map
  `Γ(E₁) ⊗[C(B, 𝕜)] Γ(E₂) → Γ(E₁ ⊗ E₂)`.
* `TauCeti.ContinuousSection.tensorEquiv`: the comparison map as a linear equivalence, over a
  compact normal base and over `ℝ` or `ℂ`.

## Main results

* `TauCeti.ContinuousSection.tensorProductMap_bijective_of_sum_smul_apply_eq` and
  `TauCeti.ContinuousSection.tensorProductMap_bijective`: bijectivity of the comparison map.
* `TauCeti.ContinuousSection.span_range_tmul_eq_top`: the fibrewise tensor products of sections
  generate the module of sections of `E₁ ⊗ E₂`, over a compact normal base and over `ℝ` or `ℂ`.
* `TauCeti.ContinuousSection.tensorProductMap_comp_map`,
  `TauCeti.ContinuousSection.tensorProductMap_comp_comm` and
  `TauCeti.ContinuousSection.tensorProductMap_comp_assoc`: naturality, and compatibility with the
  symmetry and associativity isomorphisms.

## References

* M. F. Atiyah, *K-Theory*, Benjamin, 1967, §1.4 (bundles over a compact Hausdorff space and their
  modules of sections).
* R. G. Swan, *Vector bundles and projective modules*, Trans. Amer. Math. Soc. 105 (1962), 264–277.
-/

public section

noncomputable section

open Bundle Topology
open scoped TensorProduct

namespace TauCeti

namespace ContinuousSection

variable {𝕜 B F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂] {E₁ E₂ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]

/-! ### The comparison map -/

/-- The fibrewise tensor product `x ↦ s x ⊗ₜ t x` of two continuous sections, a continuous section
of the tensor-product bundle. -/
def tmul (s : ContinuousSection 𝕜 F₁ E₁) (t : ContinuousSection 𝕜 F₂ E₂) :
    ContinuousSection 𝕜 (ProjectiveTensor 𝕜 F₁ F₂) fun x ↦ E₁ x ⊗[𝕜] E₂ x :=
  mk 𝕜 (fun x ↦ s x ⊗ₜ[𝕜] t x) <| by
    have := VectorBundle.isTopologicalAddGroup 𝕜 F₁ E₁
    have := VectorBundle.continuousSMul 𝕜 F₁ E₁
    have := VectorBundle.isTopologicalAddGroup 𝕜 F₂ E₂
    have := VectorBundle.continuousSMul 𝕜 F₂ E₂
    exact s.continuous.tmul_section t.continuous

@[simp]
theorem tmul_apply (s : ContinuousSection 𝕜 F₁ E₁) (t : ContinuousSection 𝕜 F₂ E₂) (x : B) :
    tmul s t x = s x ⊗ₜ[𝕜] t x := by
  simp [tmul]

/-! The fibrewise tensor product is bilinear over `C(B, 𝕜)`. -/

@[simp]
theorem zero_tmul (t : ContinuousSection 𝕜 F₂ E₂) : tmul (0 : ContinuousSection 𝕜 F₁ E₁) t = 0 :=
  ext fun _ ↦ by simp

@[simp]
theorem tmul_zero (s : ContinuousSection 𝕜 F₁ E₁) : tmul s (0 : ContinuousSection 𝕜 F₂ E₂) = 0 :=
  ext fun _ ↦ by simp

@[simp]
theorem add_tmul (s s' : ContinuousSection 𝕜 F₁ E₁) (t : ContinuousSection 𝕜 F₂ E₂) :
    tmul (s + s') t = tmul s t + tmul s' t :=
  ext fun _ ↦ by simp [TensorProduct.add_tmul]

@[simp]
theorem tmul_add (s : ContinuousSection 𝕜 F₁ E₁) (t t' : ContinuousSection 𝕜 F₂ E₂) :
    tmul s (t + t') = tmul s t + tmul s t' :=
  ext fun _ ↦ by simp [TensorProduct.tmul_add]

@[simp]
theorem smul_tmul (f : C(B, 𝕜)) (s : ContinuousSection 𝕜 F₁ E₁) (t : ContinuousSection 𝕜 F₂ E₂) :
    tmul (f • s) t = f • tmul s t :=
  ext fun _ ↦ by simp [TensorProduct.smul_tmul']

@[simp]
theorem tmul_smul (f : C(B, 𝕜)) (s : ContinuousSection 𝕜 F₁ E₁) (t : ContinuousSection 𝕜 F₂ E₂) :
    tmul s (f • t) = f • tmul s t :=
  ext fun _ ↦ by simp

variable (𝕜 F₁ F₂ E₁ E₂) in
/-- **The comparison map** `Γ(E₁) ⊗[C(B, 𝕜)] Γ(E₂) → Γ(E₁ ⊗ E₂)`, sending `s ⊗ₜ t` to the section
`x ↦ s x ⊗ₜ t x`. -/
def tensorProductMap :
    ContinuousSection 𝕜 F₁ E₁ ⊗[C(B, 𝕜)] ContinuousSection 𝕜 F₂ E₂ →ₗ[C(B, 𝕜)]
      ContinuousSection 𝕜 (ProjectiveTensor 𝕜 F₁ F₂) fun x ↦ E₁ x ⊗[𝕜] E₂ x :=
  TensorProduct.lift <| LinearMap.mk₂ C(B, 𝕜) tmul add_tmul smul_tmul tmul_add tmul_smul

@[simp]
theorem tensorProductMap_tmul (s : ContinuousSection 𝕜 F₁ E₁) (t : ContinuousSection 𝕜 F₂ E₂) :
    tensorProductMap 𝕜 F₁ F₂ E₁ E₂ (s ⊗ₜ[C(B, 𝕜)] t) = tmul s t := by
  simp [tensorProductMap]

/-! ### Bijectivity -/

section Contraction

variable [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

/-- Contraction of the first factor of `E₁ ⊗ E₂` with a section `φ` of the dual of `E₁`: the bundle
map `v ⊗ₜ w ↦ φ x v • w`. -/
private def contractLeft (φ : ContinuousSection 𝕜 (StrongDual 𝕜 F₁) fun x ↦ StrongDual 𝕜 (E₁ x)) :
    ∀ x, E₁ x ⊗[𝕜] E₂ x →L[𝕜] E₂ x :=
  bundleTensorLift fun x ↦ (φ x).smulRight (ContinuousLinearMap.id 𝕜 (E₂ x))

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] in
private theorem contractLeft_tmul
    (φ : ContinuousSection 𝕜 (StrongDual 𝕜 F₁) fun x ↦ StrongDual 𝕜 (E₁ x)) (x : B) (v : E₁ x)
    (w : E₂ x) : contractLeft φ x (v ⊗ₜ[𝕜] w) = φ x v • w := by
  simp [contractLeft]

private theorem continuous_contractLeft
    (φ : ContinuousSection 𝕜 (StrongDual 𝕜 F₁) fun x ↦ StrongDual 𝕜 (E₁ x)) :
    Continuous fun x ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F₁ F₂ →L[𝕜] F₂)
      (E := fun x ↦ E₁ x ⊗[𝕜] E₂ x →L[𝕜] E₂ x) x (contractLeft φ x) := by
  refine (continuous_bundleTensorLift_iff _).2 <| (continuous_hom_bundle_iff _).2 ?_
  have hid : Continuous fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₂) (E := fun x ↦ E₂ x →L[𝕜] E₂ x) x
      (.id 𝕜 (E₂ x)) := (continuous_hom_bundle_iff _).2 continuous_id
  have hφ : Continuous fun p : TotalSpace F₁ E₁ ↦ φ p.proj p.snd :=
    continuous_hom_trivial_iff.1 φ.continuous
  simpa using hφ.smul_totalSpace (hid.comp (FiberBundle.continuous_proj F₁ E₁))

end Contraction

/-- **Bijectivity from an expansion of the vectors of `E₁`.** If finitely many sections `s i` of
`E₁` and `φ i` of its dual satisfy `∑ i, φ i x v • s i x = v` for every vector `v` of every fibre,
then the comparison map `Γ(E₁) ⊗[C(B, 𝕜)] Γ(E₂) → Γ(E₁ ⊗ E₂)` is bijective. The base is
arbitrary. -/
theorem tensorProductMap_bijective_of_sum_smul_apply_eq {ι : Type*} [Fintype ι]
    (s : ι → ContinuousSection 𝕜 F₁ E₁)
    (φ : ι → ContinuousSection 𝕜 (StrongDual 𝕜 F₁) fun x ↦ StrongDual 𝕜 (E₁ x))
    (h : ∀ x (v : E₁ x), ∑ i, φ i x v • s i x = v) :
    Function.Bijective (tensorProductMap 𝕜 F₁ F₂ E₁ E₂) := by
  have := VectorBundle.isTopologicalAddGroup 𝕜 F₂ E₂
  have := VectorBundle.continuousSMul 𝕜 F₂ E₂
  let c (i : ι) := fiberwiseMap (contractLeft (E₂ := E₂) (φ i)) fun t ht ↦
    (continuous_contractLeft (F₂ := F₂) (φ i)).clm_bundle_apply ht
  -- The inverse `t ↦ ∑ i, s i ⊗ₜ c i t`.
  let L : (ContinuousSection 𝕜 (ProjectiveTensor 𝕜 F₁ F₂) fun x ↦ E₁ x ⊗[𝕜] E₂ x) →ₗ[C(B, 𝕜)]
      ContinuousSection 𝕜 F₁ E₁ ⊗[C(B, 𝕜)] ContinuousSection 𝕜 F₂ E₂ :=
    ∑ i, (TensorProduct.mk C(B, 𝕜) _ _ (s i)).comp (c i)
  refine ⟨Function.LeftInverse.injective (g := L) fun z ↦ ?_,
    Function.RightInverse.surjective (g := L) fun t ↦ ext fun x ↦ ?_⟩
  · -- On `r ⊗ₜ t`, move the scalar functions `φ i · r` across the tensor product.
    suffices L.comp (tensorProductMap 𝕜 F₁ F₂ E₁ E₂) = .id from congr($this z)
    refine TensorProduct.ext' fun r t ↦ ?_
    let f (i : ι) : C(B, 𝕜) := ⟨fun x ↦ φ i x (r x), Trivial.continuous_section_iff.1
      ((φ i).continuous.clm_bundle_apply r.continuous)⟩
    have hf (i) : c i (tmul r t) = f i • t := ext fun x ↦ by simp [c, f, contractLeft_tmul]
    have hr : ∑ i, f i • s i = r := ext fun x ↦ by simpa [f] using h x (r x)
    simp [L, hf, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, hr]
  · -- In the fibre over `x` this is the expansion of the first factor.
    have hid (z : E₁ x ⊗[𝕜] E₂ x) : ∑ i, s i x ⊗ₜ[𝕜] contractLeft (φ i) x z = z := by
      induction z using TensorProduct.inductionOn with
      | add u w hu hw => simp [TensorProduct.tmul_add, Finset.sum_add_distrib, hu, hw]
      | tmul v w => simp only [contractLeft_tmul, ← TensorProduct.smul_tmul,
          ← TensorProduct.sum_tmul, h]
    simpa [L, c] using hid (t x)

section Compact

variable [NormedAlgebra ℝ 𝕜] [CompactSpace B] [NormalSpace B]

variable (𝕜 F₁ F₂ E₁ E₂)

/-- For real or complex vector bundles over a compact normal base, the comparison map
`Γ(E₁) ⊗[C(B, 𝕜)] Γ(E₂) → Γ(E₁ ⊗ E₂)` is bijective. -/
theorem tensorProductMap_bijective : Function.Bijective (tensorProductMap 𝕜 F₁ F₂ E₁ E₂) :=
  let ⟨_, s, φ, h⟩ := exists_sum_smul_apply_eq 𝕜 F₁ E₁
  tensorProductMap_bijective_of_sum_smul_apply_eq s φ h

/-- **Sections of a tensor product.** For real or complex vector bundles over a compact normal
base, the module of continuous sections of `E₁ ⊗ E₂` is the tensor product over `C(B, 𝕜)` of the
modules of continuous sections of `E₁` and `E₂`, by the comparison map
`TauCeti.ContinuousSection.tensorProductMap`. -/
def tensorEquiv : ContinuousSection 𝕜 F₁ E₁ ⊗[C(B, 𝕜)] ContinuousSection 𝕜 F₂ E₂ ≃ₗ[C(B, 𝕜)]
    ContinuousSection 𝕜 (ProjectiveTensor 𝕜 F₁ F₂) fun x ↦ E₁ x ⊗[𝕜] E₂ x :=
  LinearEquiv.ofBijective _ (tensorProductMap_bijective 𝕜 F₁ F₂ E₁ E₂)

@[simp]
theorem coe_tensorEquiv : (tensorEquiv 𝕜 F₁ F₂ E₁ E₂ : _ →ₗ[C(B, 𝕜)] _) =
    tensorProductMap 𝕜 F₁ F₂ E₁ E₂ :=
  LinearMap.ext fun _ ↦ by simp [tensorEquiv]

/-- For real or complex vector bundles over a compact normal base, the fibrewise tensor products of
continuous sections generate the module of continuous sections of the tensor-product bundle. -/
theorem span_range_tmul_eq_top :
    Submodule.span C(B, 𝕜) (Set.range fun p : ContinuousSection 𝕜 F₁ E₁ ×
      ContinuousSection 𝕜 F₂ E₂ ↦ tmul p.1 p.2) = ⊤ := by
  rw [← LinearMap.range_eq_top.2 (tensorProductMap_bijective 𝕜 F₁ F₂ E₁ E₂).2, ← Submodule.map_top,
    ← TensorProduct.span_tmul_eq_top, Submodule.map_span]
  congr 1
  ext
  simp

variable {𝕜 F₁ F₂ E₁ E₂}

theorem tensorEquiv_apply (z : ContinuousSection 𝕜 F₁ E₁ ⊗[C(B, 𝕜)] ContinuousSection 𝕜 F₂ E₂) :
    tensorEquiv 𝕜 F₁ F₂ E₁ E₂ z = tensorProductMap 𝕜 F₁ F₂ E₁ E₂ z :=
  congr($(coe_tensorEquiv 𝕜 F₁ F₂ E₁ E₂) z)

@[simp]
theorem tensorEquiv_tmul (s : ContinuousSection 𝕜 F₁ E₁) (t : ContinuousSection 𝕜 F₂ E₂) :
    tensorEquiv 𝕜 F₁ F₂ E₁ E₂ (s ⊗ₜ[C(B, 𝕜)] t) = tmul s t := by
  simp [tensorEquiv_apply]

@[simp]
theorem tensorEquiv_symm_tmul (s : ContinuousSection 𝕜 F₁ E₁) (t : ContinuousSection 𝕜 F₂ E₂) :
    (tensorEquiv 𝕜 F₁ F₂ E₁ E₂).symm (tmul s t) = s ⊗ₜ[C(B, 𝕜)] t := by
  simp [LinearEquiv.symm_apply_eq]

end Compact

/-! ### Naturality, symmetry and associativity -/

section Naturality

variable {F₁' F₂' : Type*} [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁'] [FiniteDimensional 𝕜 F₁']
  [NormedAddCommGroup F₂'] [NormedSpace 𝕜 F₂'] [FiniteDimensional 𝕜 F₂'] {E₁' E₂' : B → Type*}
  [∀ x, AddCommGroup (E₁' x)] [∀ x, Module 𝕜 (E₁' x)] [∀ x, TopologicalSpace (E₁' x)]
  [∀ x, IsTopologicalAddGroup (E₁' x)] [∀ x, ContinuousSMul 𝕜 (E₁' x)]
  [TopologicalSpace (TotalSpace F₁' E₁')] [FiberBundle F₁' E₁'] [VectorBundle 𝕜 F₁' E₁']
  [∀ x, AddCommGroup (E₂' x)] [∀ x, Module 𝕜 (E₂' x)] [∀ x, TopologicalSpace (E₂' x)]
  [∀ x, IsTopologicalAddGroup (E₂' x)] [∀ x, ContinuousSMul 𝕜 (E₂' x)]
  [TopologicalSpace (TotalSpace F₂' E₂')] [FiberBundle F₂' E₂'] [VectorBundle 𝕜 F₂' E₂']
  [∀ x, TopologicalSpace (E₁' x ⊗[𝕜] E₂' x)] [∀ x, IsModuleTopology 𝕜 (E₁' x ⊗[𝕜] E₂' x)]

/-- **Naturality of the comparison map.** For bundle maps `f : E₁ → E₁'` and `g : E₂ → E₂'`, given
as continuous sections of the Hom bundles, transport along `f ⊗ g` corresponds to the tensor product
of transport along `f` and transport along `g`. -/
theorem tensorProductMap_comp_map {f : ∀ x, E₁ x →L[𝕜] E₁' x} {g : ∀ x, E₂ x →L[𝕜] E₂' x}
    (hf : Continuous fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₁') (E := fun x ↦ E₁ x →L[𝕜] E₁' x) x (f x))
    (hg : Continuous fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₂') (E := fun x ↦ E₂ x →L[𝕜] E₂' x) x
      (g x)) :
    (tensorProductMap 𝕜 F₁' F₂' E₁' E₂').comp
        (TensorProduct.map (fiberwiseMap f fun _ hs ↦ hf.clm_bundle_apply hs)
          (fiberwiseMap g fun _ hs ↦ hg.clm_bundle_apply hs)) =
      (fiberwiseMap (bundleTensorMap f g) fun _ hs ↦
        (continuous_bundleTensorMap hf hg).clm_bundle_apply hs).comp
        (tensorProductMap 𝕜 F₁ F₂ E₁ E₂) :=
  TensorProduct.ext' fun _ _ ↦ ext fun _ ↦ by simp

end Naturality

section Comm

variable [∀ x, TopologicalSpace (E₂ x ⊗[𝕜] E₁ x)] [∀ x, IsModuleTopology 𝕜 (E₂ x ⊗[𝕜] E₁ x)]

variable (𝕜 F₁ F₂ E₁ E₂) in
/-- The comparison map carries the symmetry of the tensor product of modules to transport along the
symmetry `E₁ ⊗ E₂ → E₂ ⊗ E₁` of the tensor product of bundles. -/
theorem tensorProductMap_comp_comm :
    (tensorProductMap 𝕜 F₂ F₁ E₂ E₁).comp (TensorProduct.comm C(B, 𝕜) _ _).toLinearMap =
      (fiberwiseMap (fun x ↦ (bundleTensorCommEquiv x).toContinuousLinearMap) fun _ hs ↦
        continuous_bundleTensorCommEquiv.clm_bundle_apply hs).comp
        (tensorProductMap 𝕜 F₁ F₂ E₁ E₂) :=
  TensorProduct.ext' fun _ _ ↦ ext fun _ ↦ by simp

end Comm

section Assoc

variable {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] [FiniteDimensional 𝕜 F₃]
  {E₃ : B → Type*} [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)] [∀ x, TopologicalSpace (E₃ x)]
  [TopologicalSpace (TotalSpace F₃ E₃)] [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]
  [∀ x, TopologicalSpace (E₂ x ⊗[𝕜] E₃ x)] [∀ x, IsModuleTopology 𝕜 (E₂ x ⊗[𝕜] E₃ x)]
  [∀ x, TopologicalSpace ((E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x)]
  [∀ x, IsModuleTopology 𝕜 ((E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x)]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x))]
  [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x))]

variable (𝕜 F₁ F₂ F₃ E₁ E₂ E₃) in
/-- The iterated comparison maps carry the associativity of the tensor product of modules to
transport along the associativity `(E₁ ⊗ E₂) ⊗ E₃ → E₁ ⊗ (E₂ ⊗ E₃)` of the tensor product of
bundles. -/
theorem tensorProductMap_comp_assoc :
    ((tensorProductMap 𝕜 F₁ (ProjectiveTensor 𝕜 F₂ F₃) E₁ fun x ↦ E₂ x ⊗[𝕜] E₃ x).comp
        ((tensorProductMap 𝕜 F₂ F₃ E₂ E₃).lTensor _)).comp
        (TensorProduct.assoc C(B, 𝕜) _ _ _).toLinearMap =
      ((fiberwiseMap (fun x ↦ (bundleTensorAssocEquiv x).toContinuousLinearMap) fun _ hs ↦
        continuous_bundleTensorAssocEquiv.clm_bundle_apply hs).comp
        (tensorProductMap 𝕜 (ProjectiveTensor 𝕜 F₁ F₂) F₃ (fun x ↦ E₁ x ⊗[𝕜] E₂ x) E₃)).comp
        ((tensorProductMap 𝕜 F₁ F₂ E₁ E₂).rTensor _) :=
  TensorProduct.ext_threefold fun _ _ _ ↦ ext fun _ ↦ by simp

end Assoc

end ContinuousSection

end TauCeti
