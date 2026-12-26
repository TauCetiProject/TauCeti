/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Topology.DenseEmbedding

/-!
# Completions of continuous semilinear maps and equivalences

A continuous semilinear map between uniform additive groups extends to completions (`completion`
and `fromCompletion`), preserving equivariance for any auxiliary uniformly continuous scalar
actions (`ContinuousLinearMap.completion_smul` and `ContinuousLinearMap.fromCompletion_smul`),
and reflecting it (`completion_smul_iff`, `fromCompletion_smul_iff`). `fromCompletion` is
characterized by `ContinuousLinearMap.comp_toComplL_eq_iff`. Continuous semilinear maps from a
completion to a Hausdorff module are determined on the original module
(`ContinuousLinearMap.ext_completion`).
Subtraction of continuous semilinear maps between uniform modules commutes with extension to the
separated completions (`ContinuousLinearMap.completion_sub`). Extending a compact operator into a
complete Hausdorff space to the completion of its domain preserves compactness
(`IsCompactOperator.fromCompletion`).

A continuous semilinear equivalence of uniform additive groups extends to their separated
completions (`ContinuousLinearEquiv.completion`) by completing its forward and inverse continuous
semilinear maps using Mathlib's `ContinuousLinearMap.completion`. No separation or completeness
assumption on the original spaces is needed.
A continuous linear map that is inducing with dense range also extends to an equivalence of
completions (`ContinuousLinearEquiv.completionOfIsDenseInducing`), and a complete Hausdorff module
is its own completion (`UniformSpace.Completion.continuousLinearEquivSelf`).

A semilinear map `f : V → F` into a complete Hausdorff module extends along a linear map `e : V → E`
with dense range to a unique continuous semilinear map, if `f v` tends to zero as `e v` does
(`LinearMap.existsUnique_continuousLinearMap_extension`). Here `V` needs no topology.
-/

public section

open Filter Topology UniformSpace

namespace ContinuousLinearMap

section Ext

variable {R S E F : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
  [Module R E] [UniformContinuousConstSMul R E]
  [AddCommMonoid F] [Module S F] [TopologicalSpace F] [T2Space F]

/-- Continuous semilinear maps from a completion to a Hausdorff module agree if they agree on the
original module. -/
theorem ext_completion {f g : Completion E →SL[σ] F} (h : ∀ x : E, f x = g x) : f = g :=
  DFunLike.coe_injective (Completion.ext f.continuous g.continuous h)

end Ext

section Sub

variable {R S E F : Type*} [Ring R] [Ring S]
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F]
  [Module R E] [UniformContinuousConstSMul R E]
  [Module S F] [UniformContinuousConstSMul S F]
  {σ : R →+* S}

/-- Completing a difference of continuous semilinear maps is the difference of their
completions. -/
@[simp]
theorem completion_sub (f g : E →SL[σ] F) : (f - g).completion = f.completion - g.completion := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (f - g).completion.continuous (f.completion - g.completion).continuous
  | ih x => simp [← Completion.coe_sub]

end Sub

section SMul

variable {R S A B α β : Type*} [UniformSpace α] [AddCommGroup α] [IsUniformAddGroup α]
  [Semiring S] [Module S α] [UniformContinuousConstSMul S α]
  [Semiring R] [UniformSpace β] [AddCommGroup β] [IsUniformAddGroup β]
  [Module R β] [UniformContinuousConstSMul R β] {σ : S →+* R}

/-- Extending a continuous semilinear map to completions preserves equivariance between auxiliary
uniformly continuous scalar actions. -/
theorem completion_smul [SMul A α] [UniformContinuousConstSMul A α]
    [SMul B β] [UniformContinuousConstSMul B β]
    (f : α →SL[σ] β) {a : A} {b : B} (hf : ∀ x : α, f (a • x) = b • f x) (z : Completion α) :
    f.completion (a • z) = b • f.completion z :=
  Completion.induction_on z
    (isClosed_eq (f.completion.continuous.comp (continuous_const_smul a))
      ((continuous_const_smul b).comp f.completion.continuous))
    fun x ↦ by rw [← Completion.coe_smul, completion_apply_coe, hf, Completion.coe_smul,
      completion_apply_coe]

/-- Extending a continuous semilinear map into a complete Hausdorff group from the completion of its
domain preserves equivariance between auxiliary scalar actions. -/
theorem fromCompletion_smul [T0Space β] [CompleteSpace β]
    [SMul A α] [UniformContinuousConstSMul A α] [SMul B β] [ContinuousConstSMul B β]
    (f : α →SL[σ] β) {a : A} {b : B} (hf : ∀ x : α, f (a • x) = b • f x) (z : Completion α) :
    f.fromCompletion (a • z) = b • f.fromCompletion z :=
  Completion.induction_on z
    (isClosed_eq (f.fromCompletion.continuous.comp (continuous_const_smul a))
      ((continuous_const_smul b).comp f.fromCompletion.continuous))
    fun x ↦ by rw [← Completion.coe_smul, fromCompletion_apply_coe, hf, fromCompletion_apply_coe]

/-- For a separated codomain `β`, `f.completion` intertwines an `A`-action with a `B`-action along
`ψ : A → B` if and only if `f` does. -/
theorem completion_smul_iff [T0Space β] [SMul A α] [UniformContinuousConstSMul A α]
    [SMul B β] [UniformContinuousConstSMul B β] (ψ : A → B) (f : α →SL[σ] β) :
    (∀ (a : A) (z : Completion α), f.completion (a • z) = ψ a • f.completion z) ↔
      ∀ (a : A) (x : α), f (a • x) = ψ a • f x :=
  ⟨fun h a x ↦ Completion.coe_injective β <| by
      rw [Completion.coe_smul, ← completion_apply_coe, ← completion_apply_coe, ← h,
        Completion.coe_smul],
    fun h a ↦ f.completion_smul (h a)⟩

/-- `f.fromCompletion` intertwines an `A`-action with a `B`-action along `ψ : A → B` if and only if
`f` does. -/
theorem fromCompletion_smul_iff [T0Space β] [CompleteSpace β]
    [SMul A α] [UniformContinuousConstSMul A α] [SMul B β] [ContinuousConstSMul B β]
    (ψ : A → B) (f : α →SL[σ] β) :
    (∀ (a : A) (z : Completion α), f.fromCompletion (a • z) = ψ a • f.fromCompletion z) ↔
      ∀ (a : A) (x : α), f (a • x) = ψ a • f x :=
  ⟨fun h a x ↦ by simpa only [← Completion.coe_smul, fromCompletion_apply_coe] using h a x,
    fun h a ↦ f.fromCompletion_smul (h a)⟩

/-- Universal property of `Completion α` for continuous semilinear maps into a complete separated
module `β`: `g ∘ toComplL = f` if and only if `g = f.fromCompletion`. -/
theorem comp_toComplL_eq_iff [T0Space β] [CompleteSpace β]
    (f : α →SL[σ] β) (g : Completion α →SL[σ] β) :
    g.comp (Completion.toComplL (S := S)) = f ↔ g = f.fromCompletion :=
  ⟨fun h ↦ (f.fromCompletion_unique g fun x ↦ (DFunLike.congr_fun h x).symm).symm,
    fun h ↦ by ext x; simp [h]⟩

end SMul

end ContinuousLinearMap

namespace IsCompactOperator

variable {R S α β : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  [UniformSpace α] [AddCommGroup α] [IsUniformAddGroup α] [Module R α]
  [UniformContinuousConstSMul R α]
  [UniformSpace β] [AddCommGroup β] [IsUniformAddGroup β] [Module S β]
  [UniformContinuousConstSMul S β] [T0Space β] [CompleteSpace β]

/-- Extending a compact operator into a complete Hausdorff space to the completion of its domain
gives a compact operator. -/
theorem fromCompletion {f : α →SL[σ] β} (hf : IsCompactOperator f) :
    IsCompactOperator f.fromCompletion := by
  obtain ⟨K, hK, hKf⟩ := hf
  refine ⟨K, hK, ?_⟩
  rw [← Completion.coe_zero]
  refine Completion.isDenseInducing_coe.preimage_mem_nhds_of_isClosed
    f.fromCompletion.continuous hK.isClosed ?_
  simpa only [Function.comp_def, ContinuousLinearMap.fromCompletion_apply_coe] using hKf

end IsCompactOperator

namespace LinearMap

variable {R S V E F : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  [AddCommGroup V] [Module R V]
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [Module R E] [ContinuousConstSMul R E]
  [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F] [Module S F] [ContinuousConstSMul S F]
  [CompleteSpace F] [T2Space F]

/-- **Extension by continuity along a linear map with dense range.** Let `e : V → E` be a linear map
with dense range, and `f : V → F` a semilinear map into a complete Hausdorff module such that `f v`
tends to zero as `e v` does. Then there is a unique continuous semilinear map `g : E → F` with
`g (e v) = f v` for every `v`. -/
theorem existsUnique_continuousLinearMap_extension (f : V →ₛₗ[σ] F) (e : V →ₗ[R] E)
    (he : DenseRange e) (hf : Tendsto f (comap e (𝓝 0)) (𝓝 0)) :
    ∃! g : E →SL[σ] F, ∀ v, g (e v) = f v := by
  -- Give `V` the uniform structure induced from `E`, for which `f` is continuous.
  let : UniformSpace V := .comap e inferInstance
  have : IsUniformAddGroup V := .comap e
  have hfc : Continuous f :=
    continuous_of_tendsto_nhds_zero f <| by rwa [nhds_induced, map_zero]
  let e' : V →L[R] E := ⟨e, continuous_induced_dom⟩
  let f' : V →SL[σ] F := ⟨f, hfc⟩
  refine ⟨f'.extend e', f'.extend_eq (e := e') he ⟨rfl⟩, fun g hg ↦ ?_⟩
  exact (f'.extend_unique (e := e') he ⟨rfl⟩ g (ContinuousLinearMap.ext hg)).symm

end LinearMap

namespace ContinuousLinearEquiv

variable {R S E F : Type*} [Semiring R] [Semiring S]
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F]
  [Module R E] [UniformContinuousConstSMul R E]
  [Module S F] [UniformContinuousConstSMul S F]
  {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ] [RingHomInvPair τ σ]

/-- Extend a continuous semilinear equivalence to the separated completions. -/
noncomputable def completion (e : E ≃SL[σ] F) : Completion E ≃SL[σ] Completion F := by
  let f := e.toContinuousLinearMap.completion
  let g := e.symm.toContinuousLinearMap.completion
  refine ContinuousLinearEquiv.ofContinuousLinearMap f g ?_ ?_
  · exact ContinuousLinearMap.ext_completion fun x ↦ by simp [f, g]
  · exact ContinuousLinearMap.ext_completion fun x ↦ by simp [f, g]

/-- On the original space, the completed equivalence agrees with the original equivalence. -/
@[simp]
theorem completion_apply_coe (e : E ≃SL[σ] F) (x : E) : e.completion x = e x :=
  e.toContinuousLinearMap.completion_apply_coe x

/-- The completed equivalence has the same underlying function as the completed linear map. -/
theorem coe_completion (e : E ≃SL[σ] F) :
    (e.completion : Completion E → Completion F) = e.toContinuousLinearMap.completion := by
  rfl

/-- Completing an equivalence commutes with taking its inverse. -/
@[simp]
theorem completion_symm (e : E ≃SL[σ] F) : e.completion.symm = e.symm.completion := by
  rfl

section DenseRange

variable {R E F : Type*} [Semiring R]
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F]
  [Module R E] [UniformContinuousConstSMul R E]
  [Module R F] [UniformContinuousConstSMul R F]

/-- A continuous linear map that is inducing with dense range extends to an equivalence of the
separated completions. -/
noncomputable def completionOfIsDenseInducing (f : E →L[R] F) (hf : IsDenseInducing f) :
    Completion E ≃L[R] Completion F :=
  have hu : IsUniformInducing f := AddMonoidHom.isUniformInducing_of_isInducing hf.isInducing
  let g : F →L[R] Completion E := (Completion.toComplL (S := R)).extend f
  have hg (x : E) : g (f x) = x := by simp [g, ContinuousLinearMap.extend_eq _ hf.dense hu]
  .ofContinuousLinearMap f.completion g.fromCompletion
    (ContinuousLinearMap.ext_completion <| congr_fun <|
      hf.dense.equalizer (by fun_prop) (by fun_prop) <| funext fun x ↦ by simp [hg])
    (ContinuousLinearMap.ext_completion fun x ↦ by simp [hg])

/-- The equivalence of completions given by an inducing map with dense range is the completion of
that map. -/
theorem completionOfIsDenseInducing_apply (f : E →L[R] F) (hf : IsDenseInducing f)
    (x : Completion E) : completionOfIsDenseInducing f hf x = f.completion x := by
  simp [completionOfIsDenseInducing]

/-- On the original space, the equivalence of completions given by an inducing map with dense range
agrees with that map. -/
@[simp]
theorem completionOfIsDenseInducing_apply_coe (f : E →L[R] F) (hf : IsDenseInducing f)
    (x : E) : completionOfIsDenseInducing f hf x = f x := by
  simp [completionOfIsDenseInducing_apply]

/-- The inverse of the equivalence of completions given by an inducing map `f` with dense range
sends `f x` to `x`. -/
@[simp]
theorem completionOfIsDenseInducing_symm_apply_coe (f : E →L[R] F) (hf : IsDenseInducing f)
    (x : E) : (completionOfIsDenseInducing f hf).symm (f x : F) = x := by
  rw [ContinuousLinearEquiv.symm_apply_eq, completionOfIsDenseInducing_apply_coe]

end DenseRange

end ContinuousLinearEquiv

namespace UniformSpace.Completion

variable (R E : Type*) [Semiring R] [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
  [Module R E] [UniformContinuousConstSMul R E] [CompleteSpace E] [T0Space E]

/-- A complete Hausdorff module is its own completion. This is the continuous linear version of
`UniformSpace.Completion.UniformCompletion.completeEquivSelf`. -/
noncomputable def continuousLinearEquivSelf : Completion E ≃L[R] E :=
  .ofContinuousLinearMap (ContinuousLinearMap.id R E).fromCompletion toComplL
    (by ext; simp)
    (ContinuousLinearMap.ext_completion (by simp))

variable {E}

/-- The equivalence of the completion of a complete Hausdorff module with the module is the identity
on the module. -/
@[simp]
theorem continuousLinearEquivSelf_coe (x : E) : continuousLinearEquivSelf R E x = x :=
  ContinuousLinearMap.fromCompletion_apply_coe _ x

/-- The inverse of the equivalence of the completion of a complete Hausdorff module with the module
is the canonical map. -/
@[simp]
theorem continuousLinearEquivSelf_symm_apply (x : E) :
    (continuousLinearEquivSelf R E).symm x = x := by
  rw [ContinuousLinearEquiv.symm_apply_eq, continuousLinearEquivSelf_coe]

end UniformSpace.Completion
