/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.ContinuousMap.StarOrdered
public import TauCeti.Analysis.CStarAlgebra.Module.Full
public import TauCeti.Topology.VectorBundle.ContinuousSection
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.Topology.ContinuousMap.Ideals
import TauCeti.Analysis.InnerProductSpace.Gram.RowSum
import TauCeti.Topology.VectorBundle.ContinuousSection.Span

/-!
# The Hilbert `C(B)`-module of continuous sections of a Hermitian vector bundle

Let `E` be a vector bundle over `B` whose fibres are inner product spaces with a continuous norm
(`TauCeti.ContinuousFiberNorm`), for instance a Hermitian vector bundle. The fibrewise inner product
`x ↦ ⟪s x, t x⟫` of two continuous sections is a continuous function on `B`, and over a compact base
this `C(B, ℂ)`-valued inner product makes the continuous sections a Hilbert C⋆-module over
`C(B, ℂ)`, whose norm `‖⟪s, s⟫‖ ^ (1 / 2)` is the sup norm.

Over a compact Hausdorff base this module is full, that is the inner products span a dense ideal of
`C(B, ℂ)`, if and only if no fibre of `E` is zero. Indeed a closed ideal of `C(B, ℂ)` is proper if
and only if all of its elements vanish at a common point, and every vector of a fibre is the value
of a continuous section.

## Main definitions

* The instances `Inner C(B, 𝕜) (TauCeti.ContinuousSection 𝕜 F E)` and
  `CStarModule C(B, ℂ) (TauCeti.ContinuousSection ℂ F E)`.

## Main results

* `TauCeti.ContinuousSection.inner_apply`: the inner product of sections is computed fibrewise.
* `TauCeti.ContinuousSection.norm_inner_self_apply`: the absolute value of `⟪s, s⟫` at `x` is
  `‖s x‖ ^ 2`.
* `TauCeti.ContinuousSection.isFull_iff_forall_nontrivial`: the module of continuous sections is
  full if and only if every fibre is nonzero.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

noncomputable section

open Bundle
open scoped ComplexOrder InnerProductSpace

namespace TauCeti.ContinuousSection

section Inner

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]

/-- The `C(B, 𝕜)`-valued inner product `x ↦ ⟪s x, t x⟫` of two continuous sections. -/
instance : Inner C(B, 𝕜) (ContinuousSection 𝕜 F E) where
  inner s t := ⟨fun x ↦ ⟪s x, t x⟫_𝕜, s.continuous.inner_bundle_of_continuousFiberNorm t.continuous⟩

/-- The inner product of two continuous sections is computed fibrewise. -/
@[simp]
theorem inner_apply (s t : ContinuousSection 𝕜 F E) (x : B) :
    inner C(B, 𝕜) s t x = ⟪s x, t x⟫_𝕜 :=
  (rfl)

/-- The inner product of a continuous section with itself has absolute value `‖s x‖ ^ 2` at `x`. -/
theorem norm_inner_self_apply (s : ContinuousSection 𝕜 F E) (x : B) :
    ‖inner C(B, 𝕜) s s x‖ = ‖s x‖ ^ 2 := by
  rw [inner_apply, norm_inner_self_eq_norm_sq]

end Inner

variable {B F : Type*} [TopologicalSpace B] [CompactSpace B] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E]
  [VectorBundle ℂ F E] [ContinuousFiberNorm F E]

/-- **The continuous sections of a Hermitian vector bundle** over a compact base form a Hilbert
C⋆-module over `C(B, ℂ)`, for the fibrewise inner product and the sup norm. -/
instance : CStarModule C(B, ℂ) (ContinuousSection ℂ F E) where
  inner_add_right := ContinuousMap.ext fun x ↦ by simp [_root_.inner_add_right]
  inner_self_nonneg := ContinuousMap.le_def.2 fun x ↦ by simp
  inner_self {s} := by
    simp [ContinuousMap.ext_iff, ContinuousSection.ext_iff]
  inner_smul_right := ContinuousMap.ext fun x ↦ by simp [_root_.inner_smul_right]
  inner_smul_right_complex := ContinuousMap.ext fun x ↦ by simp [_root_.inner_smul_right]
  star_inner s t := ContinuousMap.ext fun x ↦ by simp
  norm_eq_sqrt_norm_inner_self s := by
    refine le_antisymm ((norm_le_iff (Real.sqrt_nonneg _)).2 fun x ↦ Real.le_sqrt_of_sq_le ?_)
      (Real.sqrt_le_left (norm_nonneg s) |>.2 <|
        (ContinuousMap.norm_le _ (sq_nonneg _)).2 fun x ↦ ?_)
    · exact (norm_inner_self_apply s x).symm.trans_le ((inner C(B, ℂ) s s).norm_coe_le_norm x)
    · rw [norm_inner_self_apply]
      gcongr
      exact s.norm_apply_le x

/-- **Fullness.** Over a compact Hausdorff base, the Hilbert `C(B, ℂ)`-module of continuous sections
of a Hermitian vector bundle is full if and only if every fibre is nonzero. -/
theorem isFull_iff_forall_nontrivial [T2Space B] :
    CStarModule.IsFull C(B, ℂ) (ContinuousSection ℂ F E) ↔ ∀ x, Nontrivial (E x) := by
  rw [CStarModule.isFull_iff_innerIdeal_eq_top]
  set J := CStarModule.innerIdeal C(B, ℂ) (ContinuousSection ℂ F E)
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · -- Over a zero fibre all inner products vanish, hence so does every function in their ideal.
    by_contra hx
    rw [not_nontrivial_iff_subsingleton] at hx
    let K : TwoSidedIdeal C(B, ℂ) := .ker (FunLike.evalRingHom C(B, ℂ) x)
    have hK {f : C(B, ℂ)} : f ∈ K ↔ f x = 0 := TwoSidedIdeal.mem_ker _
    have : IsClosed (K : Set C(B, ℂ)) := by
      convert isClosed_singleton.preimage (continuous_eval_const (F := C(B, ℂ)) x)
      exact Set.ext fun f ↦ hK
    have hle : J ≤ K := CStarModule.innerIdeal_le_iff.2 fun s t ↦ hK.2 <| by
      simp [Subsingleton.elim (s x) 0]
    exact one_ne_zero (hK.1 (hle (h ▸ TwoSidedIdeal.mem_top _ : (1 : C(B, ℂ)) ∈ J)))
  · -- The closed ideal `J` consists of the functions vanishing where all of its elements do.
    have hJ : IsClosed (J.asIdeal : Set C(B, ℂ)) := CStarModule.isClosed_innerIdeal
    have huniv : ContinuousMap.setOfIdeal J.asIdeal = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : E x)
      obtain ⟨s, rfl⟩ := exists_apply_eq (F := F) ℂ v
      exact ContinuousMap.mem_setOfIdeal.2
        ⟨_, TwoSidedIdeal.mem_asIdeal.2 (CStarModule.inner_mem_innerIdeal s s), by simpa using hv⟩
    refine eq_top_iff.2 fun f _ ↦ TwoSidedIdeal.mem_asIdeal.1 ?_
    rw [← ContinuousMap.idealOfSet_ofIdeal_isClosed hJ, huniv]
    simp [ContinuousMap.mem_idealOfSet]

end TauCeti.ContinuousSection
