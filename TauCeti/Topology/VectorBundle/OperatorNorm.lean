/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Operator norms in bundle coordinates

For bundles with continuous fibre norms, the operator norm of a map between fibres varies
continuously with its coefficients and the two base points. The source model fibre is
finite-dimensional so that the norm can be computed by maximizing a continuous ratio on its
unit sphere.
-/

public section

open Bundle Metric Set

namespace Bundle.Trivialization

variable {B C F G : Type*} {V : B → Type*} {W : C → Type*}
  [TopologicalSpace B] [TopologicalSpace C]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ y, NormedAddCommGroup (W y)] [∀ y, NormedSpace ℝ (W y)]
  [TopologicalSpace (TotalSpace F V)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle F V] [FiberBundle G W]

/-- The norm of a vector in trivialization coordinates is jointly continuous on the base set
and the model fibre if the fibre norm is continuous on the total space. -/
theorem continuous_norm_symmL (e : Trivialization F (π F V)) [e.IsLinear ℝ]
    (hV : Continuous (fun z : TotalSpace F V ↦ ‖z.snd‖)) :
    Continuous (fun p : e.baseSet × F ↦ ‖e.symmL ℝ p.1 p.2‖) := by
  have h := hV.continuousOn.comp e.continuousOn_symm (mapsTo_univ _ _)
  exact (h.comp_continuous (continuous_subtypeVal.prodMap continuous_id)
    (fun p ↦ ⟨p.1.property, mem_univ _⟩)).congr fun p ↦ by
      simp [e.symmL_apply p.1.property]

/-- In a pair of bundle trivializations the operator norm of a fibre map is continuous in the
source point, target point and model-space continuous linear map. -/
theorem continuous_norm_symmL_comp [FiniteDimensional ℝ F]
    (e : Trivialization F (π F V)) [e.IsLinear ℝ]
    (e' : Trivialization G (π G W)) [e'.IsLinear ℝ]
    (hV : Continuous (fun z : TotalSpace F V ↦ ‖z.snd‖))
    (hW : Continuous (fun z : TotalSpace G W ↦ ‖z.snd‖)) :
    Continuous (fun p : e.baseSet × e'.baseSet × (F →L[ℝ] G) ↦
      ‖e'.symmL ℝ p.2.1 ∘L p.2.2 ∘L e.continuousLinearMapAt ℝ p.1‖) := by
  let S := sphere (0 : F) 1
  let P := e.baseSet × e'.baseSet × (F →L[ℝ] G)
  let ratio (p : P) (v : S) := ‖e'.symmL ℝ p.2.1 (p.2.2 v)‖ / ‖e.symmL ℝ p.1 v‖
  have hne (v : S) : (v : F) ≠ 0 := by
    have hv := mem_sphere_zero_iff_norm.1 v.property
    exact fun h ↦ by simp [h] at hv
  have hden (p : P) (v : S) : 0 < ‖e.symmL ℝ p.1 v‖ := by
    rw [← e.symm_continuousLinearEquivAt_eq p.1.property]
    apply norm_pos_iff.2
    intro h
    exact hne v ((e.continuousLinearEquivAt ℝ p.1 p.1.property).symm.injective
      (h.trans (map_zero _).symm))
  have hratio : Continuous (fun q : P × S ↦ ratio q.1 q.2) :=
    ((e'.continuous_norm_symmL hW).comp
      ((continuous_fst.snd.fst).prodMk (continuous_fst.snd.snd.clm_apply
        (continuous_subtypeVal.comp continuous_snd)))).div
      ((e.continuous_norm_symmL hV).comp
        (continuous_fst.fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
      (fun q ↦ (hden q.1 q.2).ne')
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  apply (isCompact_univ.continuous_sSup (f := ratio) hratio).congr
  intro p
  let A := e'.symmL ℝ p.2.1 ∘L p.2.2 ∘L e.continuousLinearMapAt ℝ p.1
  have hA (v : F) : A (e.symmL ℝ p.1 v) = e'.symmL ℝ p.2.1 (p.2.2 v) := by
    simp only [A, ContinuousLinearMap.comp_apply, e.continuousLinearMapAt_symmL p.1.property]
  have hle (v : S) : ratio p v ≤ ‖A‖ := by
    dsimp only [ratio]
    rw [← hA v]
    exact (div_le_iff₀ (hden p v)).2 (A.le_opNorm _)
  have hbound : BddAbove (ratio p '' univ) := ⟨‖A‖, by rintro _ ⟨v, -, rfl⟩; exact hle v⟩
  refine le_antisymm (Real.sSup_le (by rintro _ ⟨v, -, rfl⟩; exact hle v) (norm_nonneg _)) ?_
  refine A.opNorm_le_bound (Real.sSup_nonneg (by rintro _ ⟨v, -, rfl⟩; positivity))
    (fun w ↦ ?_)
  by_cases hw : w = 0
  · simp [hw]
  let u := e.continuousLinearMapAt ℝ p.1 w
  have hu : u ≠ 0 := by
    intro h
    apply hw
    simpa only [u, e.symmL_continuousLinearMapAt p.1.property, map_zero] using
      congrArg (e.symmL ℝ p.1) h
  let v : S := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.2 (by simp [norm_smul, hu])⟩
  have hvec : e.symmL ℝ p.1 v = ‖u‖⁻¹ • w := by
    simp only [v, map_smul, u, e.symmL_continuousLinearMapAt p.1.property]
  have htest := (div_le_iff₀ (hden p v)).1 (le_csSup hbound (mem_image_of_mem _ (mem_univ v)))
  simp only [← hA v, hvec, map_smul, norm_smul, mul_left_comm (sSup _)] at htest
  exact le_of_mul_le_mul_left htest (norm_pos_iff.2 (inv_ne_zero (norm_ne_zero_iff.2 hu)))

end Bundle.Trivialization

section

variable {𝕜 B C F G : Type*} [NontriviallyNormedField 𝕜] {V : B → Type*} {W : C → Type*}
  [TopologicalSpace B] [TopologicalSpace C]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ y, TopologicalSpace (W y)] [∀ y, AddCommGroup (W y)] [∀ y, Module 𝕜 (W y)]
  [TopologicalSpace (TotalSpace F V)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [FiberBundle G W] [VectorBundle 𝕜 G W]

/-- Reading a fibre map back from its coefficients in a pair of trivializations recovers that
map on the overlap of the two base sets. -/
theorem ContinuousLinearMap.symmL_comp_inCoordinates {x₀ x : B} {y₀ y : C}
    (hx : x ∈ (trivializationAt F V x₀).baseSet) (hy : y ∈ (trivializationAt G W y₀).baseSet)
    (A : V x →L[𝕜] W y) :
    (trivializationAt G W y₀).symmL 𝕜 y ∘L
      inCoordinates F V G W x₀ x y₀ y A ∘L
      (trivializationAt F V x₀).continuousLinearMapAt 𝕜 x = A := by
  ext v
  simp only [inCoordinates, comp_apply, (trivializationAt F V x₀).symmL_continuousLinearMapAt hx,
    (trivializationAt G W y₀).symmL_continuousLinearMapAt hy]

end
