/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.VectorBundle.Bilinear
import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Existence
import TauCeti.Topology.VectorBundle.Smul

/-!
# Continuous Hermitian metrics on complex vector bundles

Let `L → B` be a complex vector bundle of finite rank over a normal paracompact space. This file
shows that `L` has a continuous Hermitian metric, in the form of a continuous Riemannian metric
invariant under multiplication by `i`
(`TauCeti.exists_continuousRiemannianMetric_inner_smul_I`): such a metric is the real part of a
unique Hermitian one. It is obtained from any continuous Riemannian metric `g`
(`TauCeti.nonempty_continuousRiemannianMetric`) as `g(v, w) + g(i v, i w)`. This is the continuous
counterpart of `TauCeti.exists_contMDiffRiemannianMetric_inner_smul_I`.

The norms of this metric are complex norms on the fibres, continuous on the total space
(`TauCeti.exists_seminorm_continuous_totalSpace_and_pos`). The reduction of a complex line bundle to
a principal circle bundle uses them
(`TauCeti.exists_principalBundle_circle_associatedBundle_equiv`).

## Main results

* `TauCeti.exists_continuousRiemannianMetric_inner_smul_I`: a complex vector bundle of finite rank
  has a continuous Riemannian metric invariant under multiplication by `i`.
* `TauCeti.exists_seminorm_continuous_totalSpace_and_pos`: a complex vector bundle of finite rank
  has complex norms on its fibres that are continuous on the total space.
-/

public section

noncomputable section

open Bundle Module

namespace TauCeti

variable {B : Type*} [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {L : B → Type*} [TopologicalSpace (TotalSpace F L)] [∀ b, AddCommGroup (L b)]
  [∀ b, Module ℂ (L b)] [∀ b, TopologicalSpace (L b)] [FiberBundle F L] [VectorBundle ℂ F L]

section Metric

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [∀ b, Module ℝ (L b)]
  [∀ b, IsScalarTower ℝ ℂ (L b)]

local instance : VectorBundle ℝ F L := VectorBundle.restrictScalars ℝ ℂ F L

variable (F L) in
/-- **Existence of continuous Hermitian metrics.** A complex vector bundle of finite rank over a
normal paracompact space has a continuous Riemannian metric invariant under multiplication by `i`,
hence a compatible Hermitian metric. -/
theorem exists_continuousRiemannianMetric_inner_smul_I :
    ∃ g : ContinuousRiemannianMetric F L,
      ∀ b (v w : L b), g.inner b (Complex.I • v) (Complex.I • w) = g.inner b v w := by
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  have (b : B) : ContinuousSMul ℂ (L b) := VectorBundle.continuousSMul ℂ F L b
  have (b : B) : ContinuousSMul ℝ (L b) := IsScalarTower.continuousSMul ℂ
  have (b : B) : IsNormableSpace ℝ (L b) :=
    (VectorBundle.continuousLinearEquivAt ℝ F L b).isNormableSpace
  obtain ⟨g⟩ := nonempty_continuousRiemannianMetric (F := F) (E := L)
  let J (b : B) : L b →L[ℝ] L b := Complex.smulIEquiv (L b)
  let h (b : B) : L b →L[ℝ] L b →L[ℝ] ℝ := g.inner b + (g.inner b).bilinearComp (J b) (J b)
  have hh (b : B) (v w : L b) :
      h b v w = g.inner b v w + g.inner b (Complex.I • v) (Complex.I • w) := by simp [h, J]
  refine ⟨⟨h, fun b v w ↦ ?_, fun b v hv ↦ ?_, fun b ↦ ?_, ?_⟩, fun b v w ↦ ?_⟩
  · rw [hh, hh, g.symm b v, g.symm b (Complex.I • v)]
  · exact hh b v v ▸ add_pos_of_pos_of_nonneg (g.pos b v hv) (g.inner_self_nonneg b _)
  · refine (g.isVonNBounded b).subset fun v hv ↦ ?_
    exact (le_add_of_nonneg_right (g.inner_self_nonneg b _)).trans_lt hv
  · refine continuous_totalSpaceMk_bilinear_of_continuousOn fun x v w ↦ ?_
    have hs (v : F) : ContinuousOn
        (fun b ↦ TotalSpace.mk' F b ((trivializationAt F L x).symm b v))
        (trivializationAt F L x).baseSet :=
      (trivializationAt F L x).continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
        fun b hb ↦ ⟨hb, Set.mem_univ _⟩
    have hi (v : F) : ContinuousOn
        (fun b ↦ TotalSpace.mk' F b (Complex.I • (trivializationAt F L x).symm b v))
        (trivializationAt F L x).baseSet :=
      ((continuous_const (y := Complex.I)).smul_totalSpace continuous_id).comp_continuousOn (hs v)
    simp only [hh]
    exact (g.continuousOn_inner (hs v) (hs w)).add (g.continuousOn_inner (hi v) (hi w))
  · change h b _ _ = h b v w
    simp [hh, Complex.I_smul_I_smul, add_comm]

end Metric

variable (F L) in
/-- **Continuous Hermitian fibre norms.** The fibres of a complex vector bundle of finite rank over
a normal paracompact space have complex norms, here positive definite seminorms, that are continuous
on the total space. The proof takes the norms of the Hermitian metric of
`TauCeti.exists_continuousRiemannianMetric_inner_smul_I`. -/
theorem exists_seminorm_continuous_totalSpace_and_pos :
    ∃ ν : ∀ b, Seminorm ℂ (L b), Continuous (fun v : TotalSpace F L ↦ ν v.proj v.snd) ∧
      ∀ b (v : L b), v ≠ 0 → 0 < ν b v := by
  have (b : B) : IsTopologicalAddGroup (L b) := VectorBundle.isTopologicalAddGroup ℂ F L b
  have (b : B) : ContinuousSMul ℂ (L b) := VectorBundle.continuousSMul ℂ F L b
  have (b : B) : ContinuousSMul ℝ (L b) := IsScalarTower.continuousSMul ℂ
  let : VectorBundle ℝ F L := VectorBundle.restrictScalars ℝ ℂ F L
  obtain ⟨g, hg⟩ := exists_continuousRiemannianMetric_inner_smul_I F L
  have hν (b : B) (v : L b) : g.toRiemannianMetric.seminorm b v = √(g.inner b v v) :=
    g.toRiemannianMetric.seminorm_apply b v
  have key (b : B) (c : ℂ) (v : L b) :
      g.inner b (c • v) (c • v) = ‖c‖ ^ 2 * g.inner b v v := by
    -- `v` and `i v` are orthogonal and have the same length.
    have h₀ : g.inner b v (Complex.I • v) = 0 := by
      have := hg b v (Complex.I • v)
      rw [Complex.I_smul_I_smul, map_neg, g.symm b (Complex.I • v) v] at this
      linarith
    rw [← Complex.re_smul_add_im_smul c v, Complex.sq_norm, Complex.normSq_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hg, h₀,
      g.symm b (Complex.I • v) v]
    ring
  refine ⟨fun b ↦ .of (g.toRiemannianMetric.seminorm b) (map_add_le_add _) fun c v ↦ ?_,
    (g.continuous_inner continuous_id continuous_id).sqrt.congr fun v ↦ (hν v.proj v.snd).symm,
    fun b v hv ↦ ?_⟩
  · rw [hν, hν, key, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
  · exact (Real.sqrt_pos.2 (g.pos b v hv)).trans_eq (hν b v).symm

end TauCeti
