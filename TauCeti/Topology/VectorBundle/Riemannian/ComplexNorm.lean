/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.VectorBundle.Basic
import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Existence
import TauCeti.Topology.VectorBundle.Smul

/-!
# Homogeneous size functions on complex vector bundles

Let `L → B` be a complex vector bundle of finite rank over a normal paracompact space. This file
gives a continuous function `ν` on its total space, positive off the zero section and absolutely
homogeneous for complex scalars, `ν (c v) = ‖c‖ ν v`
(`TauCeti.exists_continuous_smul_eq_norm_mul_and_pos`). It is obtained by averaging the square
norm of a continuous Riemannian metric `g` (`TauCeti.nonempty_continuousRiemannianMetric`) over
multiplication by `i`, `ν v = √(g(v, v) + g(i v, i v))`. Only continuity, positivity and
homogeneity are asserted, so in higher rank `ν` is not claimed to be a norm on the fibres; on a
complex line these properties make it a Hermitian fibre norm, which is how the reduction of a
complex line bundle to a principal circle bundle uses it
(`TauCeti.exists_principalBundle_circle_associatedBundle_equiv`).

## Main results

* `TauCeti.exists_continuous_smul_eq_norm_mul_and_pos`: a complex vector bundle of finite rank has
  a continuous function on its total space, positive off the zero section, that is absolutely
  homogeneous for complex scalars.
-/

public section

noncomputable section

open Bundle Module

namespace TauCeti

variable {B : Type*} [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {L : B → Type*} [TopologicalSpace (TotalSpace F L)] [∀ b, AddCommGroup (L b)]
  [∀ b, Module ℂ (L b)] [∀ b, TopologicalSpace (L b)] [FiberBundle F L] [VectorBundle ℂ F L]

variable (F L) in
/-- **A continuous homogeneous size function on a complex vector bundle.** On the total space of a
complex vector bundle of finite rank over a normal paracompact space there is a continuous function
`ν`, positive off the zero section, with `ν (c v) = ‖c‖ ν v` for complex `c`. The statement asserts
no triangle inequality, so in higher rank `ν` need not be a norm on the fibres; on a line it is one,
`ν (c u) = ‖c‖ ν u` for a nonzero `u`, a Hermitian fibre norm. -/
theorem exists_continuous_smul_eq_norm_mul_and_pos [FiniteDimensional ℂ F] :
    ∃ ν : TotalSpace F L → ℝ, Continuous ν ∧
      (∀ b (c : ℂ) (v : L b), ν ⟨b, c • v⟩ = ‖c‖ * ν ⟨b, v⟩) ∧
      ∀ b (v : L b), v ≠ 0 → 0 < ν ⟨b, v⟩ := by
  let : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  have : IsScalarTower ℝ ℂ F := .of_algebraMap_smul fun _ _ ↦ rfl
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let (b : B) : Module ℝ (L b) := Module.restrictScalars ℝ ℂ (L b)
  have (b : B) : IsScalarTower ℝ ℂ (L b) := .of_algebraMap_smul fun _ _ ↦ rfl
  have (b : B) : IsTopologicalAddGroup (L b) := VectorBundle.isTopologicalAddGroup ℂ F L b
  have (b : B) : ContinuousSMul ℂ (L b) := VectorBundle.continuousSMul ℂ F L b
  have (b : B) : ContinuousSMul ℝ (L b) := IsScalarTower.continuousSMul ℂ
  let : VectorBundle ℝ F L := VectorBundle.restrictScalars ℝ ℂ F L
  obtain ⟨g⟩ := nonempty_continuousRiemannianMetric (F := F) (E := L)
  have hq : Continuous fun v : TotalSpace F L ↦ g.inner v.proj v.snd v.snd :=
    g.continuous_inner continuous_id continuous_id
  have hi : Continuous fun v : TotalSpace F L ↦ TotalSpace.mk' F v.proj (Complex.I • v.snd) :=
    (continuous_const (y := Complex.I)).smul_totalSpace continuous_id
  have key (b : B) (c : ℂ) (v : L b) : g.inner b (c • v) (c • v) +
      g.inner b (Complex.I • c • v) (Complex.I • c • v) =
        ‖c‖ ^ 2 * (g.inner b v v + g.inner b (Complex.I • v) (Complex.I • v)) := by
    have h₁ : c • v = c.re • v + c.im • Complex.I • v := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
    have h₂ : Complex.I • c • v = c.re • Complex.I • v - c.im • v := by
      rw [smul_comm, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, ← sub_smul]
      congr 1
      apply Complex.ext <;> simp
    rw [h₂, h₁, Complex.sq_norm, Complex.normSq_apply]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
      g.symm b (Complex.I • v) v]
    ring
  refine ⟨fun v ↦ √(g.inner v.proj v.snd v.snd +
    g.inner v.proj (Complex.I • v.snd) (Complex.I • v.snd)),
    (hq.add (hq.comp hi)).sqrt, fun b c v ↦ ?_, fun b v hv ↦ ?_⟩
  · dsimp only
    rw [key, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
  · exact Real.sqrt_pos.2 (add_pos (g.pos b v hv) (g.pos b _ (smul_ne_zero Complex.I_ne_zero hv)))

end TauCeti
