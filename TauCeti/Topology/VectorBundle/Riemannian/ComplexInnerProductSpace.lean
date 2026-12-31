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
public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
public import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.VectorBundle.Bilinear
import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Existence
import TauCeti.Topology.VectorBundle.Smul

/-!
# Continuous Hermitian metrics on complex vector bundles

A Riemannian metric `g` on the fibres of a complex vector bundle which is invariant under
multiplication by `i` is the real part of a unique Hermitian metric. This file makes the fibres
complex inner product spaces for that Hermitian metric
(`Bundle.RiemannianMetric.complexInnerProductSpace`), with the norms of `g` and the given complex
scalar multiplication. Nothing is assumed on how `g` varies with the base point; for a smooth metric
the construction is `Bundle.ContMDiffRiemannianMetric.complexInnerProductSpace`.

A complex vector bundle of finite rank over a normal paracompact space has a continuous metric of
this kind (`TauCeti.exists_continuousRiemannianMetric_inner_smul_I`). It is obtained from any
continuous Riemannian metric `g` (`TauCeti.nonempty_continuousRiemannianMetric`) as
`g(v, w) + g(i v, i w)`. This is the continuous counterpart of
`TauCeti.exists_contMDiffRiemannianMetric_inner_smul_I`.

## Main definitions

* `Bundle.RiemannianMetric.complexInnerProductSpace`: the complex inner products on the fibres
  determined by a Riemannian metric invariant under multiplication by `i`.

## Main results

* `TauCeti.exists_continuousRiemannianMetric_inner_smul_I`: a complex vector bundle of finite rank
  has a continuous Riemannian metric invariant under multiplication by `i`.
-/

public section

noncomputable section

open Bundle Module

namespace Bundle.RiemannianMetric

variable {B : Type*} {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℂ (V x)]

/-- The native complex inner product of an `i`-invariant real metric. Its norm and topology
are those of the original real metric, and its complex module is the caller's given module. -/
-- Typeclass parents must reduce to the caller's module when native Submodule operators are used.
@[expose, implicit_reducible]
def complexInnerProductSpace (g : RiemannianMetric V)
    (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    (x : B) :
    letI : RiemannianBundle V := ⟨g⟩
    InnerProductSpace ℂ (V x) := by
  letI : RiemannianBundle V := ⟨g⟩
  let J := TauCeti.AlmostComplexStructure.ofComplexModule (V x)
  have hi (v w : V x) : Inner.inner ℝ v w = g.inner x v w := rfl
  have hJ : ∀ v w : V x, @Inner.inner ℝ (V x) inferInstance (J v) (J w) =
      @Inner.inner ℝ (V x) inferInstance v w := by
    intro v w
    simpa only [J, TauCeti.AlmostComplexStructure.ofComplexModule_apply, hi] using hI x v w
  let k := J.complexInnerProductSpace (TauCeti.AlmostComplexStructure.norm_apply hJ)
  have hm : k.toNormedSpace.toModule = (inferInstance : Module ℂ (V x)) := by
    rw [TauCeti.AlmostComplexStructure.complexInnerProductSpace_toModule,
      TauCeti.AlmostComplexStructure.complexModule_ofComplexModule]
  let m : NormedSpace ℂ (V x) :=
    { toModule := inferInstance
      norm_smul_le := fun c v ↦ by
        have h := k.toNormedSpace.norm_smul_le c v
        rwa [hm] at h }
  refine
    { toNormedSpace := m
      toInner := k.toInner
      norm_sq_eq_re_inner := k.norm_sq_eq_re_inner
      conj_inner_symm := k.conj_inner_symm
      add_left := k.add_left
      smul_left := ?_ }
  intro v w c
  have h := k.smul_left v w c
  rwa [hm] at h

/-- The Hermitian construction retains the caller's exact complex module structure. -/
@[simp]
theorem complexInnerProductSpace_toModule (g : RiemannianMetric V)
    (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    (x : B) :
    letI : RiemannianBundle V := ⟨g⟩
    (g.complexInnerProductSpace hI x).toNormedSpace.toModule =
      (inferInstance : Module ℂ (V x)) := by
  rfl

/-- The Hermitian pairing has real part the real metric and imaginary part its `i`-rotation. -/
@[simp]
theorem complexInnerProductSpace_inner (g : RiemannianMetric V)
    (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    (x : B) (v w : V x) :
    letI : RiemannianBundle V := ⟨g⟩
    letI := g.complexInnerProductSpace hI x
    Inner.inner ℂ v w = (g.inner x v w : ℂ) + Complex.I * (g.inner x (Complex.I • v) w : ℂ) := by
  let : RiemannianBundle V := ⟨g⟩
  rw [TauCeti.AlmostComplexStructure.complexInnerProductSpace_inner,
    TauCeti.AlmostComplexStructure.ofComplexModule_apply]
  rfl

end Bundle.RiemannianMetric

namespace TauCeti

variable {B : Type*} [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {L : B → Type*} [TopologicalSpace (TotalSpace F L)] [∀ b, AddCommGroup (L b)]
  [∀ b, Module ℂ (L b)] [∀ b, TopologicalSpace (L b)] [FiberBundle F L] [VectorBundle ℂ F L]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [∀ b, Module ℝ (L b)] [∀ b, IsScalarTower ℝ ℂ (L b)]

local instance vectorBundleRealOfComplex : VectorBundle ℝ F L :=
  VectorBundle.restrictScalars ℝ ℂ F L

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

end TauCeti
