/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complex.RealCore
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.Smul
public import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.LocallyConvex.Bounded

/-!
# Compatible Hermitian data from a continuous real metric

A continuous Riemannian metric on the underlying real bundle produces a continuous
Hermitian metric on its original complex fibres. The compatible norms are constructed
from the original fibre topology; the bundle carrier and total-space topology are retained.
-/

public section

noncomputable section

open Bundle

namespace TauCeti

section Core

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : B → Type*}
  [nE : ∀ x, NormedAddCommGroup (E x)] [rE : ∀ x, NormedSpace ℝ (E x)]
  [cE : ∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  (g : ContinuousRiemannianMetric F E)

/-- The Hermitian core formed on the original fibre from its real metric. -/
@[expose, instance_reducible] def hermitianCoreFromRealMetric (x : B) :
    InnerProductSpace.Core ℂ (E x) :=
  hermitianCoreOfRealForm (g.inner x).toBilinForm (g.symm x) (g.pos x)

/-- The diagonal core value is the sum of the real metric on `v` and on `I • v`. -/
theorem hermitianCoreFromRealMetric_self (x : B) (v : E x) :
    (hermitianCoreFromRealMetric (nE := nE) g x).inner v v =
      (g.inner x v v + g.inner x (Complex.I • v) (Complex.I • v) : ℝ) := by
  change realFormHermitian (g.inner x).toBilinForm v v = _
  simp only [realFormHermitian]
  change (g.inner x v v + g.inner x (Complex.I • v) (Complex.I • v) : ℝ) +
    Complex.I * (g.inner x (Complex.I • v) v - g.inner x v (Complex.I • v) : ℝ) = _
  rw [g.symm x (Complex.I • v) v, sub_self]
  simp

variable [∀ x, ContinuousConstSMul ℂ (E x)]

/-- The core is continuous at zero for the original fibre topology. -/
theorem continuousAt_hermitianCoreFromRealMetric (x : B) :
    ContinuousAt (fun v : E x ↦ (hermitianCoreFromRealMetric (nE := nE) g x).inner v v) 0 := by
  simp only [hermitianCoreFromRealMetric_self]
  have hI : Continuous fun v : E x ↦ Complex.I • v := continuous_id.const_smul Complex.I
  exact (Complex.continuous_ofReal.comp
    (((g.inner x).continuous.clm_apply continuous_id).add
      (((g.inner x).continuous.comp hI).clm_apply hI))).continuousAt

end Core

section Metric

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedSpace ℂ F] {E : B → Type*}
  [nE : ∀ x, NormedAddCommGroup (E x)] [rE : ∀ x, NormedSpace ℝ (E x)]
  [cE : ∀ x, Module ℂ (E x)] [∀ x, ContinuousConstSMul ℂ (E x)]
  [∀ x, IsScalarTower ℝ ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [VectorBundle ℂ F E] (g : ContinuousRiemannianMetric F E)

omit [NormedSpace ℂ F] [VectorBundle ℂ F E] [∀ x, ContinuousConstSMul ℂ (E x)] in
/-- The core unit set is bounded without continuity of the original complex action. -/
theorem isVonNBounded_hermitianCoreFromRealMetric (x : B) :
    Bornology.IsVonNBounded ℂ
      {v : E x | Complex.re ((hermitianCoreFromRealMetric (nE := nE) g x).inner v v) < 1} := by
  obtain ⟨M, hM⟩ := (NormedSpace.isVonNBounded_iff' ℝ).1 (g.isVonNBounded x)
  have hM0 : 0 ≤ M := by
    simpa using hM 0 (by simp)
  rw [Bornology.isVonNBounded_iff_tendsto_smallSets_nhds, Filter.tendsto_smallSets_iff]
  intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hd : 0 < 2 * (M + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (div_pos hε hd)] with z hz
  intro u hu
  obtain ⟨v, hv, rfl⟩ := hu
  simp only [Set.mem_ofPred_eq, hermitianCoreFromRealMetric_self, Complex.ofReal_re] at hv
  have hvM : ‖v‖ ≤ M := hM v (by
    change g.inner x v v < 1
    linarith [g.inner_self_nonneg x (Complex.I • v)])
  have hIvM : ‖Complex.I • v‖ ≤ M := hM (Complex.I • v) (by
    change g.inner x (Complex.I • v) (Complex.I • v) < 1
    linarith [g.inner_self_nonneg x v])
  have hzv : ‖z • v‖ ≤ 2 * M * ‖z‖ := by
    have heq : z • v = z.re • v + z.im • (Complex.I • v) := by
      conv_lhs => rw [← Complex.re_add_im z]
      rw [add_smul, mul_smul, ← algebraMap_smul ℂ z.re v,
        ← algebraMap_smul ℂ z.im (Complex.I • v)]
      simp
    calc
      ‖z • v‖ = ‖z.re • v + z.im • (Complex.I • v)‖ := congrArg norm heq
      _ ≤ ‖z.re • v‖ + ‖z.im • (Complex.I • v)‖ := norm_add_le _ _
      _ = |z.re| * ‖v‖ + |z.im| * ‖Complex.I • v‖ := by simp [norm_smul]
      _ ≤ ‖z‖ * M + ‖z‖ * M := add_le_add
        (mul_le_mul (Complex.abs_re_le_norm z) hvM (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (Complex.abs_im_le_norm z) hIvM (norm_nonneg _) (norm_nonneg _))
      _ = 2 * M * ‖z‖ := by ring
  have hz' : ‖z‖ < ε / (2 * (M + 1)) := by simpa [dist_zero_right] using hz
  have hlt := (lt_div_iff₀ hd).1 hz'
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  nlinarith [norm_nonneg z]

/-- The Hermitian fibre norm induced by the real metric, preserving the original topology. -/
@[expose, instance_reducible] def hermitianNormFromRealMetric (x : B) :
    NormedAddCommGroup (E x) :=
  (hermitianCoreFromRealMetric (nE := nE) g x).toNormedAddCommGroupOfTopology
    (continuousAt_hermitianCoreFromRealMetric (nE := nE) g x)
    (isVonNBounded_hermitianCoreFromRealMetric (nE := nE) g x)

/-- The compatible Hermitian inner product on the original fibre. -/
@[expose, instance_reducible] def hermitianInnerFromRealMetric (x : B) :
    letI := hermitianNormFromRealMetric (nE := nE) g x
    InnerProductSpace ℂ (E x) :=
  .ofCoreOfTopology (hermitianCoreFromRealMetric (nE := nE) g x)
    (continuousAt_hermitianCoreFromRealMetric (nE := nE) g x)
    (isVonNBounded_hermitianCoreFromRealMetric (nE := nE) g x)

omit [NormedSpace ℂ F] [VectorBundle ℂ F E] in
/-- The constructed norm induces exactly the original fibre topology. -/
theorem hermitianNormFromRealMetric_topology (x : B) :
    @UniformSpace.toTopologicalSpace (E x)
      (hermitianNormFromRealMetric (nE := nE) g x).toPseudoMetricSpace.toUniformSpace =
      @UniformSpace.toTopologicalSpace (E x) (nE x).toPseudoMetricSpace.toUniformSpace := rfl

omit [NormedSpace ℂ F] [VectorBundle ℂ F E] in
/-- The compatible Hermitian norm is the square root of the sum of the real metric
on `v` and on `I • v`. -/
theorem hermitianNormFromRealMetric_norm (x : B) (v : E x) :
    letI : Module ℂ (E x) := cE x
    letI := hermitianNormFromRealMetric (nE := nE) g x
    letI := hermitianInnerFromRealMetric (nE := nE) g x
    ‖v‖ = Real.sqrt (g.inner x v v + g.inner x (Complex.I • v) (Complex.I • v)) := by
  let := hermitianNormFromRealMetric (nE := nE) g x
  let := hermitianInnerFromRealMetric (nE := nE) g x
  have hs : ‖v‖ ^ 2 = g.inner x v v + g.inner x (Complex.I • v) (Complex.I • v) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    change Complex.re ((hermitianCoreFromRealMetric (nE := nE) g x).inner v v) = _
    rw [hermitianCoreFromRealMetric_self, Complex.ofReal_re]
  change ‖v‖ = _
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

end Metric

section Bundle

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedSpace ℂ F] {E : B → Type*}
  [nE : ∀ x, NormedAddCommGroup (E x)] [rE : ∀ x, NormedSpace ℝ (E x)]
  [cE : ∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [VectorBundle ℂ F E] (g : ContinuousRiemannianMetric F E)

/-- The constructed Hermitian norm is continuous on the original bundle total space. -/
theorem continuousFiberNorm_hermitianFromRealMetric :
    letI : ∀ x, ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ F E
    let : ∀ x, IsScalarTower ℝ ℂ (E x) := fun x ↦ inferInstance
    letI : ∀ x, NormedAddCommGroup (E x) := fun x ↦ hermitianNormFromRealMetric (nE := nE) g x
    ContinuousFiberNorm F E := by
  let : ∀ x, ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ F E
  let : ∀ x, IsScalarTower ℝ ℂ (E x) := fun x ↦ inferInstance
  have hI : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk' F p.proj (Complex.I • p.snd) :=
    (continuous_const (y := Complex.I)).smul_totalSpace continuous_id
  have h₁ := g.continuous_inner continuous_id continuous_id
  have h₂ := g.continuous_inner hI hI
  let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ hermitianNormFromRealMetric (nE := nE) g x
  refine ⟨(h₁.add h₂).sqrt.congr fun p ↦ ?_⟩
  exact (hermitianNormFromRealMetric_norm (nE := nE) g p.proj p.snd).symm

end Bundle

end TauCeti
