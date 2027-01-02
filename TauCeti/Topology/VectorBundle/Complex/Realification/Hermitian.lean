/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Realification.Fibre
public import TauCeti.Analysis.InnerProductSpace.Conjugate
public import TauCeti.Analysis.InnerProductSpace.CoreTransport
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Compatible Hermitian data on the realified complexification

The orthogonal sum metric on `W ⊕ Conjugate W` pulls back to the actual tensor
`ℂ ⊗[ℝ] W`. Its norm induces the given complexification topology. The constructions are
explicit data, allowing the native bundle to carry this metric without a competing instance.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton (1974),
  Lemma 15.4 and Corollary 15.5, pp. 176–177.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

section TopologicalEquivalence

variable (W : Type*) [AddCommGroup W] [Module ℂ W] [Module ℝ W]
  [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousConstSMul ℂ W]
  [IsScalarTower ℝ ℂ W]
  [TopologicalSpace (ℂ ⊗[ℝ] W)] [IsComplexificationTopology W]

/-- The realification equivalence with the orthogonal sum norm on the target. -/
@[expose] def realificationHermitianEquiv :
    ℂ ⊗[ℝ] W ≃L[ℂ] WithLp 2 (W × Conjugate W) :=
  (complexificationRealificationEquiv W).trans
    (WithLp.prodContinuousLinearEquiv 2 ℂ W (Conjugate W)).symm

/-- The orthogonal sum target has the same two fibre entries as the native realification. -/
theorem realificationHermitianEquiv_apply (u : ℂ ⊗[ℝ] W) :
    realificationHermitianEquiv W u =
      WithLp.toLp 2 (complexificationRealificationEquiv W u) := rfl

/-- The Hermitian realification has the prescribed map on decomposable tensors. -/
@[simp] theorem realificationHermitianEquiv_tmul (z : ℂ) (v : W) :
    realificationHermitianEquiv W (z ⊗ₜ[ℝ] v) =
      WithLp.toLp 2 (z • v, z • Conjugate.toConj v) := by
  rw [realificationHermitianEquiv_apply, complexificationRealificationEquiv_tmul]

end TopologicalEquivalence

variable (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- The Hermitian core obtained by pulling back the orthogonal sum form. -/
@[expose, instance_reducible] def realificationHermitianCore :
    InnerProductSpace.Core ℂ (ℂ ⊗[ℝ] W) :=
  InnerProductSpace.toCore.comap
    ((complexificationRealificationLinearEquiv W).trans
      (WithLp.prodContinuousLinearEquiv 2 ℂ W (Conjugate W)).symm.toLinearEquiv).toLinearMap
    ((complexificationRealificationLinearEquiv W).trans
      (WithLp.prodContinuousLinearEquiv 2 ℂ W (Conjugate W)).symm.toLinearEquiv).injective

variable [TopologicalSpace (ℂ ⊗[ℝ] W)] [IsComplexificationTopology W]

theorem realificationHermitianCore_inner (u v : ℂ ⊗[ℝ] W) :
    (realificationHermitianCore W).inner u v =
      inner ℂ (realificationHermitianEquiv W u) (realificationHermitianEquiv W v) :=
  InnerProductSpace.Core.comap_inner _ _ _ _ _

/-- The transported form is continuous for the existing tensor topology. -/
theorem continuousAt_realificationHermitianCore :
    ContinuousAt (fun u : ℂ ⊗[ℝ] W ↦ (realificationHermitianCore W).inner u u) 0 := by
  simp only [realificationHermitianCore_inner]
  exact ((realificationHermitianEquiv W).continuous.inner
    (realificationHermitianEquiv W).continuous).continuousAt

/-- The unit ball of the transported core is bounded for the existing tensor topology. -/
theorem isVonNBounded_realificationHermitianCore :
    Bornology.IsVonNBounded ℂ
      {u : ℂ ⊗[ℝ] W | Complex.re ((realificationHermitianCore W).inner u u) < 1} := by
  have hb := (NormedSpace.isVonNBounded_ball ℂ (WithLp 2 (W × Conjugate W)) 1).image
    ((realificationHermitianEquiv W).symm : WithLp 2 (W × Conjugate W) →L[ℂ] ℂ ⊗[ℝ] W)
  refine hb.subset fun u hu ↦ ?_
  rw [Set.mem_ofPred_eq, realificationHermitianCore_inner] at hu
  change RCLike.re (inner ℂ (realificationHermitianEquiv W u)
    (realificationHermitianEquiv W u)) < 1 at hu
  rw [inner_self_eq_norm_sq] at hu
  have hu' : ‖realificationHermitianEquiv W u‖ < 1 := by
    nlinarith [norm_nonneg (realificationHermitianEquiv W u)]
  exact (Set.mem_image _ _ _).mpr ⟨realificationHermitianEquiv W u, mem_ball_zero_iff.mpr hu',
    (realificationHermitianEquiv W).symm_apply_apply u⟩

/-- The orthogonal sum norm on the actual tensor, preserving its given topology. -/
@[expose, instance_reducible] def realificationHermitianNormedAddCommGroup :
    NormedAddCommGroup (ℂ ⊗[ℝ] W) :=
  (realificationHermitianCore W).toNormedAddCommGroupOfTopology
    (continuousAt_realificationHermitianCore W) (isVonNBounded_realificationHermitianCore W)

/-- The Hermitian inner product on the actual tensor with the compatible orthogonal sum norm. -/
@[expose, instance_reducible] def realificationHermitianInnerProductSpace :
    letI := realificationHermitianNormedAddCommGroup W
    InnerProductSpace ℂ (ℂ ⊗[ℝ] W) :=
  .ofCoreOfTopology (realificationHermitianCore W)
    (continuousAt_realificationHermitianCore W) (isVonNBounded_realificationHermitianCore W)

/-- The new Hermitian norm has exactly the original tensor topology. -/
theorem realificationHermitianNormedAddCommGroup_topology :
    @UniformSpace.toTopologicalSpace (ℂ ⊗[ℝ] W)
      (realificationHermitianNormedAddCommGroup W).toPseudoMetricSpace.toUniformSpace =
      ‹TopologicalSpace (ℂ ⊗[ℝ] W)› := rfl

/-- The compatible Hermitian form is the form of the orthogonal sum under realification. -/
theorem realificationHermitian_inner (u v : ℂ ⊗[ℝ] W) :
    letI := realificationHermitianNormedAddCommGroup W
    letI := realificationHermitianInnerProductSpace W
    inner ℂ u v = inner ℂ (realificationHermitianEquiv W u) (realificationHermitianEquiv W v) := by
  change (realificationHermitianCore W).inner u v = _
  exact realificationHermitianCore_inner W u v

/-- The compatible norm is the orthogonal sum norm under realification. -/
theorem realificationHermitian_norm (u : ℂ ⊗[ℝ] W) :
    letI := realificationHermitianNormedAddCommGroup W
    ‖u‖ = ‖realificationHermitianEquiv W u‖ := by
  let := realificationHermitianNormedAddCommGroup W
  let := realificationHermitianInnerProductSpace W
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), realificationHermitian_inner,
    ← norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- The native realification becomes an isometry for the compatible Hermitian norm. -/
@[expose] def realificationHermitianLinearIsometryEquiv :
    letI := realificationHermitianNormedAddCommGroup W
    letI := realificationHermitianInnerProductSpace W
    ℂ ⊗[ℝ] W ≃ₗᵢ[ℂ] WithLp 2 (W × Conjugate W) := by
  letI := realificationHermitianNormedAddCommGroup W
  letI := realificationHermitianInnerProductSpace W
  exact { (realificationHermitianEquiv W).toLinearEquiv with
    norm_map' u := (realificationHermitian_norm W u).symm }

/-- The squared compatible tensor norm is the sum of the squared native fibre-entry norms. -/
theorem realificationHermitian_norm_sq (u : ℂ ⊗[ℝ] W) :
    letI := realificationHermitianNormedAddCommGroup W
    ‖u‖ ^ 2 = ‖(complexificationRealificationEquiv W u).1‖ ^ 2 +
      ‖(complexificationRealificationEquiv W u).2‖ ^ 2 := by
  let := realificationHermitianNormedAddCommGroup W
  change ‖u‖ ^ 2 = ‖(complexificationRealificationEquiv W u).1‖ ^ 2 +
    ‖(complexificationRealificationEquiv W u).2‖ ^ 2
  rw [realificationHermitian_norm, WithLp.prod_norm_sq_eq_of_L2]
  rfl

end TauCeti
