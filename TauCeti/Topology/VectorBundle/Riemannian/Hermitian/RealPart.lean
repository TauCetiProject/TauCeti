/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.RCLike.SesquilinearForm
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.VectorBundle.Riemannian.FiniteDimensional

/-!
# Real fibre metrics from Hermitian forms

Let each fibre be a finite-dimensional real topological vector space and a module over an
`RCLike` field. A continuous positive definite Hermitian form on each fibre determines a real
inner product inducing the given topology. Positivity makes the continuous dual separate
points, so the field action agrees with the given real action on real scalars. No fibre norm
or topology on the base is required.

`Bundle.RiemannianMetric.ofHermitian` applies `Bundle.RiemannianMetric.ofFiniteDimensional`
to the real parts `ContinuousLinearMap.reBilin` of the forms.
`Bundle.RiemannianMetric.ofHermitian_inner` gives the value on each pair of vectors.
-/

public section

open scoped ComplexConjugate

namespace Bundle.RiemannianMetric

variable {B 𝕜 : Type*} [RCLike 𝕜] {E : B → Type*}
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module 𝕜 (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, ContinuousAdd (E b)] [∀ b, ContinuousSMul ℝ (E b)]
  [∀ b, FiniteDimensional ℝ (E b)]
  (h : ∀ b, E b →L⋆[𝕜] E b →L[𝕜] 𝕜)
  (hs : ∀ b v w, conj (h b v w) = h b w v)
  (hp : ∀ b v, v ≠ 0 → 0 < RCLike.re (h b v v))

/-- The real Riemannian metric of a family of positive definite Hermitian forms,
conjugate-linear in the first argument, on finite-dimensional fibres. -/
noncomputable def ofHermitian : RiemannianMetric E :=
  haveI group (b : B) : IsTopologicalAddGroup (E b) :=
    { toContinuousNeg := .of_continuousConstSMul ℝ (E b) }
  haveI dual (b : B) : SeparatingDual 𝕜 (E b) :=
    ⟨fun v hv ↦ ⟨h b v, fun he ↦ (hp b v hv).ne' (by rw [he, map_zero])⟩⟩
  haveI hausdorff (b : B) : T2Space (E b) := SeparatingDual.t2Space (R := 𝕜)
  haveI tower (b : B) : IsScalarTower ℝ 𝕜 (E b) := SeparatingDual.isScalarTower_real
  haveI (b : B) : ContinuousConstSMul 𝕜 (E b) :=
    FiniteDimensional.continuousConstSMul ℝ 𝕜 (E b)
  haveI smul (b : B) : ContinuousSMul 𝕜 (E b) := RCLike.continuousSMul_of_continuousConstSMul
  ofFiniteDimensional (fun b ↦ (h b).reBilin.toBilinForm)
    (fun b ↦ LinearMap.BilinForm.isSymm_def.mpr fun v w ↦ by
      simpa only [ContinuousLinearMap.toBilinForm_apply] using
        (h b).reBilin_comm_of_eq_star (fun x y ↦ by rw [← hs b y x, starRingEnd_apply]) v w)
    (fun b v hv ↦ by
      simpa only [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.reBilin_apply_apply]
        using hp b v hv)

/-- The real fibre inner product is the real part of the Hermitian form. -/
@[simp]
theorem ofHermitian_inner (b : B) (v w : E b) :
    (ofHermitian h hs hp).inner b v w = RCLike.re (h b v w) := by
  simp only [ofHermitian, ofFiniteDimensional_inner, ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.reBilin_apply_apply]

end Bundle.RiemannianMetric
