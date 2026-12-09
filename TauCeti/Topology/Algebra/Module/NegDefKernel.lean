/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Negative definiteness on a varying kernel is an open condition

Let `Q` be a quadratic form on a finite-dimensional real vector space `V`, and let `L x : V →ₗ[ℝ] F`
be a family of linear maps into a Hausdorff real topological vector space `F`, depending
continuously on a parameter `x` for the topology of pointwise convergence. The parameters `x` for
which `Q` is negative definite on the kernel of `L x` form an open set
(`QuadraticMap.isOpen_setOf_negDef_on_ker`).

Negative definiteness on `ker (L x)` says that `L x` does not vanish on the compact set of unit
vectors `v` with `Q v ≥ 0`; nonvanishing on a fixed compact set is an open condition on `x`.

This is the openness of the set of central charges with negative definite kernel in the theory of
Bridgeland stability conditions with the support property, where `V = ℝ ⊗[ℤ] Λ` for a lattice `Λ`
and `L` is the real-linear extension of a central charge `Λ →+ ℂ` (Bayer–Macrì–Stellari,
Appendix A; Bayer, §2).

## References

* A. Bayer, E. Macrì, P. Stellari, *The space of stability conditions on abelian threefolds, and
  on some Calabi–Yau threefolds*, Invent. Math. 206 (2016), Appendix A.
* A. Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), §2.
-/

public section

open Topology Filter

namespace QuadraticMap

variable {V F X : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
  [T1Space F] [TopologicalSpace X]

/-- **Negative definiteness on the kernel is an open condition.** For a quadratic form `Q` on a
finite-dimensional real vector space `V` and a family of linear maps `L x : V →ₗ[ℝ] F` into a
Hausdorff real topological vector space, depending continuously on `x` at every point of `V`, the
set of `x` such that `Q` is negative definite on the kernel of `L x` is open. -/
theorem isOpen_setOf_negDef_on_ker (Q : QuadraticForm ℝ V) {L : X → V →ₗ[ℝ] F}
    (hL : ∀ v, Continuous fun x ↦ L x v) :
    IsOpen {x | ∀ v, L x v = 0 → v ≠ 0 → Q v < 0} := by
  -- Work in coordinates `e : V ≃ₗ[ℝ] ℝⁿ`, where the unit sphere is compact.
  let b := Module.finBasis ℝ V
  let e := b.equivFun
  have hq : Continuous fun c ↦ Q (e.symm c) := by
    simp_rw [← QuadraticMap.associated_eq_self_apply ℝ Q, e, b.equivFun_symm_apply, map_sum,
      LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    fun_prop
  have hG : Continuous fun p : X × (Fin (Module.finrank ℝ V) → ℝ) ↦ L p.1 (e.symm p.2) := by
    simp_rw [e, b.equivFun_symm_apply, map_sum, map_smul]
    exact continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_snd).smul ((hL (b i)).comp continuous_fst)
  -- The unit vectors on which `Q` is nonnegative.
  let K := Metric.sphere 0 1 ∩ {c | 0 ≤ Q (e.symm c)}
  have hK : IsCompact K := (isCompact_sphere 0 1).inter_right (isClosed_le continuous_const hq)
  have key : {x | ∀ v, L x v = 0 → v ≠ 0 → Q v < 0} = {x | ∀ c ∈ K, L x (e.symm c) ≠ 0} := by
    ext x
    refine ⟨fun h c ⟨hc₁, hc₂⟩ h₀ ↦ ?_, fun h v hv hv₀ ↦ ?_⟩
    · have hc : e.symm c ≠ 0 := by
        rintro hc
        simp [e.symm.map_eq_zero_iff.1 hc] at hc₁
      exact (h _ h₀ hc).not_ge hc₂
    · by_contra! hQ
      have hev : ‖e v‖ ≠ 0 := norm_ne_zero_iff.2 (e.map_ne_zero_iff.2 hv₀)
      refine h (‖e v‖⁻¹ • e v) ⟨?_, ?_⟩ ?_
      · simp [norm_smul, hev]
      · simpa [QuadraticMap.map_smul] using mul_nonneg (mul_self_nonneg ‖e v‖⁻¹) hQ
      · simp [hv]
  rw [key, isOpen_iff_mem_nhds]
  exact fun x hx ↦ hK.eventually_forall_of_forall_eventually fun c hc ↦
    hG.continuousAt.eventually_ne (hx c hc)

end QuadraticMap
