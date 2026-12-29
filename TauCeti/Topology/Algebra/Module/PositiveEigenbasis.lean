/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.PositiveEigenbasis.Weights
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Topology.Algebra.Module.DiagonalIterates

/-!
# Limits of iterates in a positive eigenbasis

In a finite positive eigenbasis, the forward iterates converge exactly when
all expanding coordinates vanish. The zero limit criterion also applies to
inverse iterates.
-/

public section

open Filter
open scoped Topology

namespace Module.End.PositiveEigenbasis

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]
  {F : Module.End ℝ V} (C : PositiveEigenbasis F ι)
  [Finite ι] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [T2Space V]

private theorem continuous_eigenbasis_coord (i : ι) :
    Continuous fun y ↦ C.b.equivFun y i :=
  (continuous_apply i).comp (continuous_equivFun_basis C.b)

/-- Iterates of `x` tend to zero exactly when each coordinate of `x` with eigenvalue
at least one is zero. -/
theorem tendsto_iterate_nhds_zero_iff (x : V) :
    Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0) ↔
      ∀ i, ¬C.eigenvalue i < 1 → C.b.equivFun x i = 0 := by
  have hc (i : ι) (_ : 1 ≤ ‖C.eigenvalue i‖) : Continuous fun y ↦ C.b.repr y i := by
    simpa only [Module.Basis.equivFun_apply] using C.continuous_eigenbasis_coord i
  simpa only [Module.Basis.equivFun_apply, Real.norm_eq_abs,
    abs_of_pos (C.eigenvalue_pos _), not_lt]
    using C.b.tendsto_iterate_zero_iff_of_apply_eq_smul C.apply_basis hc x

/-- Inverse iterates tend to zero exactly when each coordinate with forward
eigenvalue at most one vanishes. -/
theorem tendsto_iterate_nhds_zero_iff_of_mul_eq_one {F' : Module.End ℝ V}
    (hi : F * F' = 1) (x : V) :
    Tendsto (fun n ↦ F'^[n] x) atTop (𝓝 0) ↔
      ∀ i, ¬1 < C.eigenvalue i → C.b.equivFun x i = 0 := by
  simpa only [ofMulEqOne_b, ofMulEqOne_eigenvalue, inv_lt_one₀ (C.eigenvalue_pos _)] using
    (C.ofMulEqOne hi).tendsto_iterate_nhds_zero_iff x

include C in
/-- For a finite positive eigenbasis, the forward iterates of a vector converge
precisely on the nonpositive weight space. -/
theorem mem_nonpositiveWeightSpace_iff_tendsto {x : V} :
    x ∈ F.nonpositiveWeightSpace ↔ ∃ z : V, Tendsto (fun n ↦ F^[n] x) atTop (𝓝 z) := by
  rw [C.mem_nonpositiveWeightSpace]
  constructor
  · intro h
    let v := fun i ↦ if C.eigenvalue i = 1 then C.b.equivFun x i else 0
    refine ⟨C.b.equivFun.symm v, ?_⟩
    apply C.b.equivFunL.toHomeomorph.isEmbedding.tendsto_nhds_iff.mpr
    rw [tendsto_pi_nhds]
    intro i
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_toHomeomorph,
      Module.Basis.equivFunL_apply, ← Module.Basis.equivFun_apply, C.b.equivFun.apply_symm_apply,
      C.equivFun_iterate_apply]
    rcases lt_trichotomy (C.eigenvalue i) 1 with hi | hi | hi
    · simpa [v, hi.ne] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (C.eigenvalue_pos i).le hi).mul_const
          (C.b.equivFun x i)
    · simp [v, hi]
    · simp [v, h i hi, hi.ne']
  · rintro ⟨z, hz⟩ i hi
    by_contra hn
    have h := ((C.continuous_eigenbasis_coord i).tendsto z).comp hz
    have hb : 1 ≤ ‖C.eigenvalue i‖ := by
      rw [Real.norm_of_nonneg (C.eigenvalue_pos i).le]
      exact hi.le
    apply TauCeti.not_tendsto_pow_of_one_le_norm hi.ne' hb
      (C.b.equivFun z i / C.b.equivFun x i)
    simpa only [Function.comp_apply, C.equivFun_iterate_apply, mul_div_cancel_right₀ _ hn]
      using h.div_const (C.b.equivFun x i)

end Module.End.PositiveEigenbasis
