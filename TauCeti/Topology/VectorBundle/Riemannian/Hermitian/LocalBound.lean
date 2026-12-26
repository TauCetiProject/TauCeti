/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Local bounds for the fibre equivalences of a trivialization

Let `e` be a linear trivialization of a vector bundle with finite-dimensional model fibre `F` and
continuous fibre norm (`TauCeti.ContinuousFiberNorm`). Near each point of its base set, the fibre
equivalences `E_x ≃ F` of `e` and their inverses are bounded in operator norm by one constant
(`Bundle.Trivialization.exists_eventually_norm_continuousLinearEquivAt_le`). The lower bound is
`Bundle.Trivialization.exists_eventually_norm_le_mul_norm_symm`, and the upper bound follows in the
same way from compactness of the unit sphere of `F`; local compactness of the base is not needed,
unlike for the comparison `Bundle.Trivialization.exists_norm_symm_le_and_norm_le_of_isCompact` over
a compact neighbourhood. Such a bound lets a family of objects on the fibres be read in a
trivialization with uniformly bounded distortion, without the trivialization being isometric.
-/

public section

open Bundle Filter Set
open scoped Topology

namespace Bundle.Trivialization

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [TauCeti.ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]

variable (𝕜) in
/-- **Local operator-norm bounds for a trivialization.** For a linear trivialization `e` of a
vector bundle with finite-dimensional model fibre and continuous fibre norm, near each point `x₀` of
the base set the fibre equivalences `e_x : E_x ≃ F` and their inverses are bounded by one constant
`M ≥ 1`. -/
theorem exists_eventually_norm_continuousLinearEquivAt_le (e : Trivialization F (π F E))
    [e.IsLinear 𝕜] {x₀ : B} (hx₀ : x₀ ∈ e.baseSet) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ x in 𝓝 x₀, ∃ hx : x ∈ e.baseSet,
      ‖(e.continuousLinearEquivAt 𝕜 x hx : E x →L[𝕜] F)‖ ≤ M ∧
        ‖((e.continuousLinearEquivAt 𝕜 x hx).symm : F →L[𝕜] E x)‖ ≤ M := by
  have := FiniteDimensional.proper_rclike 𝕜 F
  obtain ⟨C, hC⟩ := e.exists_eventually_norm_le_mul_norm_symm 𝕜 hx₀
  have hφ : ContinuousOn (fun z : B × F ↦ ‖e.symm z.1 z.2‖) (e.baseSet ×ˢ univ) :=
    e.continuousOn_symm.norm_bundle_of_continuousFiberNorm
  -- On the compact unit sphere `‖e.symm x₀ u‖ ≤ D`, and `‖e.symm x u‖ < D + 1` persists near `x₀`.
  obtain ⟨D, hD⟩ := (isCompact_sphere (0 : F) 1).exists_bound_of_continuousOn
    (hφ.comp (Continuous.prodMk_right x₀).continuousOn fun u _ ↦ ⟨hx₀, mem_univ u⟩)
  have hsphere : ∀ᶠ x in 𝓝 x₀, ∀ u ∈ Metric.sphere (0 : F) 1, ‖e.symm x u‖ < D + 1 := by
    refine (isCompact_sphere (0 : F) 1).eventually_forall_of_forall_eventually fun u hu ↦ ?_
    have hcont : ContinuousAt (fun z : B × F ↦ ‖e.symm z.1 z.2‖) (x₀, u) :=
      hφ.continuousAt (prod_mem_nhds (e.open_baseSet.mem_nhds hx₀) univ_mem)
    refine hcont.eventually (gt_mem_nhds ?_)
    have h := hD u hu
    rw [Function.comp_apply, Real.norm_of_nonneg (norm_nonneg _)] at h
    linarith
  refine ⟨max 1 (max C (D + 1)), le_max_left _ _, ?_⟩
  filter_upwards [hC, hsphere, e.open_baseSet.mem_nhds hx₀] with x hCx hDx hx
  refine ⟨hx, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := (e.continuousLinearEquivAt 𝕜 x hx).symm.surjective v
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      continuousLinearEquivAt_symm_apply]
    exact (hCx w).trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · rw [ContinuousLinearEquiv.coe_coe, continuousLinearEquivAt_symm_apply]
    rcases eq_or_ne w 0 with rfl | hw
    · simp [← e.symmL_apply (R := 𝕜) hx]
    -- Writing `w = ‖w‖ • u` with `‖u‖ = 1`, linearity of `e.symm x` reduces the bound to `u`.
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    set u : F := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
    have hu : u ∈ Metric.sphere (0 : F) 1 := by simp [u, norm_smul, hw']
    have hnorm : ‖e.symm x u‖ = ‖w‖⁻¹ * ‖e.symm x w‖ := by
      rw [← e.symmL_apply (R := 𝕜) hx, ← e.symmL_apply (R := 𝕜) hx, map_smul, norm_smul]
      simp
    calc ‖e.symm x w‖ = ‖w‖ * ‖e.symm x u‖ := by
          rw [hnorm, ← mul_assoc, mul_inv_cancel₀ hw', one_mul]
      _ ≤ ‖w‖ * (D + 1) := by gcongr; exact (hDx u hu).le
      _ ≤ max 1 (max C (D + 1)) * ‖w‖ := by
          rw [mul_comm]
          gcongr
          exact (le_max_right _ _).trans (le_max_right _ _)

end Bundle.Trivialization
