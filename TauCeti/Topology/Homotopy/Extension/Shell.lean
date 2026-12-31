/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Extension.Ball
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Extending a map on a spherical shell over the ball that it encloses

Let `f` be a continuous map from the closed shell `{r ≤ ‖x‖ ≤ s}` of a real normed space `E` to a
topological space. If its restriction to the inner sphere `{‖x‖ = r}` is null-homotopic,
then `f` extends to a continuous map on all of `E`
(`ContinuousOn.exists_continuousMap_eqOn_shell`). Inside the inner sphere the extension is a
filling of that sphere, given by `ContinuousMap.nullhomotopic_iff_exists_extension_closedBall`, and
outside the outer sphere it is constant along rays.
-/

public section

open Metric Set TauCeti

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]

/-- **Extension of a map on a shell.** Let `f` be continuous on the closed shell `r ≤ ‖x‖ ≤ s`, and
suppose that its restriction `g` to the sphere of radius `r`, read on the unit sphere, is
null-homotopic. Then `f` agrees on the shell with a continuous map defined on the whole space. -/
theorem ContinuousOn.exists_continuousMap_eqOn_shell {f : E → Y} {r s : ℝ}
    (hf : ContinuousOn f ((fun x : E ↦ ‖x‖) ⁻¹' Icc r s))
    {g : C(sphere (0 : E) 1, Y)} (hg : g.Nullhomotopic)
    (hfg : ∀ θ : sphere (0 : E) 1, f (r • (θ : E)) = g θ) :
    ∃ F : C(E, Y), EqOn F f ((fun x : E ↦ ‖x‖) ⁻¹' Icc r s) := by
  obtain ⟨B, hB⟩ := g.nullhomotopic_iff_exists_extension_closedBall.1 hg
  let y₀ : Y := B ⟨0, mem_closedBall_self zero_le_one⟩
  rcases lt_or_ge s r with hsr | hrs
  · exact ⟨.const _ y₀, by simp [Icc_eq_empty hsr.not_ge]⟩
  rcases lt_or_ge s 0 with hs | hs
  · exact ⟨.const _ y₀, fun x hx ↦ ((norm_nonneg x).trans hx.2 |>.not_gt hs).elim⟩
  have hret : Continuous (TauCeti.radialRetraction (E := E) s) :=
    (lipschitzWith_radialRetraction hs).continuous
  rcases le_or_gt r 0 with hr | hr
  · -- The shell is the whole closed ball of radius `s`.
    refine ⟨⟨f ∘ TauCeti.radialRetraction s, hf.comp_continuous hret fun x ↦ ?_⟩, fun x hx ↦ ?_⟩
    · rw [mem_preimage, norm_radialRetraction hs]
      exact ⟨hr.trans (le_min (norm_nonneg x) hs), min_le_right _ _⟩
    · rw [ContinuousMap.coe_mk, Function.comp_apply, radialRetraction_of_norm_le hx.2]
  classical
  -- On the sphere of radius `r` the filling is `f`.
  have hBf {x : E} (hx : ‖x‖ = r) :
      B (radialRetractionToClosedBall zero_le_one (r⁻¹ • x)) = f x := by
    have h1 : ‖r⁻¹ • x‖ = 1 := by
      rw [norm_smul, hx, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
    rw [radialRetractionToClosedBall_of_norm_le zero_le_one h1.le,
      hB ⟨_, mem_sphere_zero_iff_norm.2 h1⟩, ← hfg, smul_inv_smul₀ hr.ne']
  refine ⟨⟨fun x ↦ if ‖x‖ ≤ r then B (radialRetractionToClosedBall zero_le_one (r⁻¹ • x)) else
    f (TauCeti.radialRetraction s x), continuous_if_le continuous_norm continuous_const
      (Continuous.continuousOn ?_) (hf.comp ?_ fun x hx ↦ ?_) fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · exact B.continuous.comp ((continuous_radialRetractionToClosedBall zero_le_one).comp
      (continuous_const_smul _))
  · exact hret.continuousOn
  · rw [mem_preimage, norm_radialRetraction hs]
    exact ⟨le_min hx hrs, min_le_right _ _⟩
  · rw [hBf hx, radialRetraction_of_norm_le (hx.trans_le hrs)]
  · rw [ContinuousMap.coe_mk]
    split_ifs with h
    · exact hBf (h.antisymm hx.1)
    · rw [radialRetraction_of_norm_le hx.2]
