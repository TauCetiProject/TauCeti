/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Limits of uniformly continuous functions along arithmetic progressions

A uniformly continuous function `f` on `ℝ` that has the same limit `y` along each progression
`n ↦ n t + r` of a fixed step `t > 0` satisfies `f s → y` as `s → +∞`, that is, along `atTop`
(`UniformContinuous.tendsto_atTop_of_forall_tendsto_nat_mul_add`); this is a one-sided limit, not
one along `cocompact ℝ`. The functions `r ↦ f (n t + r)` are equicontinuous, so on the compact
interval `[0, t]` their pointwise convergence is uniform.

Uniform continuity cannot be weakened to continuity: a continuous function with bumps of height `1`
at the points `n + 1 / n` and of width less than `1 / n ^ 2` tends to `0` along every progression
of step `1`, and it does not tend to `0` as `s → +∞`.
-/

public section

open Filter Set Topology Uniformity

/-- A uniformly continuous function on `ℝ` that tends to `y` along every progression
`n ↦ n t + r` with `0 ≤ r ≤ t`, for one step `t > 0`, satisfies `f s → y` as `s → +∞`
(along `atTop`). -/
theorem UniformContinuous.tendsto_atTop_of_forall_tendsto_nat_mul_add {β : Type*} [UniformSpace β]
    {f : ℝ → β} (hf : UniformContinuous f) {y : β} {t : ℝ} (ht : 0 < t)
    (h : ∀ r ∈ Icc 0 t, Tendsto (fun n : ℕ ↦ f (n * t + r)) atTop (𝓝 y)) :
    Tendsto f atTop (𝓝 y) := by
  let F : ℕ → Icc 0 t → β := fun n r ↦ f (n * t + r)
  have hF : UniformEquicontinuous F := fun u hu ↦ by
    obtain ⟨δ, hδ, hfδ⟩ := Metric.mem_uniformity_dist.1 (hf hu)
    filter_upwards [Metric.dist_mem_uniformity hδ] with r hr n
    exact hfδ (by simpa [Real.dist_eq, Subtype.dist_eq] using hr)
  have hunif : TendstoUniformly F (fun _ ↦ y) atTop :=
    UniformFun.tendsto_iff_tendstoUniformly.1 <|
      (hF.equicontinuous.tendsto_uniformFun_iff_pi _ _).2 <|
        tendsto_pi_nhds.2 fun r ↦ h r r.property
  rw [Uniform.tendsto_nhds_right, tendsto_iff_forall_eventually_mem]
  intro u hu
  have hfloor : Tendsto (fun s : ℝ ↦ ⌊s / t⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const ht)
  filter_upwards [hfloor.eventually (hunif u hu), eventually_ge_atTop 0] with s hs hs0
  have h₁ : ⌊s / t⌋₊ * t ≤ s := (le_div_iff₀ ht).1 (Nat.floor_le (div_nonneg hs0 ht.le))
  have h₂ : s < (⌊s / t⌋₊ + 1) * t := (div_lt_iff₀ ht).1 (Nat.lt_floor_add_one _)
  simpa [F] using hs ⟨s - ⌊s / t⌋₊ * t, by linarith, by linarith⟩
