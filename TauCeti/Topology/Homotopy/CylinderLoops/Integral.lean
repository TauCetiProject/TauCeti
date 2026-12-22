/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Topology.Homotopy.CylinderLoops
import TauCeti.MeasureTheory.Integral.IntervalIntegral.JointConvergence

/-!
# Integrals along the converging loops of a cylinder

If the loops `t ↦ u(s, t)` of a cylinder (`TauCeti.cylinderLoops`) converge in `C(I, M)` to a loop
`γ'`, then for a continuous time-dependent function `H` on `M` the integrals
`∫₀¹ H(t, u(s, t)) dt` converge to `∫₀¹ H(t, γ'(t)) dt`
(`TauCeti.tendsto_intervalIntegral_of_tendsto_cylinderLoops`). Convergence in `C(I, M)` gives
joint convergence of `u(s, t)` in `(s, t)`, to which
`TauCeti.tendsto_intervalIntegral_comp_of_tendsto_prod` applies.
-/

public section

open Set Function MeasureTheory Filter
open scoped Topology

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] {u : ℝ × ℝ → M}

/-- **The integrals along converging loops of a cylinder.** If the loops `t ↦ u(s, t)` of a
cylinder converge in `C(I, M)` to a loop `γ'`, then for a continuous time-dependent Hamiltonian
`H` the terms `∫₀¹ H(t, u(s, t)) dt` converge to `∫₀¹ H(t, γ'(t)) dt`. -/
theorem tendsto_intervalIntegral_of_tendsto_cylinderLoops {H : ℝ → M → ℝ}
    (hH : Continuous (uncurry H)) (hu : Continuous u) {l : Filter ℝ} [l.IsCountablyGenerated]
    {x : M} {γ' : Path x x} (h : Tendsto (cylinderLoops u hu) l (𝓝 γ'.toContinuousMap)) :
    Tendsto (fun s ↦ ∫ t in (0 : ℝ)..1, H t (u (s, t))) l
      (𝓝 (∫ t in (0 : ℝ)..1, H t (γ'.extend t))) := by
  refine tendsto_intervalIntegral_comp_of_tendsto_prod (γ := fun s t ↦ u (s, t)) hH
    (Eventually.of_forall fun s ↦ (by fun_prop : Continuous fun t : ℝ ↦ u (s, t)).continuousOn)
    fun t _ ↦ ?_
  -- Evaluation `C(I, M) × I → M` is continuous, so the loops converge jointly in `(s, t)`.
  have hev : Tendsto (fun p : ℝ × ℝ ↦ cylinderLoops u hu p.1 (projIcc 0 1 zero_le_one p.2))
      (l ×ˢ 𝓝[uIcc 0 1] t) (𝓝 (γ'.toContinuousMap (projIcc 0 1 zero_le_one t))) :=
    (continuous_eval.tendsto (γ'.toContinuousMap, (projIcc 0 1 zero_le_one t : unitInterval))).comp
      ((h.comp tendsto_fst).prodMk_nhds (((continuous_projIcc (h := zero_le_one)).tendsto t).comp
        (tendsto_snd.mono_right nhdsWithin_le_nhds)))
  refine hev.congr' ((tendsto_snd.eventually eventually_mem_nhdsWithin).mono fun p hp ↦ ?_)
  rw [uIcc_of_le zero_le_one] at hp
  simp [projIcc_of_mem zero_le_one hp]

end TauCeti
