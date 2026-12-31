/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Topology.Homotopy.CylinderLoops
public import TauCeti.Topology.Homotopy.LoopRotation
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Topology.Path.Extend.Real

/-!
# The rotation cylinder of a periodic curve

Let `f` be a `1`-periodic curve in a topological space. Rotating the loop `t ↦ f t` by `θ` is the
free homotopy of the loops `t ↦ f (t + s θ)`, `0 ≤ s ≤ 1` (`TauCeti.rotationHomotopy`). This file
writes this annulus as a cylinder over the real line, the *rotation cylinder*
`u(s, t) = f (t + χ(s) θ)` for the smooth cutoff `χ(s) = Real.smoothTransition (-s)`, which is `1`
for `s ≤ -1` and `0` for `s ≥ 0` (`TauCeti.rotationCylinder`). Its loops run from the rotated loop
at `-∞` to the loop at `∞`, and the free homotopy of loops they sweep out is the rotation homotopy
with its time reparametrized
(`TauCeti.exists_cylinderLoopHomotopy_rotationCylinder_eq_reparamTime`). So what is known about
asymptotic cylinders applies to rotations.

## Main definitions

* `TauCeti.rotationCylinder`: the cylinder swept out by rotating a curve.

## Main results

* `TauCeti.tendsto_cylinderLoops_rotationCylinder_atTop`,
  `TauCeti.tendsto_cylinderLoops_rotationCylinder_atBot`: the loops of the rotation cylinder
  converge to the loop and to the rotated loop.
* `TauCeti.exists_cylinderLoopHomotopy_rotationCylinder_eq_reparamTime`: the rotation cylinder
  sweeps out the rotation.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
-/

public section

noncomputable section

open Function Set Filter ContinuousMap
open scoped Topology

namespace TauCeti

local notation "𝕀" => unitInterval

/-! ### The rotation cylinder -/

variable {X : Type*}

/-- The **rotation cylinder** `(s, t) ↦ f (t + χ(s) θ)` of a curve `f` and an angle `θ`, for the
smooth cutoff `χ(s) = Real.smoothTransition (-s)`: it is `f (t + θ)` for `s ≤ -1` and `f t` for
`s ≥ 0`. -/
def rotationCylinder (f : ℝ → X) (θ : ℝ) (z : ℝ × ℝ) : X :=
  f (z.2 + Real.smoothTransition (-z.1) * θ)

theorem rotationCylinder_apply (f : ℝ → X) (θ : ℝ) (z : ℝ × ℝ) :
    rotationCylinder f θ z = f (z.2 + Real.smoothTransition (-z.1) * θ) :=
  (rfl)

/-- The rotation cylinder is the composite of the curve with `(s, t) ↦ t + χ(s) θ`. -/
theorem rotationCylinder_eq_comp (f : ℝ → X) (θ : ℝ) :
    rotationCylinder f θ = f ∘ fun z : ℝ × ℝ ↦ z.2 + Real.smoothTransition (-z.1) * θ :=
  (rfl)

/-- The rotation cylinder is the curve `f` for `s ≥ 0`. -/
theorem rotationCylinder_of_nonneg (f : ℝ → X) (θ : ℝ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    rotationCylinder f θ (s, t) = f t := by
  rw [rotationCylinder_apply, Real.smoothTransition.zero_of_nonpos (by simpa using hs), zero_mul,
    add_zero]

/-- The rotation cylinder is the rotated curve `t ↦ f (t + θ)` for `s ≤ -1`. -/
theorem rotationCylinder_of_le_neg_one (f : ℝ → X) (θ : ℝ) {s : ℝ} (hs : s ≤ -1) (t : ℝ) :
    rotationCylinder f θ (s, t) = f (t + θ) := by
  rw [rotationCylinder_apply, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The rotation cylinder of a `1`-periodic curve has period one in its second coordinate. -/
theorem rotationCylinder_add_one {f : ℝ → X} (hp : Periodic f 1) (θ : ℝ) (z : ℝ × ℝ) :
    rotationCylinder f θ (z.1, z.2 + 1) = rotationCylinder f θ z := by
  rw [rotationCylinder_apply, rotationCylinder_apply, add_right_comm, hp]

/-- The rotation cylinder of a `1`-periodic curve agrees on the two boundary lines `t = 0` and
`t = 1`, so its loops are closed. -/
theorem rotationCylinder_mk_zero_eq_rotationCylinder_mk_one {f : ℝ → X} (hp : Periodic f 1)
    (θ s : ℝ) :
    rotationCylinder f θ (s, 0) = rotationCylinder f θ (s, 1) := by
  simpa using (rotationCylinder_add_one hp θ (s, 0)).symm

variable [TopologicalSpace X] {x y : X} {f : ℝ → X} {γ : Path x x} {γ' : Path y y} {θ : ℝ}

theorem continuous_rotationCylinder (hf : Continuous f) (θ : ℝ) :
    Continuous (rotationCylinder f θ) :=
  hf.comp (continuous_snd.add
    ((Real.smoothTransition.continuous.comp continuous_fst.neg).mul continuous_const))

/-- The rotation cylinder converges to the curve `f` as `s → ∞`. -/
theorem tendsto_rotationCylinder_atTop (hf : Continuous f) (θ t : ℝ) :
    Tendsto (rotationCylinder f θ) (atTop ×ˢ 𝓝 t) (𝓝 (f t)) :=
  ((hf.tendsto t).comp tendsto_snd).congr' <| by
    filter_upwards [(eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 t)] with z hz
    exact (rotationCylinder_of_nonneg f θ hz z.2).symm

/-- The rotation cylinder converges to the rotated curve as `s → -∞`. -/
theorem tendsto_rotationCylinder_atBot (hf : Continuous f) (θ t : ℝ) :
    Tendsto (rotationCylinder f θ) (atBot ×ˢ 𝓝 t) (𝓝 (f (t + θ))) :=
  (((hf.comp (continuous_add_const θ)).tendsto t).comp tendsto_snd).congr' <| by
    filter_upwards [(eventually_le_atBot (-1 : ℝ)).prod_inl (𝓝 t)] with z hz
    exact (rotationCylinder_of_le_neg_one f θ hz z.2).symm

theorem tendsto_cylinderLoops_rotationCylinder_atTop (hf : Continuous f) (θ : ℝ)
    (hγ : ∀ t : 𝕀, γ t = f t) :
    Tendsto (cylinderLoops (rotationCylinder f θ) (continuous_rotationCylinder hf θ)) atTop
      (𝓝 γ.toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto _ fun t ↦ (hγ t) ▸
    (tendsto_rotationCylinder_atTop hf θ t).comp
      (tendsto_id.prodMap (continuous_subtypeVal.tendsto t))

theorem tendsto_cylinderLoops_rotationCylinder_atBot (hf : Continuous f) (θ : ℝ)
    (hγ' : ∀ t : 𝕀, γ' t = f (t + θ)) :
    Tendsto (cylinderLoops (rotationCylinder f θ) (continuous_rotationCylinder hf θ)) atBot
      (𝓝 γ'.toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto _ fun t ↦ (hγ' t) ▸
    (tendsto_rotationCylinder_atBot hf θ t).comp
      (tendsto_id.prodMap (continuous_subtypeVal.tendsto t))

/-- **The rotation cylinder sweeps out the rotation.** The free homotopy of loops swept out by the
rotation cylinder is `TauCeti.rotationHomotopy` with its time reparametrized by a continuous
self-map of the unit interval fixing `0` and `1`. -/
theorem exists_cylinderLoopHomotopy_rotationCylinder_eq_reparamTime (hf : Continuous f)
    (hp : Periodic f 1) (hγ : ∀ t : 𝕀, γ t = f t) (hγ' : ∀ t : 𝕀, γ' t = f (t + θ)) :
    ∃ (r : 𝕀 → 𝕀) (hr : Continuous r) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1),
      cylinderLoopHomotopy (continuous_rotationCylinder hf θ)
          (rotationCylinder_mk_zero_eq_rotationCylinder_mk_one hp θ)
          (tendsto_cylinderLoops_rotationCylinder_atBot hf θ hγ')
          (tendsto_cylinderLoops_rotationCylinder_atTop hf θ hγ) =
        (rotationHomotopy hf hp θ hγ hγ').reparamTime r hr hr₀ hr₁ := by
  -- The cutoff `s ↦ χ(s)` tends to `1` as `s → -∞` and to `0` as `s → ∞`, so in the parameter
  -- `1 - sigmoid s` of `cylinderLoopHomotopy` it is a path from `0` to `1`.
  let χ (s : ℝ) : 𝕀 := ⟨Real.smoothTransition (-s), Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩
  have hχ : Continuous χ := (Real.smoothTransition.continuous.comp continuous_neg).subtype_mk _
  have h₀ : Tendsto χ atBot (𝓝 1) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with s hs
    exact Subtype.ext (Real.smoothTransition.one_of_one_le (by linarith)).symm
  have h₁ : Tendsto χ atTop (𝓝 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact Subtype.ext (Real.smoothTransition.zero_of_nonpos (by linarith)).symm
  let ρ := (Path.ofTendstoAtBotAtTop hχ h₀ h₁).symm
  refine ⟨ρ, ρ.continuous, ρ.source, ρ.target, HomotopyWith.ext_of_mem_Ioo fun r t hr ↦ ?_⟩
  have hs := unitInterval.sigmoid_log_div_one_sub (r := unitInterval.symm r)
    (by simpa using hr.2) (by simpa using hr.1)
  obtain ⟨s, rfl⟩ : ∃ s, r = unitInterval.symm (unitInterval.sigmoid s) :=
    ⟨_, by rw [hs, unitInterval.symm_symm]⟩
  rw [cylinderLoopHomotopy_apply_symm_sigmoid, HomotopyWith.reparamTime_apply,
    rotationHomotopy_apply, rotationCylinder_apply]
  simp [ρ, χ, Path.symm_apply]

end TauCeti
