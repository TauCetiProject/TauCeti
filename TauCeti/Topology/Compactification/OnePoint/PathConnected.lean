/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Connected.PathConnected
import TauCeti.Topology.Path.Extend.Real

/-!
# Paths in the one-point compactification

A ray in `X` that leaves every closed compact set becomes a path to `∞` in the one-point
compactification `OnePoint X`. So the one-point compactification of a path-connected space that
contains such a ray is path-connected. This applies to every nontrivial Hausdorff real topological
vector space, of finite or infinite dimension.

## Main declarations

* `ContinuousOn.joined_coe_infty_of_tendsto`: the starting point of a ray that leaves every closed
  compact set is joined to `∞`.
* `ContinuousOn.pathConnectedSpace_onePoint_of_tendsto`: a path-connected space with such a ray has
  a path-connected one-point compactification.
* `OnePoint.instPathConnectedSpace`: the one-point compactification of a nontrivial Hausdorff real
  topological vector space is path-connected.
-/

public section

open Filter Set Topology
open scoped OnePoint unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- A ray in `X` that leaves every closed compact set joins its starting point to `∞` in the
one-point compactification of `X`. -/
theorem ContinuousOn.joined_coe_infty_of_tendsto {f : ℝ → X} (hf : ContinuousOn f (Ici 0))
    (h : Tendsto f atTop (coclosedCompact X)) : Joined (f 0 : OnePoint X) ∞ := by
  -- Reparametrise the ray on the whole line by the exponential function.
  have hexp : Continuous fun t : ℝ ↦ f (Real.exp t) :=
    hf.comp_continuous Real.continuous_exp fun t ↦ (Real.exp_pos t).le
  have h0 : Tendsto (fun t : ℝ ↦ f (Real.exp t)) atBot (𝓝 (f 0)) :=
    (hf 0 self_mem_Ici).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot, .of_forall fun t ↦ (Real.exp_pos t).le⟩)
  exact ⟨Path.ofTendstoAtBotAtTop (OnePoint.continuous_coe.comp hexp)
    ((OnePoint.continuous_coe.tendsto _).comp h0)
    (OnePoint.tendsto_coe_infty.comp (h.comp Real.tendsto_exp_atTop))⟩

/-- If a path-connected space contains a ray that leaves every closed compact set, its one-point
compactification is path-connected. -/
theorem ContinuousOn.pathConnectedSpace_onePoint_of_tendsto [PathConnectedSpace X] {f : ℝ → X}
    (hf : ContinuousOn f (Ici 0)) (h : Tendsto f atTop (coclosedCompact X)) :
    PathConnectedSpace (OnePoint X) := by
  have key (z : OnePoint X) : Joined z ∞ := by
    induction z using OnePoint.rec with
    | infty => exact .refl _
    | coe x =>
      exact ((PathConnectedSpace.joined x (f 0)).map OnePoint.continuous_coe).trans
        (hf.joined_coe_infty_of_tendsto h)
  exact ⟨⟨∞⟩, fun x y ↦ (key x).trans (key y).symm⟩

/-- The one-point compactification of a nontrivial Hausdorff real topological vector space is
path-connected. The proof only uses multiplication by scalars, so no addition is assumed, and
Hausdorffness is needed only in the form of the `T₁` axiom. -/
instance OnePoint.instPathConnectedSpace {E : Type*} [Zero E] [MulActionWithZero ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [T1Space E] [Nontrivial E] :
    PathConnectedSpace (OnePoint E) := by
  have h0 (x : E) : Joined 0 x := ⟨⟨⟨fun t : I ↦ (t : ℝ) • x, by fun_prop⟩, by simp, by simp⟩⟩
  have : PathConnectedSpace E := ⟨⟨0⟩, fun x y ↦ (h0 x).symm.trans (h0 y)⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ContinuousOn.pathConnectedSpace_onePoint_of_tendsto (f := fun t : ℝ ↦ t • v)
    (by fun_prop) (hasBasis_coclosedCompact.tendsto_right_iff.2 fun K ⟨_, hK⟩ ↦ ?_)
  -- For `s` near `0`, no point of `s • K` is `v`; take `s = t⁻¹` for large `t`.
  have hK0 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k ∈ K, s • k ≠ v :=
    hK.eventually_forall_of_forall_eventually fun k _ ↦
      (continuous_smul.continuousAt (x := ((0 : ℝ), k))).eventually_ne (by simpa using hv.symm)
  filter_upwards [tendsto_inv_atTop_zero.eventually hK0, eventually_ne_atTop 0] with t ht ht0 hmem
  exact ht _ hmem (inv_smul_smul₀ ht0 v)
