/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Compactification.OnePoint.Separation
import TauCeti.Topology.Path.Extend.Real
import TauCeti.Topology.Path.LoopCancellation

/-!
# Paths and arcs in the one-point compactification

A ray in `X` that leaves every closed compact set becomes a path to `∞` in the one-point
compactification `OnePoint X`. So the one-point compactification of a path-connected space that
contains such a ray is path-connected. This applies to every nontrivial Hausdorff real topological
vector space, of finite or infinite dimension.

If `X` is Hausdorff and compactly coherent, for instance metrizable, then two distinct points of
`OnePoint X` that are joined by a path are joined by an arc, that is, by an injective path. This
does not ask `X` to be locally compact, so `OnePoint X` need not be Hausdorff: what the proof uses
is that compact subsets of `OnePoint X`, in particular ranges of paths, are closed.

## Main declarations

* `OnePoint.joined_coe_infty_of_tendsto`: the starting point of a ray that leaves every closed
  compact set is joined to `∞`.
* `OnePoint.pathConnectedSpace_of_tendsto`: a path-connected space with such a ray has a
  path-connected one-point compactification.
* `OnePoint.instPathConnectedSpace`: the one-point compactification of a nontrivial Hausdorff real
  topological vector space is path-connected.
* `OnePoint.exists_injective_path_of_joined`: distinct points of `OnePoint X` that are joined by a
  path are joined by an injective path, for `X` Hausdorff and compactly coherent.
-/

public section

open Filter Function Set Topology
open scoped OnePoint

namespace OnePoint

variable {X : Type*} [TopologicalSpace X]

/-- A ray in `X` that leaves every closed compact set joins its starting point to `∞` in the
one-point compactification of `X`. -/
theorem joined_coe_infty_of_tendsto {f : ℝ → X} (hf : ContinuousOn f (Ici 0))
    (h : Tendsto f atTop (coclosedCompact X)) : Joined (f 0 : OnePoint X) ∞ := by
  -- Reparametrise the ray on the whole line by the exponential function.
  have hexp : Continuous fun t : ℝ ↦ f (Real.exp t) :=
    hf.comp_continuous Real.continuous_exp fun t ↦ (Real.exp_pos t).le
  have h0 : Tendsto (fun t : ℝ ↦ f (Real.exp t)) atBot (𝓝 (f 0)) :=
    (hf 0 self_mem_Ici).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot, .of_forall fun t ↦ (Real.exp_pos t).le⟩)
  exact ⟨Path.ofTendstoAtBotAtTop (continuous_coe.comp hexp)
    ((continuous_coe.tendsto _).comp h0)
    (tendsto_coe_infty.comp (h.comp Real.tendsto_exp_atTop))⟩

/-- If a path-connected space contains a ray that leaves every closed compact set, its one-point
compactification is path-connected. -/
theorem pathConnectedSpace_of_tendsto [PathConnectedSpace X] {f : ℝ → X}
    (hf : ContinuousOn f (Ici 0)) (h : Tendsto f atTop (coclosedCompact X)) :
    PathConnectedSpace (OnePoint X) := by
  have key (z : OnePoint X) : Joined z ∞ := by
    induction z using OnePoint.rec with
    | infty => exact .refl _
    | coe x =>
      exact ((PathConnectedSpace.joined x (f 0)).map continuous_coe).trans
        (joined_coe_infty_of_tendsto hf h)
  exact ⟨⟨∞⟩, fun x y ↦ (key x).trans (key y).symm⟩

/-- The one-point compactification of a nontrivial Hausdorff real topological vector space is
path-connected. -/
instance instPathConnectedSpace {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [Nontrivial E] :
    PathConnectedSpace (OnePoint E) := by
  have : PathConnectedSpace E := IsTopologicalAddGroup.pathConnectedSpace
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine pathConnectedSpace_of_tendsto (f := fun t : ℝ ↦ t • v) (by fun_prop) ?_
  rw [coclosedCompact_eq_cocompact]
  exact (isClosedEmbedding_smul_left hv).tendsto_cocompact.mono_left atTop_le_cocompact

/-- Let `X` be a Hausdorff compactly coherent space, for instance a metrizable one. Distinct points
of its one-point compactification that are joined by a path are joined by an injective path, even if
`X` is not locally compact and the compactification is therefore not Hausdorff. -/
theorem exists_injective_path_of_joined [T2Space X] [CompactlyCoherentSpace X] {x y : OnePoint X}
    (h : Joined x y) (hxy : x ≠ y) : ∃ γ : Path x y, Injective γ :=
  (h.somePath.exists_injective_path_range_subset_of_isClosed_range
    (fun _ _ γ ↦ isClosed_of_isCompact (isCompact_range γ.continuous)) hxy).imp fun _ ↦ And.left

end OnePoint
