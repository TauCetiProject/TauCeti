/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual
public import TauCeti.Analysis.Normed.Lp.Dual
public import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Operator.LinearIsometry

/-!
# The bidual of the space of null families

On a discrete index type, the isometries `ZeroAtInftyContinuousMap.dualEquiv` and
`lp.dualEquiv` identify the bidual of `C₀(ι, 𝕜)` with bounded scalar families. Under this
identification the canonical map is the usual inclusion. Thus membership in its range can
be tested just on the coordinate evaluations, even for an uncountable index type.
-/

public section

noncomputable section

open Filter NormedSpace Set Topology
open scoped ENNReal ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable {𝕜 ι : Type*} [RCLike 𝕜] [TopologicalSpace ι] [DiscreteTopology ι]

variable (𝕜 ι) in
/-- Bounded families represent the bidual of the space of null families by the bilinear
series pairing with the coordinates of a functional. -/
-- Infer the target instances from precomposition so the strong dual carries its operator norm.
def bidualEquiv :=
  (lp.dualEquiv 𝕜 ι ∞ 1 ENNReal.one_ne_top).trans
    ((dualEquiv 𝕜 ι).symm.precomp (E := StrongDual 𝕜 C₀(ι, 𝕜)) 𝕜)

/-- Evaluation against a general functional in its `ℓ¹` coordinates. -/
theorem bidualEquiv_apply (a : lp (fun _ : ι ↦ 𝕜) ∞) (Λ : StrongDual 𝕜 C₀(ι, 𝕜)) :
    bidualEquiv 𝕜 ι a Λ = ∑' i, a i * (dualEquiv 𝕜 ι).symm Λ i := by
  simp [bidualEquiv, lp.dualEquiv_apply]

@[simp]
theorem bidualEquiv_apply_evalCLM (a : lp (fun _ : ι ↦ 𝕜) ∞) (i : ι) :
    bidualEquiv 𝕜 ι a (evalCLM 𝕜 i) = a i := by
  classical
  simp [bidualEquiv, dualEquiv_symm_evalCLM]

@[simp]
theorem bidualEquiv_symm_apply (Φ : StrongDual 𝕜 (StrongDual 𝕜 C₀(ι, 𝕜))) (i : ι) :
    (bidualEquiv 𝕜 ι).symm Φ i = Φ (evalCLM 𝕜 i) := by
  rw [← bidualEquiv_apply_evalCLM, LinearIsometryEquiv.apply_symm_apply]

/-- The canonical embedding sends a null family to the same family in `ℓ∞`. -/
@[simp]
theorem bidualEquiv_symm_inclusionInDoubleDual (x : C₀(ι, 𝕜)) :
    (bidualEquiv 𝕜 ι).symm (inclusionInDoubleDual 𝕜 _ x) = toLpInfty 𝕜 x := by
  ext i
  simp

@[simp]
theorem bidualEquiv_toLpInfty (x : C₀(ι, 𝕜)) :
    bidualEquiv 𝕜 ι (toLpInfty 𝕜 x) = inclusionInDoubleDual 𝕜 _ x :=
  (bidualEquiv 𝕜 ι).eq_symm_apply.mp
    (bidualEquiv_symm_inclusionInDoubleDual x).symm

/-- A bidual element comes from a null family iff its values on evaluations vanish at infinity. -/
theorem mem_range_inclusionInDoubleDual_iff {Φ : StrongDual 𝕜 (StrongDual 𝕜 C₀(ι, 𝕜))} :
    Φ ∈ range (inclusionInDoubleDual 𝕜 C₀(ι, 𝕜)) ↔
      Tendsto (fun i ↦ Φ (evalCLM 𝕜 i)) cofinite (𝓝 0) := by
  constructor
  · rintro ⟨x, rfl⟩
    simpa using x.tendsto_cofinite
  · intro h
    refine ⟨mkOfDiscrete _ h, (bidualEquiv 𝕜 ι).symm.injective ?_⟩
    ext i
    simp

/-- On an infinite index set the constant one in the bidual is outside the canonical image. -/
theorem bidualEquiv_one_notMem_range_inclusionInDoubleDual [Infinite ι] :
    bidualEquiv 𝕜 ι 1 ∉ range (inclusionInDoubleDual 𝕜 C₀(ι, 𝕜)) := by
  rw [mem_range_inclusionInDoubleDual_iff]
  simp [tendsto_const_nhds_iff]

end ZeroAtInftyContinuousMap
