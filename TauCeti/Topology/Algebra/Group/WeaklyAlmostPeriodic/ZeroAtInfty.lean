/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Topology.Algebra.Group.WeaklyAlmostPeriodic.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.ZeroAtInfty
import TauCeti.Topology.Algebra.Group.UCB.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.ContinuousMap.Bounded.ZeroAtInfty
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Functions vanishing at infinity are weakly almost periodic

On a topological group `G`, every continuous function that vanishes at infinity is weakly almost
periodic (`BoundedContinuousFunction.isWeaklyAlmostPeriodic_of_tendsto_cocompact`). When `G` is
not compact, a nonzero function of this kind is not almost periodic, so weak almost periodicity is
then strictly weaker than almost periodicity as soon as `C₀(G)` is nonzero.

Consider a sequence of translates of `f` by `x n`. If `x` has a cluster point, then a subsequence
of the translates converges uniformly, because the translates of `f` depend continuously on the
translating element. Otherwise `x` tends to infinity, so the translates tend to `0` pointwise; they
are bounded, hence they tend to `0` weakly in `C₀(G)`
(`ZeroAtInftyContinuousMap.tendsto_toWeakSpace_iff`).

## References

* R. B. Burckel, *Weakly Almost Periodic Functions on Semigroups*, Gordon and Breach, 1970.
* J. F. Berglund, H. D. Junghenn and P. Milnes, *Analysis on Semigroups*, Wiley, 1989.
-/

public section

open Bornology Filter Set Topology
open scoped BoundedContinuousFunction ZeroAtInfty

variable {G 𝕜 : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace BoundedContinuousFunction

/-- If `f` vanishes at infinity on a topological group and `x n → ∞`, then the translates
`y ↦ f (x n * y)` tend weakly to `0`. -/
@[to_additive (dont_translate := 𝕜)
  /-- If `f` vanishes at infinity on a topological additive group and `x n → ∞`, then the translates
  `y ↦ f (x n + y)` tend weakly to `0`. -/]
theorem tendsto_toWeakSpace_compContinuous_mulLeft_zero {f : G →ᵇ 𝕜}
    (hf : Tendsto f (cocompact G) (𝓝 0)) {x : ℕ → G} (hx : Tendsto x atTop (cocompact G)) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 (G →ᵇ 𝕜) (f.compContinuous (ContinuousMap.mulLeft (x n))))
      atTop (𝓝 (toWeakSpace 𝕜 (G →ᵇ 𝕜) 0)) := by
  -- The translates of `f`, as elements of `C₀(G, 𝕜)`.
  let u (n : ℕ) : C₀(G, 𝕜) :=
    ⟨(f.compContinuous (ContinuousMap.mulLeft (x n))).toContinuousMap,
      hf.comp (Homeomorph.mulLeft (x n)).isClosedEmbedding.tendsto_cocompact⟩
  have hu : Tendsto (fun n ↦ toWeakSpace 𝕜 C₀(G, 𝕜) (u n)) atTop
      (𝓝 (toWeakSpace 𝕜 C₀(G, 𝕜) 0)) := by
    refine ZeroAtInftyContinuousMap.tendsto_toWeakSpace_iff.2
      ⟨isBounded_iff_forall_norm_le.2 ⟨‖f‖, ?_⟩, fun y ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun y ↦ f.norm_coe_le_norm _
    · exact hf.comp ((Homeomorph.mulRight y).isClosedEmbedding.tendsto_cocompact.comp hx)
  let T : C₀(G, 𝕜) →L[𝕜] (G →ᵇ 𝕜) := (ZeroAtInftyContinuousMap.toBCFₗᵢ 𝕜).toContinuousLinearMap
  have htrans (n : ℕ) : T (u n) = f.compContinuous (ContinuousMap.mulLeft (x n)) :=
    (ZeroAtInftyContinuousMap.toBCFₗᵢ_apply 𝕜 (u n)).trans (by ext; rfl)
  simpa only [htrans, map_zero] using T.tendsto_toWeakSpace_comp hu

/-- A continuous function on a topological group that vanishes at infinity is weakly almost
periodic. -/
@[to_additive (dont_translate := 𝕜) isAddWeaklyAlmostPeriodic_of_tendsto_cocompact
  /-- A continuous function on a topological additive group that vanishes at infinity is weakly
  almost periodic. -/]
theorem isWeaklyAlmostPeriodic_of_tendsto_cocompact {f : G →ᵇ 𝕜}
    (hf : Tendsto f (cocompact G) (𝓝 0)) : f.IsWeaklyAlmostPeriodic := by
  refine isWeaklyAlmostPeriodic_iff_forall_exists_subseq.2 fun x ↦ ?_
  by_cases hx : ∃ a, MapClusterPt a atTop x
  · obtain ⟨a, ha⟩ := hx
    -- The translates of `f` depend continuously on the translating element.
    have hcont : Tendsto (fun b ↦ f.compContinuous (ContinuousMap.mulLeft b)) (𝓝 a)
        (𝓝 (f.compContinuous (ContinuousMap.mulLeft a))) := by
      have h := ((continuous_compContinuous (ContinuousMap.mulLeft a)).tendsto f).comp
        (TauCeti.mem_ucbSubalgebra_iff_tendsto.1 <|
          TauCeti.mem_ucbSubalgebra_of_tendsto_cocompact hf)
      have ha' : Tendsto (fun b ↦ b * a⁻¹) (𝓝 a) (𝓝 1) :=
        (continuous_mul_const a⁻¹).tendsto' a 1 (mul_inv_cancel a)
      refine (h.comp ha').congr fun b ↦ ?_
      ext y
      simp
    obtain ⟨σ, hσ, hlim⟩ := (ha.continuousAt_comp hcont).tendsto_subseq
    exact ⟨_, σ, hσ, ((toWeakSpaceCLM 𝕜 (G →ᵇ 𝕜)).continuous.tendsto _).comp hlim⟩
  · refine ⟨0, id, strictMono_id, tendsto_toWeakSpace_compContinuous_mulLeft_zero hf ?_⟩
    refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK ↦ ?_
    by_contra h
    obtain ⟨a, -, ha⟩ := hK.exists_mapClusterPt_of_frequently (l := atTop) (f := x)
      (by simpa [Filter.Frequently] using h)
    exact hx ⟨a, ha⟩

end BoundedContinuousFunction

/-- Functions in `C₀(G, 𝕜)` are weakly almost periodic. -/
@[to_additive (dont_translate := 𝕜) ZeroAtInftyContinuousMap.isAddWeaklyAlmostPeriodic_toBCF
  /-- Functions in `C₀(G, 𝕜)` are weakly almost periodic. -/]
theorem ZeroAtInftyContinuousMap.isWeaklyAlmostPeriodic_toBCF (f : C₀(G, 𝕜)) :
    f.toBCF.IsWeaklyAlmostPeriodic :=
  BoundedContinuousFunction.isWeaklyAlmostPeriodic_of_tendsto_cocompact
    (BoundedContinuousFunction.mem_range_toBCF_iff.1 (mem_range_self f))
