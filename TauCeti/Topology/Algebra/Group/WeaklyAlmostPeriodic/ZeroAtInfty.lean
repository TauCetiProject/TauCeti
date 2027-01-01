/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Topology.Algebra.Group.WeaklyAlmostPeriodic.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.ZeroAtInfty
import TauCeti.Topology.Algebra.Group.UCB.Translation
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.ContinuousMap.Bounded.ZeroAtInfty
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Functions vanishing at infinity are weakly almost periodic

On a topological group `G`, every continuous function with a limit at infinity is weakly almost
periodic (`BoundedContinuousFunction.isWeaklyAlmostPeriodic_of_tendsto_cocompact`). In particular
this holds for functions vanishing at infinity
(`ZeroAtInftyContinuousMap.isWeaklyAlmostPeriodic_toBCF`). When `G` is not compact, a nonzero
function vanishing at infinity is not almost periodic, so weak almost periodicity is then strictly
weaker than almost periodicity as soon as `C₀(G)` is nonzero.

Consider a sequence of translates of `f` by `x n`. If `x` has a cluster point, then a subsequence
of the translates converges uniformly, because the translates of `f` depend continuously on the
translating element. Otherwise `x` tends to infinity. If `c` is the limit of `f` at infinity, then
the translates of `f - c` tend to `0` pointwise; they are bounded, hence they tend to `0` weakly in
`C₀(G)` (`ZeroAtInftyContinuousMap.tendsto_toWeakSpace_iff`), and the translates of `f` tend weakly
to the constant `c`.

## References

* R. B. Burckel, *Weakly Almost Periodic Functions on Semigroups*, Gordon and Breach, 1970.
* J. F. Berglund, H. D. Junghenn and P. Milnes, *Analysis on Semigroups*, Wiley, 1989.
-/

public section

open Bornology Filter Set Topology
open scoped BoundedContinuousFunction ZeroAtInfty

variable {G 𝕜 : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]

namespace BoundedContinuousFunction

/-- If `f` tends to `c` at infinity on a group with separately continuous multiplication and
`x n → ∞`, then the translates `y ↦ f (x n * y)` tend weakly to the constant function `c`. -/
@[to_additive (dont_translate := 𝕜)
  /-- If `f` tends to `c` at infinity on an additive group with separately continuous addition and
  `x n → ∞`, then the translates `y ↦ f (x n + y)` tend weakly to the constant function `c`. -/]
theorem tendsto_toWeakSpace_compContinuous_mulLeft [SeparatelyContinuousMul G] {f : G →ᵇ 𝕜} {c : 𝕜}
    (hf : Tendsto f (cocompact G) (𝓝 c)) {x : ℕ → G} (hx : Tendsto x atTop (cocompact G)) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 (G →ᵇ 𝕜) (f.compContinuous (ContinuousMap.mulLeft (x n))))
      atTop (𝓝 (toWeakSpace 𝕜 (G →ᵇ 𝕜) (const G c))) := by
  have hf₀ : Tendsto (f - const G c) (cocompact G) (𝓝 0) :=
    (sub_self c ▸ hf.sub_const c).congr fun y ↦ by simp
  -- The translates of `f - c`, as elements of `C₀(G, 𝕜)`.
  let u (n : ℕ) : C₀(G, 𝕜) :=
    ⟨((f - const G c).compContinuous (ContinuousMap.mulLeft (x n))).toContinuousMap,
      hf₀.comp (Homeomorph.mulLeft (x n)).isClosedEmbedding.tendsto_cocompact⟩
  have hu_apply (n : ℕ) (y : G) : u n y = (f - const G c) (x n * y) := rfl
  have hu : Tendsto (fun n ↦ toWeakSpace 𝕜 C₀(G, 𝕜) (u n)) atTop
      (𝓝 (toWeakSpace 𝕜 C₀(G, 𝕜) 0)) := by
    refine ZeroAtInftyContinuousMap.tendsto_toWeakSpace_iff.2
      ⟨isBounded_iff_forall_norm_le.2 ⟨‖f - const G c‖, ?_⟩, fun y ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).2 fun y ↦ ?_
      rw [hu_apply]
      exact norm_coe_le_norm _ _
    · simpa only [hu_apply, zero_apply, Function.comp_def, Homeomorph.coe_mulRight] using
        hf₀.comp ((Homeomorph.mulRight y).isClosedEmbedding.tendsto_cocompact.comp hx)
  let T : C₀(G, 𝕜) →L[𝕜] (G →ᵇ 𝕜) := (ZeroAtInftyContinuousMap.toBCFₗᵢ 𝕜).toContinuousLinearMap
  have htrans (n : ℕ) :
      T (u n) + const G c = f.compContinuous (ContinuousMap.mulLeft (x n)) := by
    ext y
    simp [T, hu_apply]
  simpa only [← map_add, htrans, map_zero, zero_add] using
    (T.tendsto_toWeakSpace_comp hu).add_const (toWeakSpace 𝕜 (G →ᵇ 𝕜) (const G c))

/-- A continuous function on a topological group that has a limit at infinity is weakly almost
periodic. -/
@[to_additive (dont_translate := 𝕜) isAddWeaklyAlmostPeriodic_of_tendsto_cocompact
  /-- A continuous function on a topological additive group that has a limit at infinity is weakly
  almost periodic. -/]
theorem isWeaklyAlmostPeriodic_of_tendsto_cocompact [IsTopologicalGroup G] {f : G →ᵇ 𝕜} {c : 𝕜}
    (hf : Tendsto f (cocompact G) (𝓝 c)) : f.IsWeaklyAlmostPeriodic := by
  refine isWeaklyAlmostPeriodic_iff_forall_exists_subseq.2 fun x ↦ ?_
  by_cases hx : ∃ a, MapClusterPt a atTop x
  · obtain ⟨a, ha⟩ := hx
    -- The translates of `f` depend continuously on the translating element.
    have hcont := (TauCeti.continuous_compContinuous_mulLeft
      (TauCeti.mem_ucbSubalgebra_of_tendsto_cocompact hf)).tendsto a
    obtain ⟨σ, hσ, hlim⟩ := (ha.continuousAt_comp hcont).tendsto_subseq
    exact ⟨_, σ, hσ, ((toWeakSpaceCLM 𝕜 (G →ᵇ 𝕜)).continuous.tendsto _).comp hlim⟩
  · refine ⟨const G c, id, strictMono_id, tendsto_toWeakSpace_compContinuous_mulLeft hf ?_⟩
    refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK ↦ ?_
    by_contra h
    obtain ⟨a, -, ha⟩ := hK.exists_mapClusterPt_of_frequently (l := atTop) (f := x)
      (by simpa [Filter.Frequently] using h)
    exact hx ⟨a, ha⟩

end BoundedContinuousFunction

/-- Functions in `C₀(G, 𝕜)` are weakly almost periodic. -/
@[to_additive (dont_translate := 𝕜) ZeroAtInftyContinuousMap.isAddWeaklyAlmostPeriodic_toBCF
  /-- Functions in `C₀(G, 𝕜)` are weakly almost periodic. -/]
theorem ZeroAtInftyContinuousMap.isWeaklyAlmostPeriodic_toBCF [IsTopologicalGroup G]
    (f : C₀(G, 𝕜)) : f.toBCF.IsWeaklyAlmostPeriodic :=
  BoundedContinuousFunction.isWeaklyAlmostPeriodic_of_tendsto_cocompact
    (BoundedContinuousFunction.mem_range_toBCF_iff.1 (mem_range_self f))
