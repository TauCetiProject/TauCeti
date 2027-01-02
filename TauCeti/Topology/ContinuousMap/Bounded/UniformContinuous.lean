/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Data.Real.Supremum
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Bounded uniformly continuous functions

`BoundedContinuousFunction.uniformContinuousSubmodule` is the closed vector subspace of bounded
continuous functions consisting of uniformly continuous functions. Its norm is the inherited
supremum norm, and its carrier is a Banach space whenever the target is complete. This is the
natural space for initial data whose diffusion evolution attains its trace in supremum norm;
bounded continuity alone does not imply uniform attainment on a noncompact domain.

`UniformEquicontinuous.exists_boundedContinuousFunction_eq_iInf_sub` bundles the infimum
`y ↦ ⨅ x, (c (x, y) - φ x)` as a bounded continuous function that is uniformly continuous, when the
sections `c (x, ·)` are uniformly equicontinuous with uniformly bounded oscillation.
-/

public section

namespace BoundedContinuousFunction

variable {X F : Type*} [UniformSpace X]

/-- Uniformly continuous bounded functions form a closed subset for the supremum metric. -/
theorem isClosed_setOf_uniformContinuous [PseudoMetricSpace F] :
    IsClosed {f : X →ᵇ F | UniformContinuous f} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hg
  exact (tendsto_iff_tendstoUniformly.mp hg).uniformContinuous
    (Filter.Eventually.of_forall hf).frequently

/-- The closed vector subspace of bounded uniformly continuous functions, with the inherited
supremum norm. Its carrier is complete when `F` is complete. -/
def uniformContinuousSubmodule (𝕜 X F : Type*) [NormedField 𝕜] [UniformSpace X]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] : ClosedSubmodule 𝕜 (X →ᵇ F) where
  carrier := {f | UniformContinuous f}
  zero_mem' := uniformContinuous_const
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c
  isClosed' := isClosed_setOf_uniformContinuous

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Membership in the bounded uniformly continuous subspace. -/
@[simp]
theorem mem_uniformContinuousSubmodule (f : X →ᵇ F) :
    f ∈ uniformContinuousSubmodule 𝕜 X F ↔ UniformContinuous f :=
  (Iff.rfl)

end BoundedContinuousFunction

open scoped BoundedContinuousFunction in
/-- Let the sections `c (x, ·)` of a real function `c` on a product be uniformly equicontinuous and
each oscillate by at most `C`. Then for every real function `φ`, continuous or not, the infimum
`y ↦ ⨅ x, (c (x, y) - φ x)` is a bounded continuous function, and it is uniformly continuous.

The infima are taken in `ℝ`, where an empty or unbounded infimum takes the junk value `0`. -/
theorem UniformEquicontinuous.exists_boundedContinuousFunction_eq_iInf_sub {X Y : Type*}
    [UniformSpace Y] {c : X × Y → ℝ} (hc : UniformEquicontinuous fun x y ↦ c (x, y)) {C : ℝ}
    (hC : ∀ x y y', |c (x, y) - c (x, y')| ≤ C) (φ : X → ℝ) :
    ∃ g : Y →ᵇ ℝ, UniformContinuous g ∧ ∀ y, g y = ⨅ x, (c (x, y) - φ x) := by
  have hg : UniformContinuous fun y ↦ ⨅ x, (c (x, y) - φ x) := hc.uniformContinuous_iInf_sub
  refine ⟨.mkOfBound ⟨_, hg.continuous⟩ |C| fun y y' ↦ ?_, hg, fun _ ↦ rfl⟩
  rw [ContinuousMap.coe_mk, Real.dist_eq]
  exact Real.abs_iInf_sub_iInf_le_of_abs_le (abs_nonneg C) fun x ↦ by
    simpa only [sub_sub_sub_cancel_right] using (hC x y y').trans (le_abs_self C)
