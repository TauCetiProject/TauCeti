/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.GDelta.Basic
public import TauCeti.Topology.Algebra.ZeroSequenceOfUnits
import TauCeti.Topology.Algebra.OpenMapping.Converse
import TauCeti.Topology.Algebra.OpenMapping.Henkel

/-!
# Banach's theorem for maps with non-meagre range

An *F-space* over `ℝ` or `ℂ` is a complete metrizable topological vector space, not necessarily
locally convex. As in `TauCeti.Topology.Algebra.OpenMapping.FSpace`, this is expressed by a complete
uniform additive group with countably generated neighbourhoods of zero, a continuous scalar
multiplication and a `T₀` topology, and the scalars are any topological ring with a sequence of
units tending to zero (`TauCeti.HasZeroSequenceOfUnits`), for instance a nontrivially normed field.

**Banach's theorem** says that a continuous linear map `f` from an F-space into a Hausdorff
topological vector space is surjective and open as soon as its range is not meagre, and that the
target is then an F-space too. So the range of a continuous linear map between F-spaces is
either meagre or everything: the range of the inclusion of `ℓ¹` into `ℓ²` is meagre in `ℓ²`.

The open mapping theorem for F-spaces, `ContinuousLinearMap.isOpenMap_of_hasZeroSequenceOfUnits`, is
the case of a surjection onto an F-space, which is not meagre in itself by Baire's theorem.

## Main results

* `ContinuousLinearMap.isOpenMap_of_not_isMeagre_range`: the map is open.
* `ContinuousLinearMap.surjective_of_not_isMeagre_range`: the map is surjective.
* `ContinuousLinearMap.completeSpace_of_not_isMeagre_range` and
  `ContinuousLinearMap.isCountablyGenerated_nhds_zero_of_not_isMeagre_range`: the target is complete
  and first countable at zero.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorem 2.11.
* N. Bourbaki, *Topological Vector Spaces*, Chapter I, §3.
-/

public section

open Filter Function Topology

namespace ContinuousLinearMap

section IsOpenMap

variable {R E F : Type*} [Semiring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [Module R E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [ContinuousSMul R E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T0Space F]
  [ContinuousConstSMul R F]

/-- **Banach's theorem**: a continuous linear map from an F-space into a Hausdorff topological
vector space is open if its range is not meagre. For surjections onto an F-space this is
`ContinuousLinearMap.isOpenMap_of_hasZeroSequenceOfUnits`.
See Rudin, *Functional Analysis*, Theorem 2.11. -/
theorem isOpenMap_of_not_isMeagre_range (f : E →L[R] F) (hf : ¬ IsMeagre (Set.range f)) :
    IsOpenMap f :=
  TauCeti.HasZeroSequenceOfUnits.isOpenMap_of_not_isMeagre_range f hf f.continuous.continuousAt
    fun _ ↦ (continuous_id.smul continuous_const).continuousAt

/-- **Banach's theorem**: if a continuous linear map from an F-space into a Hausdorff topological
vector space has a range that is not meagre, then the target is first countable at zero. Together
with `ContinuousLinearMap.completeSpace_of_not_isMeagre_range` this says that the target is an
F-space. -/
theorem isCountablyGenerated_nhds_zero_of_not_isMeagre_range (f : E →L[R] F)
    (hf : ¬ IsMeagre (Set.range f)) : (𝓝 (0 : F)).IsCountablyGenerated := by
  rw [← map_zero f,
    ← (f.isOpenMap_of_not_isMeagre_range hf).map_nhds_eq f.continuous.continuousAt]
  infer_instance

end IsOpenMap

section Ring

variable {R E F : Type*} [Ring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [Module R E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [ContinuousSMul R E] [AddCommGroup F] [Module R F]

/-- **Banach's theorem**: a continuous linear map from an F-space into a Hausdorff topological
vector space is surjective if its range is not meagre.
See Rudin, *Functional Analysis*, Theorem 2.11. -/
theorem surjective_of_not_isMeagre_range [TopologicalSpace F] [IsTopologicalAddGroup F] [T0Space F]
    [ContinuousSMul R F] (f : E →L[R] F) (hf : ¬ IsMeagre (Set.range f)) : Surjective f :=
  f.toLinearMap.surjective_of_isOpenMap (f.isOpenMap_of_not_isMeagre_range hf)

/-- **Banach's theorem**: if a continuous linear map from an F-space into a Hausdorff topological
vector space has a range that is not meagre, then the target is complete.
See Rudin, *Functional Analysis*, Theorem 2.11. -/
theorem completeSpace_of_not_isMeagre_range [UniformSpace F] [IsUniformAddGroup F] [T0Space F]
    [ContinuousSMul R F] (f : E →L[R] F) (hf : ¬ IsMeagre (Set.range f)) : CompleteSpace F :=
  have := IsUniformAddGroup.uniformity_countably_generated (α := E)
  f.toLinearMap.completeSpace_of_isOpenMap f.continuous (f.isOpenMap_of_not_isMeagre_range hf)

end Ring

end ContinuousLinearMap
