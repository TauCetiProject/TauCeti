/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Structure
public import TauCeti.Topology.VectorBundle.Projectivization.Realification.FiberMetric
import TauCeti.Topology.VectorBundle.Riemannian.Existence

/-!
# The second Stiefel–Whitney class of a bundle with a complex structure

Let `V` be a real vector bundle over a compact Hausdorff space with a continuous complex structure
`J`. The first Chern class of the complex vector bundle `(V, J)` reduces modulo two to the second
Stiefel–Whitney class of `V` (`TauCeti.Bundle.ContinuousComplexStructure.`
`stiefelWhitneyClass_two_eq_singularCohomologyRingCoefficientMap_firstChernClass`), which is
computed with an arbitrary continuous Riemannian metric: no compatibility with `J` is needed.
Applied to an almost complex manifold, `c₁(TX, J)` is an integral lift of `w₂(TX)`
(`TauCeti.ContMDiffAlmostComplexStructure.`
`tangentStiefelWhitneyClass_two_eq_singularCohomologyRingCoefficientMap_firstChernClass`).

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, Problem 14-B.
-/

public section

noncomputable section

open Bundle Module

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (J : ContinuousComplexStructure F V)
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [FiniteDimensional ℝ W] [Fact (finrank ℝ W = finrank ℝ F)]

/-- **`w₂(V) = c₁(V, J) mod 2`** for a real vector bundle `V` with a continuous complex structure
`J` and any continuous Riemannian metric `g` on `V`. The type `G` is a model fibre of the complex
vector bundle `(V, J)`. -/
theorem stiefelWhitneyClass_two_eq_singularCohomologyRingCoefficientMap_firstChernClass
    (g : ContinuousRiemannianMetric F V) :
    stiefelWhitneyClass F (WithFiberMetric g) W 2 =
      (TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
        ((TopCat.of B).uliftIntegralCohomologyEquiv 2 (firstChernClass G J.Fiber)) := by
  let : VectorBundle ℝ G J.Fiber := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  have : FiniteDimensional ℝ G := FiniteDimensional.complexToReal G
  have : Fact (finrank ℝ W = finrank ℝ G) := ⟨by
    rw [(Fact.out : finrank ℝ W = finrank ℝ F), (Fact.out : finrank ℝ F = 2 * finrank ℂ G),
      finrank_real_of_complex]⟩
  obtain ⟨h⟩ := nonempty_continuousRiemannianMetric (F := G) (E := J.Fiber)
  rw [←
    stiefelWhitneyClass_withFiberMetric_two_eq_singularCohomologyRingCoefficientMap_firstChernClass
      (F := G) (W := W) h]
  exact (stiefelWhitneyClass_withFiberMetric_eq_of_continuousLinearEquiv h g (Φ := J.fiberEquiv)
    (J.continuous_totalSpaceMk_fiberEquiv G continuous_id) 2).symm

end TauCeti.Bundle.ContinuousComplexStructure
