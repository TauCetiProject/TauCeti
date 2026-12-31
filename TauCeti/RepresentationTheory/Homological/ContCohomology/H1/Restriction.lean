/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Continuous.TopRep.Res
import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Restriction

/-!
# When the restriction of a first cohomology class vanishes

Let `A` be a discrete representation of a topological group `G` and let `φ : H → G` be a continuous
homomorphism. This file describes the kernel of Mathlib's map `ContinuousCohomology.resMap φ` in
degree one on cocycles: the class of `b` becomes zero in `H¹(H, A)` exactly when `h ↦ b (φ h)` is
the coboundary of an element of `A`.

## Main results

* `TopRep.resMap_explicitH1AddEquivContinuousCohomologyOfDiscrete_eq_zero_iff`: the criterion.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I, §5.
-/

public section

open CategoryTheory TauCeti.ContCohomology

namespace TopRep

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] {k : Type*} [Ring k] [TopologicalSpace k]

attribute [local instance] TopRep.distribMulAction

/-- The class of a continuous `1`-cocycle `b` of `G` vanishes after pullback along `φ : H → G`
exactly when `h ↦ b (φ h)` is the coboundary of an element of `A`. -/
theorem resMap_explicitH1AddEquivContinuousCohomologyOfDiscrete_eq_zero_iff (A : TopRep.{u} k G)
    [DiscreteTopology A.V] [ContinuousSMul G A.V] (φ : H →ₜ* G) (b : Z1 G A.V) :
    (_root_.ContinuousCohomology.resMap φ (𝟙 (TopRep.res (φ : H →* G) A)) 1).hom
        (A.explicitH1AddEquivContinuousCohomologyOfDiscrete (b : H1 G A.V)) = 0 ↔
      ∃ m : A.V, ∀ h : H, φ h • m - m = (b : G → A.V) (φ h) := by
  -- `Y` is `A` as a representation of `H`. By the definition of `TopRep.res`, its carrier is `A.V`,
  -- and `h` acts on it as `φ h`. The map `i` and the last step use this.
  let Y : TopRep k H := TopRep.res (φ : H →* G) A
  have : DiscreteTopology Y.V := discreteTopology_res _ A
  have : ContinuousSMul H Y.V := continuousSMul_res φ A
  let i : A.V →+ Y.V := AddMonoidHom.id A.V
  refine (Eq.congr_left (A.explicitH1AddEquivContinuousCohomologyOfDiscrete_map Y φ (𝟙 _) i
    (fun _ ↦ rfl) b)).trans ?_
  rw [AddEquiv.map_eq_zero_iff, explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff]
  exact exists_congr fun m ↦ forall_congr' fun h ↦
    Eq.congr_right (cocyclesMap1_apply _ _ _ _ φ i _ _ b h)

end TopRep
