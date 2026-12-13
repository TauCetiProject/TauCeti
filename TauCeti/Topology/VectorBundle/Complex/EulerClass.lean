/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Orientation
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv

/-!
# The Euler class of a real vector bundle with a continuous complex structure

Let `V → B` be a real vector bundle with finite-dimensional model fibre `F`, and let `J` be a
continuous complex structure on `V` (`TauCeti.Bundle.ContinuousComplexStructure`). Two classes are
attached to the pair `(V, J)`:

* the Euler class of the complex vector bundle `J.Fiber`, the fibres of `V` with `J` as
  multiplication by `i` (`TauCeti.complexEulerClass`), defined through the canonical orientation of
  the underlying real bundle of a complex vector bundle, on the model fibre `G` of `J.Fiber`;
* the Euler class of `V` itself, oriented by the complex orientation of `J`
  (`TauCeti.Bundle.ContinuousComplexStructure.orientation`), on the model fibre `F`.

They are equal (`TauCeti.Bundle.ContinuousComplexStructure.complexEulerClass_fiber_eq_eulerClass`):
the identity of the fibres is a continuous isomorphism of real bundles from `J.Fiber` to `V`
(`TauCeti.Bundle.ContinuousComplexStructure.totalSpaceHomeomorph`), and it carries the canonical
orientation of the complex vector space `J.Fiber b` to the complex orientation of `J b`, since it
intertwines multiplication by `i` with `J b`. In complex rank one this identifies the first Chern
class of `(V, J)` with the Euler class of `V` in its complex orientation
(`TauCeti.Bundle.ContinuousComplexStructure.firstChernClass_fiber_eq_eulerClass`).

The main application is the tangent bundle of an almost complex manifold, where the second class
is the Euler class of the tangent bundle of the oriented real manifold, the one that the
Poincaré–Hopf theorem evaluates.

## Main results

* `TauCeti.Bundle.ContinuousComplexStructure.complexEulerClass_fiber_eq_eulerClass`: the Euler
  class of the complex vector bundle `J.Fiber` is the Euler class of `V` with the complex
  orientation of `J`.
* `TauCeti.Bundle.ContinuousComplexStructure.firstChernClass_fiber_eq_eulerClass`: when `V` has
  real rank two, the first Chern class of `J.Fiber` is the Euler class of `V` with the complex
  orientation of `J`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the canonical orientation of a complex vector bundle and the top Chern
  class as its Euler class).
-/

public section

noncomputable section

open Bundle Module

universe w

namespace TauCeti.Bundle.ContinuousComplexStructure

section General

variable {B : Type w} [TopologicalSpace B]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type w} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (J : ContinuousComplexStructure F V)
  (G : Type w) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)]

local instance : VectorBundle ℝ G J.Fiber := VectorBundle.restrictScalars ℝ ℂ G J.Fiber

/-- **The complex Euler class of `(V, J)` is the Euler class of `V` in the complex orientation.**
For a continuous complex structure `J` on a real vector bundle `V` of rank `2r + 2`, the Euler
class of the complex vector bundle `J.Fiber` with model fibre `G` of complex dimension `r + 1`
(`TauCeti.complexEulerClass`) is the Euler class of `V` oriented by the complex orientation of `J`
(`TauCeti.Bundle.ContinuousComplexStructure.orientation`). -/
theorem complexEulerClass_fiber_eq_eulerClass {r : ℕ} (hG : finrank ℂ G = r + 1)
    (hF : finrank ℝ F = 2 * r + 2) :
    complexEulerClass G J.Fiber hG = (J.orientation hF).eulerClass hF := by
  rw [complexEulerClass_def]
  -- The identity of the fibres, from `J.Fiber` to `V`, is continuous on total spaces.
  have hφ : Continuous fun v : TotalSpace G J.Fiber ↦
      TotalSpace.mk' F v.proj (J.fiberEquiv v.proj v.snd) :=
    (J.totalSpaceHomeomorph G).continuous.congr fun v ↦ by
      rw [totalSpaceHomeomorph_apply, fiberEquiv_apply]
  refine VectorBundleOrientation.eulerClass_eq_of_fiberwise _ hF _ _ hφ fun b ↦ ?_
  have := VectorBundle.finiteDimensional ℂ G J.Fiber b
  have := VectorBundle.finiteDimensional ℝ F V b
  -- The identity of the fibre intertwines multiplication by `i` with `J b`, so it carries the
  -- canonical orientation of the complex vector space `J.Fiber b` to the complex orientation of
  -- `J b`.
  have hJ : IsComplexLinearMap (AlmostComplexStructure.ofComplexModule (J.Fiber b))
      (J.almostComplexStructureAt b) (J.fiberEquiv b).toLinearEquiv.toLinearMap :=
    (isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ by
      simp [fiberEquiv_I_smul, almostComplexStructureAt_apply]
  have hk : finrank ℝ (J.Fiber b) = 2 * r + 2 := (J.fiberEquiv b).toLinearEquiv.finrank_eq.trans
    ((VectorBundle.finrank_eq ℝ F V b).trans hF)
  rw [VectorBundleOrientation.reindex_apply, VectorBundleOrientation.complex_apply,
    Orientation.reindex_finCongr_reindex_finCongr,
    ← AlmostComplexStructure.orientation_ofComplexModule _ hk,
    AlmostComplexStructure.map_orientation hJ hk, orientation_apply]

end General

section Line

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (J : ContinuousComplexStructure F V)
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)]

/-- **The first Chern class of `(V, J)` in real rank two.** For a continuous complex structure
`J` on a real vector bundle `V` of rank two, the first Chern class of the complex line bundle
`J.Fiber` (`TauCeti.firstChernClass`) is the Euler class of `V` oriented by the complex
orientation of `J`. -/
theorem firstChernClass_fiber_eq_eulerClass (hF : finrank ℝ F = 2) :
    firstChernClass G J.Fiber = (J.orientation hF).eulerClass hF := by
  have hG : finrank ℂ G = 0 + 1 := by
    have := (Fact.out : finrank ℝ F = 2 * finrank ℂ G)
    omega
  rw [firstChernClass_eq_lineFirstChernClass hG, lineFirstChernClass_def]
  exact J.complexEulerClass_fiber_eq_eulerClass G hG hF

end Line

end TauCeti.Bundle.ContinuousComplexStructure
