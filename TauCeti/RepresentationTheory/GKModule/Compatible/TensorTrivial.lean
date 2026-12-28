/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Compatible.Constructions
public import TauCeti.RepresentationTheory.GKModule.Tensor.Trivial

/-!
# Compatibility on the tensor product with a trivial factor

Compatibility passes to the tensor product with any trivial module by
`TauCeti.GKModule.IsCompatible.tensor` and `TauCeti.GKModule.isCompatible_trivial`.
If the trivial factor is nonzero, `TauCeti.GKModule.isCompatible_tensor_trivial_iff`
shows that the tensor product is compatible precisely when the original module is.
-/

public section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.GKModule

variable {k L : Type*} [NontriviallyNormedField k] [NormedAlgebra ℝ k] [LieRing L]
  [LieAlgebra k L] [Module ℝ L] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]
  {Ad : Representation k K L} [Ad.IsLieAction] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule L V] [LieModule k L V] {M : GKModule Ad V}
  {ι : GroupLieAlgebra I K →ₗ[ℝ] L} {U : Type*} [AddCommGroup U] [Module k U]

local notation "T" => TrivialLieModule k L U

/-- A nonzero trivial tensor factor also reflects compatibility. -/
@[simp]
theorem isCompatible_tensor_trivial_iff [Nontrivial U] :
    (M.tensor (trivial Ad U)).IsCompatible ι ↔ M.IsCompatible ι := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.tensor isCompatible_trivial⟩
  have : Nontrivial T := (TrivialLieModule.equiv k L U).toEquiv.nontrivial
  obtain ⟨u, hu⟩ := exists_ne (0 : T)
  exact h.of_injective (Hom.tmulRight M u) (Hom.tmulRight_injective M hu)

end TauCeti.GKModule
