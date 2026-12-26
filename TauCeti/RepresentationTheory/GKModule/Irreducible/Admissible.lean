/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Compatible
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic

/-!
# Irreducible admissible compatible modules

The infinite factors in a factored automorphic representation are actual modules.
For each factor we fix the compact action on the Lie algebra and the differential
of the compact inclusion. We keep the carrier, its two actions and compatibility
with this differential together. This allows the carrier to vary from place to place.

Irreducibility already implies finite generation over the Lie algebra. Admissibility
therefore suffices for the Harish-Chandra condition. The Schur lemmas about changing
representatives are in `TauCeti.RepresentationTheory.GKModule.Schur`.
-/

public section

namespace TauCeti.GKModule

universe u

variable {k L : Type*} [NontriviallyNormedField k] [NormedAlgebra ℝ k] [LieRing L]
  [LieAlgebra k L] [Module ℝ L] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]

/-- An irreducible admissible `(L, K)`-module with the prescribed differential `ι`.
This is a representative of a local isomorphism class at an infinite place. -/
structure IrreducibleAdmissible (Ad : Representation k K L) [Ad.IsLieAction]
    (ι : GroupLieAlgebra I K →ₗ[ℝ] L) where
  /-- The carrier of the local representation. -/
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  [lieRingModule : LieRingModule L V]
  [lieModule : LieModule k L V]
  /-- The compact action and its compatibility with the adjoint action. -/
  rep : GKModule Ad V
  /-- The only simultaneous submodules are zero and the whole nonzero module. -/
  irreducible : rep.IsIrreducible
  /-- Each compact type occurs with finite multiplicity. -/
  admissible : rep.ρ.HasFiniteMultiplicities
  /-- Smoothness of the compact action on coefficients and its differential. -/
  compatible : rep.IsCompatible ι

namespace IrreducibleAdmissible

attribute [instance] IrreducibleAdmissible.addCommGroup IrreducibleAdmissible.module
  IrreducibleAdmissible.lieRingModule IrreducibleAdmissible.lieModule

variable {Ad : Representation k K L} [Ad.IsLieAction] {ι : GroupLieAlgebra I K →ₗ[ℝ] L}
  (M : IrreducibleAdmissible Ad ι)

instance : Nontrivial M.V := M.irreducible.nontrivial

/-- The underlying `(L, K)`-module of an irreducible admissible module is a
Harish-Chandra module. -/
theorem isHarishChandraModule : M.rep.IsHarishChandraModule :=
  M.irreducible.isHarishChandraModule_iff.mpr M.admissible

end IrreducibleAdmissible

end TauCeti.GKModule
