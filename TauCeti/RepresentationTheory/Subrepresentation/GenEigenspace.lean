/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Generalized eigenspaces as subrepresentations

For a representation `ρ` of a monoid `G` on an `R`-module `V`, an endomorphism `S` commuting with
every `ρ g` preserves each generalized eigenspace `S.genEigenspace μ k`, yielding a
subrepresentation `Representation.genEigenspaceSubrepresentation`.

## Main definitions & results

* `Representation.genEigenspaceSubrepresentation`: the generalized eigenspace of a `ρ`-commuting
  endomorphism as a subrepresentation of `ρ`.
* `Representation.toSubmodule_genEigenspaceSubrepresentation`,
  `Representation.mem_genEigenspaceSubrepresentation`: underlying submodule and membership
  characterization.
-/

public section

open Module

namespace Representation

variable {R G V : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]

/-- The generalized eigenspace of an endomorphism commuting with `ρ`, as a subrepresentation. -/
def genEigenspaceSubrepresentation (ρ : Representation R G V) {S : Module.End R V}
    (hS : ∀ g, Commute S (ρ g)) (μ : R) (k : ℕ∞) : Subrepresentation ρ where
  toSubmodule := S.genEigenspace μ k
  apply_mem_toSubmodule g _ hv := Module.End.mapsTo_genEigenspace_of_comm (hS g) μ k hv

/-- The underlying submodule of `Representation.genEigenspaceSubrepresentation` is
`S.genEigenspace μ k`. -/
@[simp] theorem toSubmodule_genEigenspaceSubrepresentation (ρ : Representation R G V)
    {S : Module.End R V} (hS : ∀ g, Commute S (ρ g)) (μ : R) (k : ℕ∞) :
    (ρ.genEigenspaceSubrepresentation hS μ k).toSubmodule = S.genEigenspace μ k := (rfl)

/-- Membership in `Representation.genEigenspaceSubrepresentation` is membership in
`S.genEigenspace μ k`. -/
@[simp] theorem mem_genEigenspaceSubrepresentation {ρ : Representation R G V} {S : Module.End R V}
    {hS : ∀ g, Commute S (ρ g)} {μ : R} {k : ℕ∞} {v : V} :
    v ∈ ρ.genEigenspaceSubrepresentation hS μ k ↔ v ∈ S.genEigenspace μ k := by
  rw [← Subrepresentation.mem_toSubmodule, toSubmodule_genEigenspaceSubrepresentation]

end Representation
