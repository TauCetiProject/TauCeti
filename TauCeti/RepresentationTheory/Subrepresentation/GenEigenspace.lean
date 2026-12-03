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
subrepresentation `Subrepresentation.genEigenspace`.

## Main definitions & results

* `Subrepresentation.genEigenspace`: the generalized eigenspace of a `ρ`-commuting endomorphism as a
  subrepresentation of `ρ`.
* `Subrepresentation.toSubmodule_genEigenspace`, `Subrepresentation.mem_genEigenspace`: underlying
  submodule and membership characterization.
-/

public section

open Module

variable {R G V : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]

/-- The generalized eigenspace of an endomorphism commuting with `ρ`, as a subrepresentation. -/
def Subrepresentation.genEigenspace (ρ : Representation R G V) {S : Module.End R V}
    (hS : ∀ g, Commute S (ρ g)) (μ : R) (k : ℕ∞) : Subrepresentation ρ where
  toSubmodule := S.genEigenspace μ k
  apply_mem_toSubmodule g _ hv := Module.End.mapsTo_genEigenspace_of_comm (hS g) μ k hv

/-- The underlying submodule of `Subrepresentation.genEigenspace` is `S.genEigenspace μ k`. -/
@[simp] theorem Subrepresentation.toSubmodule_genEigenspace (ρ : Representation R G V)
    {S : Module.End R V} (hS : ∀ g, Commute S (ρ g)) (μ : R) (k : ℕ∞) :
    (Subrepresentation.genEigenspace ρ hS μ k).toSubmodule = S.genEigenspace μ k := (rfl)

/-- Membership in `Subrepresentation.genEigenspace` is membership in `S.genEigenspace μ k`. -/
@[simp] theorem Subrepresentation.mem_genEigenspace {ρ : Representation R G V} {S : Module.End R V}
    {hS : ∀ g, Commute S (ρ g)} {μ : R} {k : ℕ∞} {v : V} :
    v ∈ Subrepresentation.genEigenspace ρ hS μ k ↔ v ∈ S.genEigenspace μ k := by
  rw [← Subrepresentation.mem_toSubmodule, toSubmodule_genEigenspace]
