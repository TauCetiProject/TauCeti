/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.NoetherianSpace

/-!
# Basic instances for Noetherian spaces

A Noetherian space has finitely many irreducible components, exposed here as a `Finite` instance on
the subtype `irreducibleComponents X`.

## References

* The Stacks Project, Tag 0052, *Noetherian topological spaces*.
-/

public section

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- A Noetherian space has finitely many irreducible components. -/
instance TopologicalSpace.NoetherianSpace.finite_irreducibleComponents_subtype
    [NoetherianSpace X] : Finite (irreducibleComponents X) :=
  NoetherianSpace.finite_irreducibleComponents.to_subtype
