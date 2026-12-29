/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Basic

/-!
# Countably generated uniformity on a subtype

Any subtype of a uniform space with a countably generated uniformity inherits a countably generated
uniformity (`Subtype.instIsCountablyGeneratedUniformity`).

Mathlib's `Mathlib.Topology.UniformSpace.Basic` installs this instance only for `(s : Set X)`,
which typeclass search does not match at `SetLike` coercions such as `↥p` for a `Submodule` or
`Subring`, or at an arbitrary `{x : X // p x}`. Keying on `Subtype p` covers all of them at once.

## Main results

* `Subtype.instIsCountablyGeneratedUniformity`: any subtype of a uniform space with a countably
  generated uniformity has a countably generated uniformity.
-/

public section

open scoped Uniformity

/-- Any subtype of a uniform space with a countably generated uniformity has a countably generated
uniformity. -/
instance (priority := 75) Subtype.instIsCountablyGeneratedUniformity {X : Type*} [UniformSpace X]
    [(𝓤 X).IsCountablyGenerated] {p : X → Prop} : (𝓤 (Subtype p)).IsCountablyGenerated :=
  Filter.comap.isCountablyGenerated _ _
