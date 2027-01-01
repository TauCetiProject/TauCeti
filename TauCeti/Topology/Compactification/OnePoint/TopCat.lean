/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The inclusion of a space into its one-point compactification in `TopCat`

For a topological space `Y` with one-point compactification `Y⁺ = Y ∪ {∞}` (`OnePoint Y`), this
file records the inclusion `Y ⟶ Y⁺` as a morphism of `TopCat` (`TauCeti.onePointCoe`), the form in
which it is used to pull sheaf-theoretic data on `Y⁺` back to `Y`.

## Main definitions

* `TauCeti.onePointCoe`: the inclusion `Y ⟶ Y⁺` in `TopCat`.
-/

public section

universe w

namespace TauCeti

variable (Y : Type w) [TopologicalSpace Y]

/-- The inclusion `Y ⟶ Y⁺` of a space into its one-point compactification. -/
abbrev onePointCoe : TopCat.of Y ⟶ TopCat.of (OnePoint Y) :=
  TopCat.ofHom ⟨(↑), OnePoint.continuous_coe⟩

end TauCeti
