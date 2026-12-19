/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.InductiveDimension.Classes

import Mathlib.Topology.Clopen

/-!
# Products of zero-dimensional spaces

A product of zero-dimensional spaces, over an arbitrary index type, is zero-dimensional: the
basic open sets of the product topology, finite products of clopen sets of the factors, are
clopen. Mathlib provides zero-dimensionality for discrete spaces, for countable completely regular
spaces and for locally compact Hausdorff totally disconnected spaces; the product instance covers
spaces such as Baire space `ℕ → ℕ`, which is neither discrete, countable nor locally compact.

## Main results

* `TauCeti.zeroDimensionalSpace_pi`: a product of zero-dimensional spaces is zero-dimensional.
-/

public section

open Set TopologicalSpace

namespace TauCeti

/-- **A product of zero-dimensional spaces is zero-dimensional.** In particular Baire space
`ℕ → ℕ` is zero-dimensional. -/
instance zeroDimensionalSpace_pi {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, ZeroDimensionalSpace (X i)] : ZeroDimensionalSpace (∀ i, X i) := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_
    (isTopologicalBasis_pi fun i => isTopologicalBasis_isClopen (X := X i))
  rintro _ ⟨U, F, hU, rfl⟩
  exact ⟨isClosed_set_pi fun i hi => IsClopen.isClosed (hU i hi),
    isOpen_set_pi F.finite_toSet fun i hi => IsClopen.isOpen (hU i hi)⟩

end TauCeti
