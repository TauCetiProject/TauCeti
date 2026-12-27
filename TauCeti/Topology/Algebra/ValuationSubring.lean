/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Valuation subrings of a topological field

A valuation subring of a field with a ring topology, with the subspace topology, is a topological
ring. Mathlib records this for subrings (`Subring.instIsTopologicalRing`), and instance search does
not find it for a valuation subring.

## Main declarations

* `ValuationSubring.instIsTopologicalRing`: a valuation subring of a topological field is a
  topological ring.
-/

public section

namespace ValuationSubring

/-- A valuation subring of a field with a ring topology is a topological ring. -/
instance instIsTopologicalRing {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (O : ValuationSubring K) : IsTopologicalRing O :=
  inferInstanceAs (IsTopologicalRing O.toSubring)

end ValuationSubring
