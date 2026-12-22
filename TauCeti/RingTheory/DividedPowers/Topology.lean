/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import Mathlib.Topology.Algebra.Ring.Ideal

/-!
# Closures of sub-divided-power ideals

For continuous divided powers on a closed ideal of a topological ring, the closure of any
sub-divided-power ideal is again stable under the divided powers. This allows the distinguished
ideal of a divided-power envelope to be closed after completing the envelope.
-/

public section

namespace DividedPowers

/-- In a closed divided-power ideal with continuous operations, the closure of a
sub-divided-power ideal is again a sub-divided-power ideal. -/
theorem IsSubDPIdeal.closure {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {I K : Ideal R} {γ : DividedPowers I}
    (hK : γ.IsSubDPIdeal K) (hI : IsClosed (I : Set R))
    (hcont : ∀ n, ContinuousOn (γ.dpow n) I) : γ.IsSubDPIdeal K.closure := by
  have hle : K.closure ≤ I := closure_minimal hK.isSubideal hI
  refine ⟨hle, fun n hn x hx ↦ ?_⟩
  exact (Set.MapsTo.closure_of_continuousOn (fun _ ha ↦ hK.dpow_mem n hn ha)
    ((hcont n).mono hle)) hx

end DividedPowers
