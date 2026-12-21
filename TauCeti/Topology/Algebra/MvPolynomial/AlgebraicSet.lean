/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

/-!
# Closedness of algebraic sets

For continuous coordinates, an algebraic set is the inverse image of a closed
affine zero locus. It suffices that the singleton containing zero is closed.
-/

public section

namespace TauCeti.IsAlgebraicSet

variable {G ι R : Type*} [CommSemiring R] [TopologicalSpace G] [TopologicalSpace R]
  [IsTopologicalSemiring R] {c : G → ι → R} {S : Set G}

/-- Polynomial equations in continuous coordinates define a closed set. -/
theorem isClosed_of_isClosed_zero (h : IsAlgebraicSet c S) (hc : Continuous c)
    (hz : IsClosed ({0} : Set R)) : IsClosed S := by
  obtain ⟨P, rfl⟩ := isAlgebraicSet_iff_exists.mp h
  exact (isClosed_affineZeroLocus _ hz).preimage hc

theorem isClosed [T1Space R] (h : IsAlgebraicSet c S) (hc : Continuous c) : IsClosed S :=
  h.isClosed_of_isClosed_zero hc isClosed_singleton

end TauCeti.IsAlgebraicSet
