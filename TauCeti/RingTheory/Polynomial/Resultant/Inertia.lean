/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.RingTheory.MvPolynomial.Ideal.Inertia
public import TauCeti.RingTheory.Polynomial.Resultant.BinaryForm

/-!
# The binary resultant as an inertia form

For two homogeneous binary forms over a commutative ring with at least one positive
formal degree, the Sylvester resultant lies in their resultant ideal.
-/

public section

namespace MvPolynomial.IsHomogeneous

/-- The binary resultant belongs to the resultant ideal of the two forms if at least
one of their degrees is positive. -/
theorem binaryResultant_mem_resultantIdeal {R : Type*} [CommRing R]
    {F G : MvPolynomial (Fin 2) R} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (hmn : m ≠ 0 ∨ n ≠ 0) : F.binaryResultant G m n ∈ resultantIdeal ![F, G] := by
  refine (mem_resultantIdeal_iff _ _).mpr ⟨m + n - 1, fun i ↦ ?_⟩
  obtain ⟨A, B, _, _, h⟩ :=
    hF.exists_mul_add_mul_eq_C_binaryResultant_mul_X_pow hG hmn i
  rw [Matrix.range_cons_cons_empty, Ideal.mem_span_pair, mul_comm (X i ^ _)]
  exact ⟨A, B, h⟩

end MvPolynomial.IsHomogeneous
