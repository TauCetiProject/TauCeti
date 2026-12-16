/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Jacobson.Basic

/-!
# Units among sums of powers of a radical element

In a possibly noncommutative ring, the positive-degree terms of a power sum in a radical
element lie in the Jacobson radical. Thus invertibility depends only on the constant term
in the ring. The coefficients can act by left multiplication in the ring itself or by
scalars from a base semiring.
-/

public section

namespace TauCeti.Ring

/-- A finite sum of powers of an element of the Jacobson radical with coefficients on
the left is a unit exactly when its constant term is a unit in the ambient ring. -/
theorem isUnit_sum_smul_pow_iff_of_mem_jacobson
    {R A : Type*} [Ring A] [SMul R A] [IsScalarTower R A A]
    {t : A} (ht : t ∈ Ring.jacobson A) (c : ℕ → R) (n : ℕ) :
    IsUnit (∑ i ∈ Finset.range (n + 1), c i • t ^ i) ↔ IsUnit (c 0 • (1 : A)) := by
  rw [Finset.sum_range_succ', add_comm, pow_zero]
  apply isUnit_add_iff_of_mem_jacobson
  refine sum_mem fun i _ ↦ ?_
  rw [pow_succ, ← smul_mul_assoc]
  exact Ideal.mul_mem_left _ _ ht

end TauCeti.Ring
