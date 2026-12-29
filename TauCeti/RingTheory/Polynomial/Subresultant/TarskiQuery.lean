/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex

/-!
# Specializing Tarski queries for monic polynomials

For a monic root polynomial, the specialized degree of the remainder selects the signed
principal subresultant coefficients that compute the query over a real closed field.

This generalizes the fixed-field calculation for semialgebraic Thom encodings.
For a prior Lean formalization see
B. Braams, `lean-POLY` (ee86ee8), `POLY/Semialgebraic/UniformTarskiQuery.lean`.
-/

public section

namespace Polynomial

variable {A R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- For a monic root polynomial, the specialized degree of the remainder determines which
list of signed principal subresultant coefficients computes the query after specialization. -/
theorem tarskiQuery_map_eq_of_monic [CommRing A] [IsRealClosed R] {P : A[X]} (Q : A[X])
    (f : A →+* R) (hP : P.Monic) {e : ℕ} (he : (((derivative P * Q) %ₘ P).map f).natDegree = e) :
    tarskiQuery (P.map f) (Q.map f) =
      (((List.range (P.natDegree + 1)).reverse.map
        (signedPsc P ((derivative P * Q) %ₘ P) P.natDegree e)).map
          f).permanencesMinusVariations := by
  have hrem : ((derivative P * Q) %ₘ P).map f = ((P.map f).derivative * Q.map f) % P.map f := by
    rw [map_modByMonic _ hP, modByMonic_eq_mod _ (hP.map f), Polynomial.map_mul, derivative_map]
  rw [tarskiQuery_eq_permanencesMinusVariations_signedPsc, hP.natDegree_map, ← hrem, he]
  rw [List.map_map]
  exact congrArg List.permanencesMinusVariations
    (List.map_congr_left fun _ _ => signedPsc_map_map _ _ _ _ _ _)

end Polynomial
