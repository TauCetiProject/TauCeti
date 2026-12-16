/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Reductum
public import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex

/-!
# Specializing Tarski queries

For a coefficient map into an ordered real closed field, computing a Tarski query requires
only two degree tests and signs of elements of the coefficient ring. First truncate the root
polynomial at its specialized degree and clear its leading coefficient. Then use the specialized
degree of the remainder to select the signed principal subresultant coefficients.

These reductions generalize the fixed-field calculations for semialgebraic Thom encodings.
The normalization follows C. Cohen and A. Mahboubi, *Formal proofs in real algebraic geometry:
from ordered fields to quantifier elimination*, §5.2. For a prior Lean formalization see
B. Braams, `lean-POLY` (ee86ee8), `POLY/Semialgebraic/UniformTarskiQuery.lean`.
-/

public section

namespace Polynomial

variable {A R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- On a stratum of fixed specialized degree, the Tarski query is unchanged by normalizing
the truncated root polynomial and rescaling the test polynomial. This includes degree zero,
where both queries vanish even if the specialization is zero. -/
theorem tarskiQuery_map_eq_integralNormalization [Semiring A] {P : A[X]} (Q : A[X])
    (f : A →+* R) {d : ℕ} (hd : (P.map f).natDegree = d) :
    tarskiQuery (P.map f) (Q.map f) =
      tarskiQuery ((P.reductum (d + 1)).integralNormalization.map f)
        ((C ((P.reductum (d + 1)).leadingCoeff ^ Q.natDegree) *
          Q.scaleRoots (P.reductum (d + 1)).leadingCoeff).map f) := by
  subst d
  let T := P.reductum ((P.map f).natDegree + 1)
  have hmap : T.map f = P.map f := map_reductum_natDegree_map_add_one f P
  have hdeg : T.natDegree = (P.map f).natDegree := natDegree_reductum_natDegree_map_add_one f P
  rcases natDegree_map_eq_iff.mp (congrArg natDegree hmap |>.trans hdeg.symm) with ha | hzero
  · have hlc : (P.map f).leadingCoeff = f T.leadingCoeff :=
      (congrArg leadingCoeff hmap.symm).trans (leadingCoeff_map_of_leadingCoeff_ne_zero f ha)
    rw [← integralNormalization_map f T ha, hmap,
      tarskiQuery_integralNormalization fun z _ => ?_]
    rw [hlc, eval_map, sign_eval₂_C_pow_mul_scaleRoots _ _ ha, eval_map]
  · have h : T.integralNormalization.natDegree = 0 := by simp [hzero]
    rw [eq_C_of_natDegree_eq_zero h, map_C, tarskiQuery_C_left,
      eq_C_of_natDegree_eq_zero (hdeg.symm.trans hzero), tarskiQuery_C_left]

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
