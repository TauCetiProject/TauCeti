/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Braid

/-!
# Local relations for polynomial crossings

The full polynomial crossing acts by minus the divided difference on equal colours and
by multiplication after variable exchange on distinct colours. Here we prove the two
mixed dot relations, commutation with spectator dots, the quadratic relation, and distant
commutation, including all equal-colour cases. Together with the braid identity these are
the crossing relations needed to act on the direct sum of polynomial summands indexed by
colour sequences.

The identities allow arbitrary factor polynomials and arbitrary commutative coefficient
rings. Only the quadratic relation requires the off-diagonal factorization of `Q` and its
zero diagonal. Positions lie in an arbitrary variable type, so all identities allow
spectator strands. Renaming covariance and the rule for invariant polynomial factors make
it possible to transport the relations and to restrict the action to symmetric coefficients.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3. The same-colour crossing here is minus their divided difference.
-/

public section

namespace TauCeti.KLR

open MvPolynomial

variable {I k σ : Type*} [CommRing k] [DecidableEq I] [DecidableEq σ]
  (F : I → I → MvPolynomial (Fin 2) k) (i j : I) {a b : σ} (hab : a ≠ b)

/-- The twisted product rule for a full crossing, with the divided-difference correction
present precisely on equal colours. -/
theorem polynomialCrossing_mul (f g : MvPolynomial σ k) :
    polynomialCrossing F i j hab (f * g) =
      rename (Equiv.swap a b) f * polynomialCrossing F i j hab g -
        if i = j then demazure k hab f * g else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [polynomialCrossing_self, LinearMap.neg_apply, demazure_mul, ite_true]
    ring
  · simp only [polynomialCrossing_apply_of_ne F hij, map_mul, hij, ite_false, sub_zero]
    ring

/-- Factors fixed by the strand transposition pass through a full crossing. -/
theorem polynomialCrossing_mul_of_rename_eq {f : MvPolynomial σ k}
    (hf : rename (Equiv.swap a b) f = f) (g : MvPolynomial σ k) :
    polynomialCrossing F i j hab (f * g) = f * polynomialCrossing F i j hab g := by
  rw [polynomialCrossing_mul, hf, (demazure_eq_zero_iff hab).mpr hf, zero_mul]
  simp

/-- Moving the left dot through a crossing gives the exchanged dot and a negative
identity correction on equal colours. -/
theorem polynomialCrossing_X_left_mul (f : MvPolynomial σ k) :
    polynomialCrossing F i j hab (X a * f) =
      X b * polynomialCrossing F i j hab f - if i = j then f else 0 := by
  simp [polynomialCrossing_mul]

/-- Moving the right dot through a crossing gives the exchanged dot and a positive
identity correction on equal colours. -/
theorem polynomialCrossing_X_right_mul (f : MvPolynomial σ k) :
    polynomialCrossing F i j hab (X b * f) =
      X a * polynomialCrossing F i j hab f + if i = j then f else 0 := by
  rw [polynomialCrossing_mul]
  by_cases hij : i = j <;> simp [hij]

/-- Crossings commute with dots outside their two strand positions. -/
theorem polynomialCrossing_X_mul_of_ne {c : σ} (hca : c ≠ a) (hcb : c ≠ b)
    (f : MvPolynomial σ k) :
    polynomialCrossing F i j hab (X c * f) = X c * polynomialCrossing F i j hab f := by
  apply polynomialCrossing_mul_of_rename_eq
  simp [Equiv.swap_apply_of_ne_of_ne hca hcb]

/-- Relabelling strand positions transports the full crossing to the relabelled pair. -/
theorem rename_polynomialCrossing (w : Equiv.Perm σ) (f : MvPolynomial σ k) :
    rename w (polynomialCrossing F i j hab f) =
      polynomialCrossing F i j (w.injective.ne hab) (rename w f) := by
  by_cases hij : i = j
  · subst j
    simp [rename_demazure]
  · simp only [polynomialCrossing_apply_of_ne F hij, map_mul, rename_rename,
      Matrix.vecCons, Fin.comp_cons, Matrix.empty_eq, ← w.injective.swap_comp]

/-- Successive crossings exchange the colours after the first step, and their composite
is multiplication by `Q` at the original strand positions. The zero diagonal of `Q`
expresses the square-zero relation on equal colours. -/
theorem polynomialCrossing_comp (Q : I → I → MvPolynomial (Fin 2) k)
    (hQ : Q i i = 0)
    (hF : i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = Q i j) :
    (polynomialCrossing F j i hab).comp (polynomialCrossing F i j hab) =
      LinearMap.mulLeft k (rename ![a, b] (Q i j)) := by
  apply LinearMap.ext
  intro f
  by_cases hij : i = j
  · subst j
    simp [hQ]
  · have hfac := congrArg (rename (R := k) ![a, b]) (hF hij)
    simp only [map_mul, rename_rename, Matrix.cons_cons_comp_swap_zero_one] at hfac
    simp only [LinearMap.comp_apply, polynomialCrossing_apply_of_ne F hij,
      polynomialCrossing_apply_of_ne F (Ne.symm hij), map_mul, rename_rename,
      Matrix.vecCons, Fin.comp_cons, Matrix.empty_eq, Equiv.swap_apply_left,
      Equiv.swap_apply_right, rename_leftInverse (Equiv.swap_apply_self a b) f,
      LinearMap.mulLeft_apply]
    simp only [Matrix.vecCons] at hfac
    rw [mul_left_comm, ← mul_assoc, hfac]

/-- Crossings on disjoint pairs of positions commute, with no restrictions on their
four colours. Both equal-colour branches and the mixed cases are included. -/
theorem polynomialCrossing_comm {c d : σ} (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (l m : I) :
    Commute (polynomialCrossing F i j hab) (polynomialCrossing F l m hcd) := by
  have transport (u v : I) (f : MvPolynomial σ k) :
      rename (Equiv.swap c d) (polynomialCrossing F u v hab f) =
        polynomialCrossing F u v hab (rename (Equiv.swap c d) f) := by
    simpa only [Equiv.swap_apply_of_ne_of_ne hac had,
      Equiv.swap_apply_of_ne_of_ne hbc hbd] using
      rename_polynomialCrossing F u v hab (Equiv.swap c d) f
  have factor (p : MvPolynomial (Fin 2) k) :
      rename (Equiv.swap a b) (rename ![d, c] p) = rename ![d, c] p := by
    simp only [rename_rename, Matrix.vecCons, Fin.comp_cons, Matrix.empty_eq,
      Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  apply LinearMap.ext
  intro f
  simp only [mul_apply_eq_comp]
  by_cases hlm : l = m
  · subst m
    by_cases hij : i = j
    · subst j
      simpa using congrArg (fun T : Module.End k (MvPolynomial σ k) => T f)
        (demazure_comm hab hcd hac had hbc hbd)
    · simp only [polynomialCrossing_self, LinearMap.neg_apply, map_neg,
        polynomialCrossing_apply_of_ne F hij, mul_neg, neg_inj]
      rw [demazure_mul_of_rename_eq hcd]
      · have hr := rename_demazure (R := k) hcd (Equiv.swap a b) f
        simpa only [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
          Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm] using
          congrArg (fun p => rename ![b, a] (F i j) * p) hr
      · simp only [rename_rename, Matrix.vecCons, Fin.comp_cons, Matrix.empty_eq,
          Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hbc hbd]
  · rw [polynomialCrossing_apply_of_ne F hlm,
      polynomialCrossing_mul_of_rename_eq F i j hab (factor (F l m)),
      ← transport, polynomialCrossing_apply_of_ne F hlm]

end TauCeti.KLR
