/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Filtered

/-!
# One-parameter deformation of quiver Hecke parameters

Multiply each lower coefficient by a power of a new parameter recording its missing
degree. For filtered parameters, evaluation at zero gives the homogeneous part and
evaluation at one gives the original parameters. Both the quadratic and braid polynomials
of this family are the weighted homogenizations of the original relation polynomials.
This supplies parameter families interpolating between filtered quiver Hecke relations
and their highest-degree relations, over arbitrary commutative coefficient rings.

The variable of the coefficient ring has degree one; the dot variables have degrees
twice the symmetrizer. No flatness or basis theorem for the resulting algebras is asserted.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3, for parameters over graded coefficient rings.
-/

public section

noncomputable section

namespace TauCeti.KLR.Parameters

open _root_.MvPolynomial
open scoped Polynomial

variable {I k k' : Type*} [CommRing k] [CommRing k']
  {A : SymmetrizableDatum I} (P : Parameters A k)

/-- Insert a deformation variable to compensate the missing degree of each lower term.
For filtered parameters these exponents are the actual degree deficits. -/
def rees : Parameters A k[X] where
  t i j h := Units.map (Polynomial.C : k →+* k[X]).toMonoidHom (P.t i j h)
  t_symm i j h hz :=
    congrArg (Units.map (Polynomial.C : k →+* k[X]).toMonoidHom) (P.t_symm i j h hz)
  s i j h p q := Polynomial.C (P.s i j h p q) * Polynomial.X ^
    (2 * (A.symmetrizer i * edgeDegree A i j) -
      ((p : ℕ) * (2 * A.symmetrizer i) + (q : ℕ) * (2 * A.symmetrizer j)))
  s_symm i j h p q := by
    rw [P.s_symm i j h p q, symmetrizer_mul_edgeDegree A i j, add_comm]

@[simp]
theorem rees_t (i j : I) (h : i ≠ j) :
    P.rees.t i j h = Units.map (Polynomial.C : k →+* k[X]).toMonoidHom (P.t i j h) := (rfl)

/-- Each lower coefficient is a monomial in the deformation variable. -/
@[simp]
theorem rees_s (i j : I) (h : i ≠ j) (p q) :
    P.rees.s i j h p q = Polynomial.C (P.s i j h p q) * Polynomial.X ^
      (2 * (A.symmetrizer i * edgeDegree A i j) -
        ((p : ℕ) * (2 * A.symmetrizer i) + (q : ℕ) * (2 * A.symmetrizer j))) := (rfl)

/-- Coefficient specialization commutes with the deformation. -/
@[simp]
theorem rees_map (f : k →+* k') :
    (P.map f).rees = P.rees.map (Polynomial.mapRingHom f) := by
  apply Parameters.ext
  · funext i j h
    apply Units.ext
    simp
  · funext i j h p q
    simp

/-- The fibre at one is the original parameter family. -/
@[simp]
theorem rees_map_eval_one : P.rees.map (Polynomial.evalRingHom 1) = P := by
  apply Parameters.ext
  · funext i j h
    apply Units.ext
    simp
  · funext i j h p q
    simp

/-- For filtered parameters, the fibre at zero deletes precisely the terms below the
leading weight. -/
@[simp]
theorem IsFiltered.rees_map_eval_zero {P : Parameters A k} (hP : P.IsFiltered) :
    P.rees.map (Polynomial.evalRingHom 0) = P.homogeneousPart := by
  apply Parameters.ext
  · funext i j h
    apply Units.ext
    simp
  · funext i j h p q
    simp only [map_s, rees_s, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, homogeneousPart_s]
    by_cases hw : (p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j =
        A.symmetrizer i * edgeDegree A i j
    · have hd : 2 * (A.symmetrizer i * edgeDegree A i j) -
          ((p : ℕ) * (2 * A.symmetrizer i) + (q : ℕ) * (2 * A.symmetrizer j)) = 0 := by
        rw [show (p : ℕ) * (2 * A.symmetrizer i) + (q : ℕ) * (2 * A.symmetrizer j) =
          2 * ((p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j) by ring, hw]
        omega
      simp [hw, hd]
    · by_cases hs : P.s i j h p q = 0
      · simp [hs, hw]
      · have hb := (P.isFiltered_iff.mp hP) i j h p q hs
        have hd : 0 < 2 * (A.symmetrizer i * edgeDegree A i j) -
            ((p : ℕ) * (2 * A.symmetrizer i) + (q : ℕ) * (2 * A.symmetrizer j)) := by
          rw [show (p : ℕ) * (2 * A.symmetrizer i) + (q : ℕ) * (2 * A.symmetrizer j) =
            2 * ((p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j) by ring]
          apply Nat.sub_pos_of_lt
          have hlt : (p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j <
              A.symmetrizer i * edgeDegree A i j :=
            lt_of_le_of_ne (by nlinarith [hb]) hw
          nlinarith [hlt]
        simp [hw, Nat.ne_of_gt hd]

/-- A homogeneous parameter family has constant deformation coefficients. -/
@[simp]
theorem IsHomogeneous.rees_eq_map_C {P : Parameters A k} (hP : P.IsHomogeneous) :
    P.rees = P.map Polynomial.C := by
  apply Parameters.ext
  · funext i j h
    simp
  · funext i j h p q
    rw [rees_s, map_s]
    by_cases hw : (p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j =
        A.symmetrizer i * edgeDegree A i j
    · have hd : 2 * (A.symmetrizer i * edgeDegree A i j) -
          ((p : ℕ) * (2 * A.symmetrizer i) + (q : ℕ) * (2 * A.symmetrizer j)) = 0 := by
        rw [show (p : ℕ) * (2 * A.symmetrizer i) + (q : ℕ) * (2 * A.symmetrizer j) =
          2 * ((p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j) by ring, hw]
        omega
      simp [hd]
    · simp [hP.s_eq_zero i j h p q hw]

/-- The deformation preserves the filteredness condition, even before assigning a grading
to the coefficient ring. -/
theorem IsFiltered.rees {P : Parameters A k} (hP : P.IsFiltered) : P.rees.IsFiltered := by
  rw [isFiltered_iff]
  intro i j h p q hs
  apply (P.isFiltered_iff.mp hP) i j h p q
  intro hz
  exact hs (by simp [hz])

/-- The quadratic polynomial of the deformation is the weighted homogenization of `Q`.
The evaluation homomorphism moves the coefficient variable outside the dot variables. -/
theorem Q_rees (i j : I) :
    eval₂Hom (Polynomial.mapRingHom (C : k →+* MvPolynomial (Fin 2) k))
        (fun r => Polynomial.C (X r)) (P.rees.Q i j) =
      weightHomogenization k ![2 * A.symmetrizer i, 2 * A.symmetrizer j]
        (2 * (A.symmetrizer i * edgeDegree A i j)) (P.Q i j) := by
  classical
  by_cases h : i = j
  · subst j
    simp
  by_cases hz : A.cartan i j = 0
  · rw [Q_of_cartan_eq_zero _ h hz, Q_of_cartan_eq_zero _ h hz]
    conv_rhs => rw [C_apply, weightHomogenization_monomial]
    simp [(edgeDegree_eq_zero_iff A h).mpr hz]
  rw [Q_of_cartan_ne_zero _ h hz, Q_of_cartan_ne_zero _ h hz]
  simp only [map_add, map_sum]
  congr 1
  · congr 1
    · conv_rhs => rw [C_mul_X_pow_eq_monomial, weightHomogenization_monomial]
      simp only [Finsupp.weight_single, Matrix.cons_val_zero, smul_eq_mul]
      have hd : 2 * (A.symmetrizer i * edgeDegree A i j) -
          edgeDegree A i j * (2 * A.symmetrizer i) = 0 := by
        rw [show edgeDegree A i j * (2 * A.symmetrizer i) =
          2 * (A.symmetrizer i * edgeDegree A i j) by ring, Nat.sub_self]
      simp [hd, ← map_pow, ← map_mul, C_mul_X_pow_eq_monomial]
    · apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      conv_rhs => rw [C_mul_X_pow_eq_monomial, ← monomial_add_single,
        weightHomogenization_monomial]
      simp only [rees_s, coe_eval₂Hom, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, map_add, Finsupp.weight_single, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      rw [Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C.map_pow,
        Polynomial.monomial_mul_C, ← Polynomial.C.map_pow, Polynomial.monomial_mul_C]
      congr 1
      rw [C_mul_X_pow_eq_monomial, ← monomial_add_single]
  · conv_rhs => rw [C_mul_X_pow_eq_monomial, weightHomogenization_monomial]
    have hd : edgeDegree A j i * (2 * A.symmetrizer j) =
        2 * (A.symmetrizer i * edgeDegree A i j) := by
      rw [symmetrizer_mul_edgeDegree A i j]
      ring
    simp [Finsupp.weight_single, hd, ← map_pow, ← map_mul, C_mul_X_pow_eq_monomial]

private theorem rees_braid_term (i j : I) (he : 0 < edgeDegree A i j)
    (p q a : ℕ) (ha : a < p) (c : k) :
    eval₂Hom (Polynomial.mapRingHom (C : k →+* MvPolynomial (Fin 3) k))
        (fun r => Polynomial.C (X r))
        (C (Polynomial.C c * Polynomial.X ^
          (2 * (A.symmetrizer i * edgeDegree A i j) -
            (p * (2 * A.symmetrizer i) + q * (2 * A.symmetrizer j)))) *
          X 2 ^ q * (X 1 ^ a * X 0 ^ (p - 1 - a))) =
      weightHomogenization k ![2 * A.symmetrizer i, 2 * A.symmetrizer i,
          2 * A.symmetrizer j] (2 * (A.symmetrizer i * (edgeDegree A i j - 1)))
        (C c * X 2 ^ q * (X 1 ^ a * X 0 ^ (p - 1 - a))) := by
  conv_rhs =>
    simp only [X_pow_eq_monomial, C_apply, monomial_mul_monomial, mul_one, zero_add]
    rw [weightHomogenization_monomial]
  simp only [coe_eval₂Hom, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
    Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_add, Finsupp.weight_single, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul]
  rw [Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C.map_pow,
    Polynomial.monomial_mul_C, ← Polynomial.C.map_pow, ← Polynomial.C.map_pow,
    ← Polynomial.C.map_mul, Polynomial.monomial_mul_C]
  have hp : p - 1 - a + a + 1 = p := by omega
  have hd : edgeDegree A i j - 1 + 1 = edgeDegree A i j := by omega
  congr 1
  · have h₁ : p * (2 * A.symmetrizer i) + q * (2 * A.symmetrizer j) =
        q * (2 * A.symmetrizer j) + a * (2 * A.symmetrizer i) +
          (p - 1 - a) * (2 * A.symmetrizer i) + 2 * A.symmetrizer i := by
      nlinarith [congrArg (fun x => x * (2 * A.symmetrizer i)) hp]
    have h₂ : 2 * (A.symmetrizer i * edgeDegree A i j) =
        2 * (A.symmetrizer i * (edgeDegree A i j - 1)) + 2 * A.symmetrizer i := by
      nlinarith [congrArg (fun x => x * (2 * A.symmetrizer i)) hd]
    -- Both the quadratic degree and the monomial degree lose one outside-colour dot.
    simp only [Nat.sub_sub] at *
    congr 1
    simp only [Matrix.head_cons, Matrix.tail_cons]
    omega
  · simp only [X_pow_eq_monomial, C_apply, monomial_mul_monomial, mul_one, zero_add]

/-- The braid polynomial deforms by weighted homogenization in its own degree, which is
one outside-colour dot degree lower than the quadratic degree. -/
theorem braidPolynomial_rees (i j : I) :
    eval₂Hom (Polynomial.mapRingHom (C : k →+* MvPolynomial (Fin 3) k))
        (fun r => Polynomial.C (X r)) (P.rees.braidPolynomial i j) =
      weightHomogenization k ![2 * A.symmetrizer i, 2 * A.symmetrizer i,
          2 * A.symmetrizer j] (2 * (A.symmetrizer i * (edgeDegree A i j - 1)))
        (P.braidPolynomial i j) := by
  classical
  by_cases h : i = j
  · subst j
    simp
  by_cases hz : A.cartan i j = 0
  · simp [braidPolynomial_of_cartan_eq_zero _ h hz]
  have he : 0 < edgeDegree A i j :=
    Nat.pos_of_ne_zero ((edgeDegree_eq_zero_iff A h).not.mpr hz)
  rw [braidPolynomial_of_cartan_ne_zero _ h hz,
    braidPolynomial_of_cartan_ne_zero _ h hz]
  simp only [Finset.mul_sum, map_add, map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_range.mp ha
    have ht := rees_braid_term (A := A) i j he (edgeDegree A i j) 0 a ha'
      (P.t i j h : k)
    have hd : 2 * (A.symmetrizer i * edgeDegree A i j) -
        edgeDegree A i j * (2 * A.symmetrizer i) = 0 := by
      rw [show edgeDegree A i j * (2 * A.symmetrizer i) =
        2 * (A.symmetrizer i * edgeDegree A i j) by ring, Nat.sub_self]
    simpa [hd] using ht
  · apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro a ha
    simpa only [rees_s] using rees_braid_term (A := A) i j he p q a
      (Finset.mem_range.mp ha) (P.s i j h p q)

end TauCeti.KLR.Parameters
