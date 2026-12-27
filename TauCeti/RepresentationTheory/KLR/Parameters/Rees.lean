/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.CoefficientGrading
public import TauCeti.RepresentationTheory.KLR.Filtered

/-!
# One-parameter deformation of quiver Hecke parameters

Multiply each lower coefficient by a power of a new parameter recording its missing
degree. For filtered parameters, evaluation at zero gives the homogeneous part and
evaluation at one gives the original parameters. After inverting the new parameter, the family
is obtained by rescaling the original parameters. The quadratic and braid polynomials are
the weighted homogenizations of the original relation polynomials.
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

private theorem rees_exponent (i j : I) (p q : ℕ) :
    2 * (A.symmetrizer i * edgeDegree A i j) -
        (p * (2 * A.symmetrizer i) + q * (2 * A.symmetrizer j)) =
      2 * (A.symmetrizer i * edgeDegree A i j -
        (p * A.symmetrizer i + q * A.symmetrizer j)) := by
  rw [Nat.mul_sub_left_distrib]
  congr 1
  ring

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
    · simp [hw, rees_exponent]
    · by_cases hs : P.s i j h p q = 0
      · simp [hs, hw]
      · have hb := (P.isFiltered_iff.mp hP) i j h p q hs
        have hlt : (p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j <
            A.symmetrizer i * edgeDegree A i j :=
          lt_of_le_of_ne (by simpa only [mul_comm] using hb) hw
        have hd : A.symmetrizer i * edgeDegree A i j -
            ((p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j) ≠ 0 := by omega
        simp [hw, rees_exponent, hd]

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
    · simp [rees_exponent, hw]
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
      have hd := rees_exponent (A := A) i j (edgeDegree A i j) 0
      simp only [zero_mul, add_zero, mul_comm (edgeDegree A i j) (A.symmetrizer i), Nat.sub_self,
        mul_zero] at hd
      simp [hd, ← map_pow, ← map_mul, C_mul_X_pow_eq_monomial]
    · apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      conv_rhs => rw [C_mul_X_pow_eq_monomial, ← monomial_add_single,
        weightHomogenization_monomial]
      simp only [rees_s, ← mul_assoc, C_mul_X_pow_eq_monomial, ← monomial_add_single]
      simp [coe_eval₂Hom, Finsupp.prod, ← map_pow, ← map_prod,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_mul_C,
        monomial_eq, Finsupp.weight_single, mul_assoc]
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
  simp only [X_pow_eq_monomial, C_apply, monomial_mul_monomial, mul_one, zero_add]
  simp only [map_add, Finsupp.weight_single, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  have hexp : 2 * (A.symmetrizer i * edgeDegree A i j) -
      (p * (2 * A.symmetrizer i) + q * (2 * A.symmetrizer j)) =
      2 * (A.symmetrizer i * (edgeDegree A i j - 1)) -
        (q * (2 * A.symmetrizer j) +
          (a * (2 * A.symmetrizer i) + (p - 1 - a) * (2 * A.symmetrizer i))) := by
    rw [rees_exponent]
    have hp : p - 1 - a + a + 1 = p := by omega
    have hd : edgeDegree A i j - 1 + 1 = edgeDegree A i j := by omega
    have hw : q * (2 * A.symmetrizer j) +
        (a * (2 * A.symmetrizer i) + (p - 1 - a) * (2 * A.symmetrizer i)) =
        2 * (q * A.symmetrizer j + (a + (p - 1 - a)) * A.symmetrizer i) := by ring
    rw [hw, ← Nat.mul_sub_left_distrib]
    congr 1
    have h₁ := congrArg (fun x => x * A.symmetrizer i) hp
    have h₂ := congrArg (fun x => A.symmetrizer i * x) hd
    simp only [add_mul, mul_add, one_mul, mul_one] at h₁ h₂
    -- Both the quadratic degree and the monomial degree lose one outside-colour dot.
    simp only [add_mul, Nat.sub_sub] at h₁ ⊢
    omega
  simp [hexp, coe_eval₂Hom, Finsupp.prod, ← map_pow, ← map_prod,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_mul_C, monomial_eq]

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
  have he : 0 < edgeDegree A i j := edgeDegree_pos A h hz
  rw [braidPolynomial_of_cartan_ne_zero _ h hz,
    braidPolynomial_of_cartan_ne_zero _ h hz]
  simp only [Finset.mul_sum, map_add, map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_range.mp ha
    have ht := rees_braid_term (A := A) i j he (edgeDegree A i j) 0 a ha'
      (P.t i j h : k)
    have hd := rees_exponent (A := A) i j (edgeDegree A i j) 0
    simp only [zero_mul, add_zero, mul_comm (edgeDegree A i j) (A.symmetrizer i), Nat.sub_self,
      mul_zero] at hd
    simpa only [zero_mul, add_zero, hd, pow_zero, mul_one, rees_t, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using ht
  · apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro a ha
    simpa only [rees_s] using rees_braid_term (A := A) i j he p q a
      (Finset.mem_range.mp ha) (P.s i j h p q)

open scoped LaurentPolynomial in
open LaurentPolynomial in
/-- After inverting the deformation variable, the Rees parameters are the rescaling by
the dot and crossing degrees of the original parameters over the Laurent ring. -/
theorem IsFiltered.rescale_map_eq_rees_map {P : Parameters A k} (hP : P.IsFiltered) :
    (P.map (algebraMap k k[T;T⁻¹])).rescale (degreeDotScale A k) (degreeCrossingScale A k) =
      P.rees.map (algebraMap (Polynomial k) k[T;T⁻¹]) := by
  refine Parameters.ext (funext fun i => funext fun j => funext fun h => Units.ext ?_)
    (funext fun i => funext fun j => funext fun h => funext fun p => funext fun q => ?_)
  · simp only [rescale_t, map_t, rees_t, Units.val_mul, Units.val_pow_eq_pow_val,
      val_inv_degreeDotScale, val_degreeCrossingScale, Units.coe_map, RingHom.coe_toMonoidHom,
      ← LaurentPolynomial.C_eq_algebraMap, algebraMap_eq_toLaurent, Polynomial.toLaurent_C, T_pow,
      mul_right_comm _ (LaurentPolynomial.C _), ← T_add]
    rw [symmetrizer_mul_edgeDegree A j i]
    convert one_mul (LaurentPolynomial.C (P.t i j h : k)) using 2
    rw [← T_zero]
    congr 1
    push_cast
    ring
  · simp only [rescale_s, map_s, rees_s, val_inv_degreeDotScale, val_degreeCrossingScale,
      ← LaurentPolynomial.C_eq_algebraMap, algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C_mul_X_pow, T_pow, mul_right_comm _ (LaurentPolynomial.C _), ← T_add]
    by_cases hs : P.s i j h p q = 0
    · simp [hs]
    rw [symmetrizer_mul_edgeDegree A j i, mul_comm]
    congr 2
    have hb := (P.isFiltered_iff.mp hP) i j h p q hs
    rw [Int.natCast_sub (by nlinarith)]
    push_cast
    ring

end TauCeti.KLR.Parameters
