/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.BraidPolynomial
public import TauCeti.LinearAlgebra.Matrix.Cartan.Quiver

/-!
# Quiver parameters for quiver Hecke algebras

A directed adjacency relation specifies at most one arrow in each direction between distinct
vertices. It determines a symmetric Cartan datum with all symmetrizers equal to one. The
quadratic polynomial for distinct colours is the product of a factor v - u for an arrow
from the first colour to the second and a factor u - v for an arrow in the opposite direction.
In particular, opposite arrows give the negative square of the difference. The construction
for arbitrary natural arrow counts is proved first, with signed binomial lower coefficients;
the adjacency construction specializes those counts to zero or one.

These homogeneous parameters, and the associated braid polynomials, give the KLR relations
for the oriented residue quivers used in the Brundan–Kleshchev isomorphism. No finiteness
condition is needed on the set of colours.

## References

* M. Varagnolo and E. Vasserot, *Canonical bases and KLR-algebras*, §3.3(c).
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.4.
* J. Brundan and A. Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov–Lauda
  algebras*, Main Theorem.
-/

public section

namespace TauCeti.KLR

open _root_.MvPolynomial

variable {I : Type*} (h : I → I → ℕ)

/-- The leading exponent counts arrows in both directions. -/
@[simp]
theorem edgeDegree_quiverDatumOfCounts_of_ne {i j : I} (hij : i ≠ j) :
    edgeDegree (quiverDatumOfCounts h) i j = h i j + h j i := by
  rw [edgeDegree_def, quiverDatumOfCounts_cartan_of_ne h hij, neg_neg, Int.toNat_natCast]

variable (k : Type*) [CommRing k]

/-- Rouquier's parameters for arbitrary directed arrow counts, with binomial lower
coefficients. Loop counts are ignored. -/
noncomputable def quiverParametersOfCounts : Parameters (quiverDatumOfCounts h) k where
  t i j _ := (-1 : kˣ) ^ h i j
  t_symm i j hij hz := by
    rw [quiverDatumOfCounts_cartan_of_ne h hij] at hz
    have hi : h i j = 0 := by omega
    have hj : h j i = 0 := by omega
    simp [hi, hj]
  s i j _ p q := if (p : ℕ) + q = h i j + h j i then
    (-1 : k) ^ (h i j + q) * ((h i j + h j i).choose p : k) else 0
  s_symm i j _ p q := by
    by_cases hc : (p : ℕ) + q = h i j + h j i
    · have hc' : (q : ℕ) + p = h j i + h i j := by omega
      simp only [hc, hc', ite_true]
      rw [add_comm (h j i) (h i j),
        ← Nat.choose_symm_of_eq_add (by omega : h i j + h j i = q + p)]
      congr 1
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := h j i + (p : ℕ))]
      congr 1
      omega
    · have hc' : ¬ (q : ℕ) + p = h j i + h i j := by omega
      simp only [hc, hc', ite_false]

/-- The leading unit is the sign of the forward arrow count. -/
@[simp]
theorem quiverParametersOfCounts_t {i j : I} (hij : i ≠ j) :
    (quiverParametersOfCounts h k).t i j hij = (-1 : kˣ) ^ h i j := (rfl)

/-- The lower coefficients are the signed binomial coefficients in the required total degree. -/
@[simp]
theorem quiverParametersOfCounts_s {i j : I} (hij : i ≠ j)
    (p : Fin (edgeDegree (quiverDatumOfCounts h) i j))
    (q : Fin (edgeDegree (quiverDatumOfCounts h) j i)) :
    (quiverParametersOfCounts h k).s i j hij p q =
      if (p : ℕ) + q = h i j + h j i then
        (-1 : k) ^ (h i j + q) * ((h i j + h j i).choose p : k) else 0 := (rfl)

/-- Arrow-count parameters are homogeneous for the constant symmetrizer one. -/
@[simp]
theorem isHomogeneous_quiverParametersOfCounts :
    (quiverParametersOfCounts h k).IsHomogeneous := by
  rw [Parameters.isHomogeneous_iff]
  intro i j hij p q hw
  have hc : ¬ (p : ℕ) + q = h i j + h j i := by
    simpa [hij] using hw
  simp [hc]

/-- Arrow-count parameters induce the standard grading of the presented algebra. -/
instance : Fact (quiverParametersOfCounts h k).IsHomogeneous :=
  ⟨isHomogeneous_quiverParametersOfCounts h k⟩

-- Collapse the inner sum to the unique complementary exponent; the zero exponent
-- contributes nothing because the complementary exponent lies outside the lower range.
-- The guards match sum_fin_eq_sum_range after the dependent Fin bounds are rewritten,
-- so this helper can be applied directly to the coefficient sum in Q.
private lemma sum_binomial_lower (k : Type*) [CommRing k] (a M x : ℕ)
    (hx : x ∈ Finset.range (M + 1)) :
      (if x < M + 1 then ∑ y ∈ Finset.range (M + 1), (if y < M + 1 then
        C (if x + y = M + 1 then (-1 : k) ^ (a + y) * ((M + 1).choose x : k) else 0) *
          (X 0 : MvPolynomial (Fin 2) k) ^ x * X 1 ^ y else 0) else 0) =
      if x = 0 then 0 else
        C ((-1 : k) ^ (a + (M + 1 - x)) * ((M + 1).choose x : k)) *
          X 0 ^ x * X 1 ^ (M + 1 - x) := by
  have hx' := Finset.mem_range.1 hx
  rw [ite_eq_left hx']
  split_ifs with h0x
  · refine Finset.sum_eq_zero fun y hy => ?_
    have := Finset.mem_range.1 hy
    simp [h0x]
    omega
  · rw [Finset.sum_eq_single (M + 1 - x)]
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · intro y _ hy
      split_ifs <;> first | rfl | (exfalso; omega) | simp
    · intro hy
      exact absurd (Finset.mem_range.2 (by omega)) hy

/-- For distinct colours, arrow-count parameters give Rouquier's signed power of the
variable difference (Varagnolo–Vasserot §3.3(c)). -/
@[simp]
theorem Q_quiverParametersOfCounts_of_ne {i j : I} (hij : i ≠ j) :
    (quiverParametersOfCounts h k).Q i j =
      C ((-1 : k) ^ h i j) * (X 0 - X 1) ^ (h i j + h j i) := by
  have hc : (quiverDatumOfCounts h).cartan i j = -((h i j + h j i : ℕ) : ℤ) := by
    simp [hij]
  have he := edgeDegree_quiverDatumOfCounts_of_ne h hij
  have he' : edgeDegree (quiverDatumOfCounts h) j i = h i j + h j i := by
    simp [hij.symm, add_comm]
  have ht (a b : I) (hab : a ≠ b) :
      ((quiverParametersOfCounts h k).t a b hab : k) = (-1 : k) ^ h a b := by
    simp
  by_cases h0 : h i j + h j i = 0
  · have hz : (quiverDatumOfCounts h).cartan i j = 0 := by simp [hc, h0]
    rw [Parameters.Q_of_cartan_eq_zero _ hij hz, ht, h0, pow_zero, mul_one]
  have hz : (quiverDatumOfCounts h).cartan i j ≠ 0 := by rw [hc]; omega
  rw [Parameters.Q_of_cartan_ne_zero _ hij hz, ht, ht]
  simp only [quiverParametersOfCounts_s, Finset.sum_fin_eq_sum_range, dite_eq_ite]
  obtain ⟨M, hM⟩ : ∃ M, h i j + h j i = M + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero h0).symm⟩
  have hji : (-1 : k) ^ h j i = (-1) ^ h i j * (-1) ^ (M + 1) := by
    rw [← hM, ← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := _ + _)]
    congr 1
    omega
  rw [he, he', hM, hji]
  -- Collapse to complementary exponents, then compare with sub_pow term by term.
  -- The leading coefficients supply the two endpoints of the binomial expansion.
  have hterm (x : ℕ) (hx : x ≤ M + 1) :
      C ((-1 : k) ^ (h i j + (M + 1 - x)) * ((M + 1).choose x : k)) *
          (X 0 : MvPolynomial (Fin 2) k) ^ x * X 1 ^ (M + 1 - x) =
        C ((-1) ^ h i j) *
          ((-1) ^ (x + (M + 1)) * X 0 ^ x * X 1 ^ (M + 1 - x) *
            ((M + 1).choose x : MvPolynomial (Fin 2) k)) := by
    have hs : (-1 : MvPolynomial (Fin 2) k) ^ (M + 1 - x) = (-1) ^ (x + (M + 1)) := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := x + (M + 1))]
      congr 1
      omega
    simp only [pow_add (-1 : k), map_mul, map_pow, map_neg, map_one, map_natCast, hs]
    ring
  rw [Finset.sum_congr rfl (sum_binomial_lower k (h i j) M), Finset.sum_range_succ']
  rw [sub_pow, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, ite_false, ite_true, add_zero, mul_add, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x hx => hterm (x + 1) (by have := Finset.mem_range.1 hx; omega)]
  rw [← two_mul (M + 1), pow_mul, neg_one_sq, one_pow]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
    pow_zero, one_mul, mul_one, map_mul, map_pow, map_neg, map_one, pow_add]
  ring

/-- Coefficient change preserves the arrow-count parameters. -/
@[simp]
theorem map_quiverParametersOfCounts {k' : Type*} [CommRing k'] (f : k →+* k') :
    (quiverParametersOfCounts h k).map f = quiverParametersOfCounts h k' := by
  apply Parameters.ext
  · funext i j hij
    apply Units.ext
    simp
  · funext i j hij p q
    simp only [Parameters.map_s, quiverParametersOfCounts_s]
    split_ifs <;> simp

variable {I : Type*} (arrow : I → I → Prop)

variable (k : Type*) [CommRing k]

open Classical in
/-- Rouquier's parameters for a directed adjacency relation. The leading unit is negative
in the direction of an arrow. The mixed coefficient for opposite arrows is two. -/
noncomputable def quiverParameters : Parameters (quiverDatum arrow) k :=
  quiverParametersOfCounts (fun i j => if arrow i j then 1 else 0) k

open Classical in
/-- Adjacency parameters are the arrow-count parameters with counts zero or one. -/
theorem quiverParameters_def :
    quiverParameters arrow k =
      quiverParametersOfCounts (fun i j => if arrow i j then 1 else 0) k := (rfl)

open Classical in
/-- The leading unit is the sign determined by the forward arrow. -/
@[simp]
theorem quiverParameters_t {i j : I} (h : i ≠ j) :
    (quiverParameters arrow k).t i j h = if arrow i j then -1 else 1 := by
  classical
  rw [quiverParameters, quiverParametersOfCounts_t]
  split <;> simp

open Classical in
/-- A lower coefficient is two at bidegree (1,1) for opposite arrows and zero otherwise. -/
@[simp]
theorem quiverParameters_s {i j : I} (h : i ≠ j)
    (p : Fin (edgeDegree (quiverDatum arrow) i j)) (q : Fin (edgeDegree (quiverDatum arrow) j i)) :
    (quiverParameters arrow k).s i j h p q =
      if (arrow i j ∧ arrow j i) ∧ (p : ℕ) = 1 ∧ (q : ℕ) = 1 then 2 else 0 := by
  classical
  have hp := p.isLt
  have hq := q.isLt
  simp only [edgeDegree_quiverDatumOfCounts_of_ne _ h,
    edgeDegree_quiverDatumOfCounts_of_ne _ h.symm] at hp hq
  rw [quiverParameters, quiverParametersOfCounts_s]
  by_cases hij : arrow i j <;> by_cases hji : arrow j i <;> simp_all only [ite_true, ite_false]
  all_goals interval_cases p.val <;> interval_cases q.val <;> norm_num [hij, hji]

/-- The quiver parameters are homogeneous for the constant symmetrizer one. -/
@[simp]
theorem isHomogeneous_quiverParameters : (quiverParameters arrow k).IsHomogeneous := by
  rw [quiverParameters_def]
  exact isHomogeneous_quiverParametersOfCounts _ k

/-- The quiver parameters induce the standard grading of the presented algebra. -/
instance : Fact (quiverParameters arrow k).IsHomogeneous :=
  ⟨isHomogeneous_quiverParameters arrow k⟩

open Classical in
/-- For distinct vertices, the quadratic polynomial is the product of the factors
contributed by the two possible arrows. -/
theorem Q_quiverParameters_of_ne {i j : I} (h : i ≠ j) :
    (quiverParameters arrow k).Q i j =
      (if arrow i j then X 1 - X 0 else 1) * (if arrow j i then X 0 - X 1 else 1) := by
  classical
  rw [quiverParameters, Q_quiverParametersOfCounts_of_ne _ k h]
  by_cases hij : arrow i j <;> by_cases hji : arrow j i
  · simp [hij, hji]
    ring
  · simp [hij, hji, sub_eq_add_neg, add_comm]
  · simp [hij, hji]
  · simp [hij, hji]

/-- A single forward arrow gives the quadratic polynomial v - u. -/
@[simp]
theorem Q_quiverParameters_of_arrow {i j : I}
    (hij : arrow i j) (hji : ¬ arrow j i) :
    (quiverParameters arrow k).Q i j = X 1 - X 0 := by
  have h : i ≠ j := by
    rintro rfl
    exact hji hij
  simpa [hij, hji] using Q_quiverParameters_of_ne arrow k h

/-- A single backward arrow gives the quadratic polynomial u - v. -/
@[simp]
theorem Q_quiverParameters_of_reverse_arrow {i j : I}
    (hij : ¬ arrow i j) (hji : arrow j i) :
    (quiverParameters arrow k).Q i j = X 0 - X 1 := by
  have h : i ≠ j := by
    rintro rfl
    exact hij hji
  simpa [hij, hji] using Q_quiverParameters_of_ne arrow k h

/-- Opposite arrows give the negative square of the difference of the dot variables. -/
@[simp]
theorem Q_quiverParameters_of_opposite_arrows {i j : I} (h : i ≠ j)
    (hij : arrow i j) (hji : arrow j i) :
    (quiverParameters arrow k).Q i j = -(X 0 - X 1) ^ 2 := by
  rw [Q_quiverParameters_of_ne arrow k h]
  simp only [hij, hji, ite_true]
  ring

open Classical in
/-- The braid defect for distinct colours in variables u, u', v. With a single arrow it
is the leading sign, and with opposite arrows it is twice the middle dot minus the outer dots. -/
@[simp]
theorem braidPolynomial_quiverParameters_of_ne {i j : I} (h : i ≠ j) :
    (quiverParameters arrow k).braidPolynomial i j =
      if arrow i j then
        if arrow j i then 2 * X 2 - X 0 - X 1 else -1
      else if arrow j i then 1 else 0 := by
  classical
  rw [Parameters.braidPolynomial_eq_iff, Q_quiverParameters_of_ne arrow k h]
  by_cases hij : arrow i j <;> by_cases hji : arrow j i
  · simp [hij, hji, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp [hij, hji]
  · simp [hij, hji]
  · simp [hij, hji]

/-- Extending coefficients preserves the quiver parameters. -/
@[simp]
theorem map_quiverParameters {k' : Type*} [CommRing k'] (f : k →+* k') :
    (quiverParameters arrow k).map f = quiverParameters arrow k' := by
  simp only [quiverParameters_def, map_quiverParametersOfCounts]

end TauCeti.KLR
