/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
import TauCeti.LinearAlgebra.Lagrange

/-!
# A partial-fraction identity for Macdonald's difference operators

For `q ≠ 0` and distinct elements `x i` of a field, `i ∈ s`, with no `x i` equal to some `q x j`,
we prove

`∑ j, ∏ i ≠ j, (t x j - x i) / (x j - x i) · (t x i - q x j) / (x i - q x j) =
  ∑ j, ∏ i ≠ j, (t x i - x j) / (x i - x j) · (t x j - q x i) / (x j - q x i)`

(`TauCeti.Macdonald.sum_prod_mul_sub_div_mul_div_comm`). Up to a
common factor, the two sides are the coefficients of the shift of the variables `x i`, `i ∈ s`, by
`q` in the two products of Macdonald's difference operators of orders `1` and `#s - 1`, so the
identity enters the proof that such operators commute.

The two sides are, up to opposite constants, the sums of the residues at the points `z = x j` and
`z = x j / q` of the rational function
`∏ i ∈ s, (t z - x i) (t x i - q z) / (z ∏ i ∈ s, (z - x i) (x i - q z))`, whose residues at `0` and
at infinity cancel.

## References

* S. N. M. Ruijsenaars, *Complete integrability of relativistic Calogero–Moser systems and elliptic
  function identities*, Comm. Math. Phys. 110 (1987), 191–213: the functional equations that express
  the commutation of difference operators of this kind. The identity here is the case of one-element
  subsets for the function `(t a - b) / (a - b)`, proved by partial fractions.
-/

public section

open Finset Polynomial

namespace TauCeti.Macdonald

variable {ι K : Type*} [Field K] [DecidableEq ι] {s : Finset ι}

/-- The sum of the residues of `∏ i ∈ s, A i / (X ∏ i ∈ s, (X - x i) (X - y i))` at the nodes `x j`
and `y j`, for polynomials `A i` of degree at most `2`, vanishes if there are polynomials `B i` of
degree at most `2` that vanish at `x i` and `y i` and have the same value at `0` and the same
coefficient of `X ^ 2` as `A i`. -/
private theorem sum_prod_eval_div_add_sum_prod_eval_div_eq_zero {x y : ι → K}
    (hx : Set.InjOn x s) (hy : Set.InjOn y s) (hxy : ∀ i ∈ s, ∀ j ∈ s, x i ≠ y j)
    (hx₀ : ∀ i ∈ s, x i ≠ 0) (hy₀ : ∀ i ∈ s, y i ≠ 0) {A B : ι → K[X]}
    (hA : ∀ i, (A i).natDegree ≤ 2) (hB : ∀ i, (B i).natDegree ≤ 2)
    (hAB : ∀ i, (A i).coeff 2 = (B i).coeff 2) (hAB₀ : ∀ i, (A i).eval 0 = (B i).eval 0)
    (hBx : ∀ i, (B i).eval (x i) = 0) (hBy : ∀ i, (B i).eval (y i) = 0) :
    ∑ j ∈ s, (∏ i ∈ s, (A i).eval (x j)) /
        (x j * ((x j - y j) * ∏ i ∈ s.erase j, (x j - x i) * (x j - y i))) +
      ∑ j ∈ s, (∏ i ∈ s, (A i).eval (y j)) /
        (y j * ((y j - x j) * ∏ i ∈ s.erase j, (y j - y i) * (y j - x i))) = 0 := by
  -- `F` has degree less than the number of nodes, vanishes at `0`, and is `∏ A i` at the nodes.
  set F := ∏ i ∈ s, A i - ∏ i ∈ s, B i with hF
  have hdeg : F.degree < #(s.disjSum s) := by
    rw [degree_lt_iff_coeff_zero, card_disjSum, ← mul_two]
    intro m hm
    rcases hm.eq_or_lt with rfl | hm
    · rw [coeff_sub, coeff_prod_of_natDegree_le _ _ _ fun i _ ↦ hA i,
        coeff_prod_of_natDegree_le _ _ _ fun i _ ↦ hB i, prod_congr rfl fun i _ ↦ hAB i, sub_self]
    · refine coeff_eq_zero_of_natDegree_lt ((natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)) <;>
        refine ((natDegree_prod_le _ _).trans (sum_le_card_nsmul _ _ 2 fun i _ ↦ ?_)).trans_lt
          (by simpa using hm)
      exacts [hA i, hB i]
  have hinj : Set.InjOn (Sum.elim x y) (s.disjSum s) := by
    refine (Set.InjOn.sumElim (s := (↑s, ↑s)) hx hy hxy).mono ?_
    rintro (i | i) hi <;> simpa using hi
  have hnodal : Lagrange.nodal (s.disjSum s) (Sum.elim x y) =
      Lagrange.nodal s x * Lagrange.nodal s y := by
    simp [Lagrange.nodal, prod_disjSum]
  -- The value of `F` and the derivative of the nodal polynomial at a node `z j`.
  have hFz {z : ι → K} (hz : ∀ i, (B i).eval (z i) = 0) {j : ι} (hj : j ∈ s) :
      F.eval (z j) = ∏ i ∈ s, (A i).eval (z j) := by
    rw [hF, eval_sub, eval_prod, eval_prod,
      prod_eq_zero (f := fun i ↦ (B i).eval (z j)) hj (hz j), sub_zero]
  have hderiv (z w : ι → K) {j : ι} (hj : j ∈ s) :
      (derivative (Lagrange.nodal s z * Lagrange.nodal s w)).eval (z j) =
        (z j - w j) * ∏ i ∈ s.erase j, (z j - z i) * (z j - w i) := by
    rw [Lagrange.eval_derivative_nodal_mul hj, Lagrange.eval_nodal_eq_mul_eval_nodal_erase hj,
      Lagrange.eval_nodal, Lagrange.eval_nodal, prod_mul_distrib, mul_left_comm]
  have key := Lagrange.sum_eval_div_sub_mul_eval_derivative_nodal hinj (c := 0)
    (by simpa [eq_comm] using And.intro hx₀ hy₀) hdeg
  have hF₀ : F.eval 0 = 0 := by simp [hF, eval_prod, hAB₀]
  rw [hF₀, zero_div, neg_zero, hnodal, sum_disjSum] at key
  rw [← key]
  congr 1 <;> refine sum_congr rfl fun j hj ↦ ?_
  · rw [Sum.elim_inl, hderiv x y hj, hFz hBx hj, sub_zero]
  · rw [Sum.elim_inr, mul_comm (Lagrange.nodal s x), hderiv y x hj, hFz hBy hj, sub_zero]

/-- The residue at `z = x j` of
`∏ i ∈ s, (t z - x i) (t x i - q z) / (z ∏ i ∈ s, (z - x i) (z - x i / q))` is a constant times the
summand for `j` of the left side of `sum_prod_mul_sub_div_mul_div_comm`. -/
private theorem prod_div_eq_mul_prod_left {x : ι → K} {q : K} (hq : q ≠ 0) (hq₁ : q - 1 ≠ 0)
    (t : K) {j : ι} (hj : j ∈ s) (hxj : x j ≠ 0) :
    (∏ i ∈ s, (t * x j - x i) * (t * x i - q * x j)) /
        (x j * ((x j - x j / q) * ∏ i ∈ s.erase j, (x j - x i) * (x j - x i / q))) =
      (t - 1) * (t - q) * q / (q - 1) * (-q) ^ (#s - 1) *
        ∏ i ∈ s.erase j, (t * x j - x i) / (x j - x i) *
          ((t * x i - q * x j) / (x i - q * x j)) := by
  rw [← mul_prod_erase s _ hj, ← mul_assoc (x j), mul_div_mul_comm, ← prod_div_distrib,
    mul_assoc, ← card_erase_of_mem hj, ← prod_const, ← prod_mul_distrib]
  congr 1
  · field_simp
  · refine prod_congr rfl fun i _ ↦ ?_
    have h₃ : x j - x i / q = (x i - q * x j) / -q := by field_simp; ring
    rw [h₃]
    field_simp

/-- The residue at `z = x j / q` of the rational function of `prod_div_eq_mul_prod_left` is minus
the constant of that lemma times the summand for `j` of the right side of
`sum_prod_mul_sub_div_mul_div_comm`. -/
private theorem prod_div_eq_mul_prod_right {x : ι → K} {q : K} (hq : q ≠ 0) (hq₁ : q - 1 ≠ 0)
    (t : K) {j : ι} (hj : j ∈ s) (hxj : x j ≠ 0) :
    (∏ i ∈ s, (t * (x j / q) - x i) * (t * x i - q * (x j / q))) /
        (x j / q * ((x j / q - x j) *
          ∏ i ∈ s.erase j, (x j / q - x i / q) * (x j / q - x i))) =
      -((t - 1) * (t - q) * q / (q - 1) * (-q) ^ (#s - 1)) *
        ∏ i ∈ s.erase j, (t * x i - x j) / (x i - x j) *
          ((t * x j - q * x i) / (x j - q * x i)) := by
  rw [← mul_prod_erase s _ hj, ← mul_assoc (x j / q), mul_div_mul_comm, ← prod_div_distrib,
    neg_mul_eq_neg_mul, mul_assoc, ← card_erase_of_mem hj, ← prod_const, ← prod_mul_distrib]
  congr 1
  · have h₃ : x j / q - x j = -(x j * (q - 1) / q) := by field_simp; ring
    rw [h₃]
    field_simp
  · refine prod_congr rfl fun i _ ↦ ?_
    have h₃ : x j / q - x i = (x j - q * x i) / q := by field_simp
    have h₄ : x j / q - x i / q = -((x i - x j) / q) := by ring
    rw [h₃, h₄]
    field_simp

/-- **A partial-fraction identity.** For `q ≠ 0` and distinct `x i`, `i ∈ s`, none of which is `q`
times some `x j`, the sum
`∑ j, ∏ i ≠ j, (t x j - x i) / (x j - x i) · (t x i - q x j) / (x i - q x j)`
does not change when `x i` and `x j` are exchanged in all its factors. -/
theorem sum_prod_mul_sub_div_mul_div_comm {x : ι → K} (hx : Set.InjOn x s) {q : K} (hq : q ≠ 0)
    (hxq : ∀ i ∈ s, ∀ j ∈ s, x i ≠ q * x j) (t : K) :
    ∑ j ∈ s, ∏ i ∈ s.erase j, (t * x j - x i) / (x j - x i) *
        ((t * x i - q * x j) / (x i - q * x j)) =
      ∑ j ∈ s, ∏ i ∈ s.erase j, (t * x i - x j) / (x i - x j) *
        ((t * x j - q * x i) / (x j - q * x i)) := by
  -- For `t = 1` and for `t = q` the two sides agree factor by factor.
  by_cases ht : t = 1 ∨ t = q
  · refine sum_congr rfl fun j hj ↦ prod_congr rfl fun i hi ↦ ?_
    obtain ⟨hij, hi⟩ := mem_erase.1 hi
    have h {a b : K} (hab : a ≠ b) : a - b ≠ 0 := sub_ne_zero.2 hab
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero (h (hx.ne hj hi hij.symm)) (h (hxq i hi j hj)))
      (mul_ne_zero (h (hx.ne hi hj hij)) (h (hxq j hj i hi)))]
    rcases ht with rfl | rfl <;> ring
  obtain ⟨ht₁, htq⟩ := not_or.1 ht
  rcases s.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp
  have hq₁ : q - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ hxq j₀ hj₀ j₀ hj₀ (by rw [h, one_mul])
  have hx₀ (j : ι) (hj : j ∈ s) : x j ≠ 0 := fun h ↦ hxq j hj j hj (by simp [h])
  have hcoeff (a : K) : ((C t * X - C a) * (C (t * a) - C q * X)).coeff 2 = -(t * q) ∧
      (C t * (X - C a) * (C a - C q * X)).coeff 2 = -(t * q) := by
    constructor <;> compute_degree!
  have key := sum_prod_eval_div_add_sum_prod_eval_div_eq_zero (y := fun j ↦ x j / q)
    (A := fun i ↦ (C t * X - C (x i)) * (C (t * x i) - C q * X))
    (B := fun i ↦ C t * (X - C (x i)) * (C (x i) - C q * X)) hx
    (fun i hi j hj h ↦ hx hi hj ((div_left_inj₀ hq).1 h))
    (fun i hi j hj h ↦ hxq j hj i hi (by rw [h, mul_div_cancel₀ _ hq]))
    hx₀ (fun j hj ↦ div_ne_zero (hx₀ j hj) hq) (fun i ↦ by compute_degree)
    (fun i ↦ by compute_degree) (fun i ↦ (hcoeff (x i)).1.trans (hcoeff (x i)).2.symm)
    (fun i ↦ by simp; ring) (fun i ↦ by simp) (fun i ↦ by simp [mul_div_cancel₀ _ hq])
  simp only [eval_mul, eval_sub, eval_C, eval_X] at key
  -- The residues at `x j` and `x j / q` are the summands of the two sides, times `c` and `-c`.
  have hc : (t - 1) * (t - q) * q / (q - 1) * (-q) ^ (#s - 1) ≠ 0 := by
    simp [hq, hq₁, sub_ne_zero.2 ht₁, sub_ne_zero.2 htq]
  refine mul_left_cancel₀ hc (sub_eq_zero.1 ?_)
  rw [← key, sub_eq_add_neg, ← neg_mul, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun j hj ↦ ?_
  · exact (prod_div_eq_mul_prod_left hq hq₁ t hj (hx₀ j hj)).symm
  · exact (prod_div_eq_mul_prod_right hq hq₁ t hj (hx₀ j hj)).symm

end TauCeti.Macdonald
