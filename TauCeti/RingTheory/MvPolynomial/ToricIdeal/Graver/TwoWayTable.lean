/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.GraverBasis.TwoWayTable
public import TauCeti.Combinatorics.VectorPartition.MarkovBasis
public import TauCeti.RingTheory.MvPolynomial.Binomial.Move
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic
import TauCeti.Algebra.Order.Sub.Basic
import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Graver.Basic
import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Graver.MarkovBasis
import TauCeti.RingTheory.MvPolynomial.ToricIdeal.MarkovBasis

/-!
# The toric ideal and a Markov basis of two-way tables

For finite types `ι` and `κ`, take a variable `X (a, b)` for every cell of an `ι × κ` table. The
toric ideal of the margin matrix `Matrix.tableMarginMatrix ι κ` is the kernel of the map that sends
`X (a, b)` to the product of a variable for the row `a` and a variable for the column `b`. A cycle
of the complete bipartite graph on `ι` and `κ`, through distinct rows `i t` and distinct columns
`j t`, gives the binomial `∏ t, X (i t, j t) - ∏ t, X (i (t + 1), j t)`.

As the Graver basis of the margin matrix consists of the alternating moves along these cycles, these
moves connect any two nonnegative integer tables with the same margins, the binomials of the cycles
generate the toric ideal, and every element of every reduced Gröbner basis of the toric ideal is
such a binomial.

## Main statements

* `TauCeti.moveBinomial_tableCycle`: the binomial of the alternating move along a cycle.
* `Matrix.isMarkovBasis_tableCycle`: the alternating moves along the cycles are a Markov basis of
  the margin matrix.
* `Matrix.span_tableCycle_eq_toricIdeal`: the binomials of the cycles generate the toric ideal.
* `MonomialOrder.IsReducedGroebnerBasis.exists_eq_prod_X_sub_prod_X_tableMarginMatrix`: every
  element of a reduced Gröbner basis of the toric ideal is the binomial of a cycle.

## References

* A. Conca, *A universal tale of determinants and Gröbner bases*, arXiv:2403.07098, pp. 5–6.
* M. Drton, B. Sturmfels and S. Sullivant, *Lectures on Algebraic Statistics*, Oberwolfach
  Seminars **39**, Birkhäuser, 2009, Chapter 1, for Markov bases of tables.
-/

public section

open Function MvPolynomial TauCeti

namespace TauCeti

variable {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι] [DecidableEq κ] {k : ℕ}
  {i : Fin k → ι} {j : Fin k → κ}

omit [Finite ι] [Finite κ] in
/-- The entries of the alternating move along a closed walk, as differences of the entries of two
sums of unit vectors. -/
private theorem tableCycle_eq_natCast_sub_natCast (i : Fin k → ι) (j : Fin k → κ) :
    tableCycle i j = fun p =>
      (((∑ t, Finsupp.single (i t, j t) 1 : ι × κ →₀ ℕ) p : ℕ) : ℤ) -
        ((∑ t, Finsupp.single (i (finRotate k t), j t) 1 : ι × κ →₀ ℕ) p : ℕ) := by
  ext p
  simp [-finRotate_apply, tableCycle_apply, Finsupp.single_apply]

omit [Finite ι] [Finite κ] [DecidableEq ι] [DecidableEq κ] in
/-- The cells `(i t, j t)` and the cells `(i (t + 1), j t)` of a cycle are disjoint. -/
private theorem sum_single_inf_sum_single_eq_zero (hk : 2 ≤ k) (hi : Injective i)
    (hj : Injective j) :
    (∑ t, Finsupp.single (i t, j t) 1 : ι × κ →₀ ℕ) ⊓
      ∑ t, Finsupp.single (i (finRotate k t), j t) 1 = 0 := by
  classical
  ext p
  refine Nat.min_eq_zero_iff.2 (or_iff_not_and_not.2 fun ⟨h₁, h₂⟩ => ?_)
  simp only [sum_apply, Finsupp.single_apply] at h₁ h₂
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₂
  have hst := (ite_ne_right_iff.1 hs).1.symm.trans (ite_ne_right_iff.1 ht).1
  -- The move of the cycle would be both `1` and `-1` at this cell.
  have := tableCycle_apply_self hk hi hj s
  rw [hst, tableCycle_apply_finRotate hk hi hj] at this
  omega

/-- The positive part of the alternating move along a cycle is the sum of the unit vectors of the
cells `(i t, j t)`. -/
theorem posExponent_tableCycle (hk : 2 ≤ k) (hi : Injective i) (hj : Injective j) :
    posExponent (tableCycle i j) = ∑ t, Finsupp.single (i t, j t) 1 := by
  rw [tableCycle_eq_natCast_sub_natCast, Finsupp.posExponent_natCast_sub_natCast,
    tsub_eq_left_of_inf_eq_zero (sum_single_inf_sum_single_eq_zero hk hi hj)]

/-- The negative part of the alternating move along a cycle is the sum of the unit vectors of the
cells `(i (t + 1), j t)`. -/
theorem posExponent_neg_tableCycle (hk : 2 ≤ k) (hi : Injective i) (hj : Injective j) :
    posExponent (-tableCycle i j) = ∑ t, Finsupp.single (i (finRotate k t), j t) 1 := by
  simp only [tableCycle_eq_natCast_sub_natCast, Pi.neg_def, neg_sub,
    Finsupp.posExponent_natCast_sub_natCast]
  exact tsub_eq_left_of_inf_eq_zero
    ((inf_comm _ _).trans (sum_single_inf_sum_single_eq_zero hk hi hj))

/-- **The binomial of a cycle** through distinct rows `i t` and distinct columns `j t` is
`∏ t, X (i t, j t) - ∏ t, X (i (t + 1), j t)`. -/
theorem moveBinomial_tableCycle (R : Type*) [CommRing R] (hi : Injective i) (hj : Injective j) :
    moveBinomial R (tableCycle i j) =
      ∏ t, X (i t, j t) - ∏ t, X (i (finRotate k t), j t) := by
  obtain hk | hk : k ≤ 1 ∨ 2 ≤ k := by omega
  · have := Fin.subsingleton_iff_le_one.2 hk
    rw [tableCycle_eq_zero_of_le_one hk, moveBinomial_zero, eq_comm, sub_eq_zero]
    exact Finset.prod_congr rfl fun t _ => by rw [Subsingleton.elim (finRotate k t) t]
  · rw [moveBinomial_def, posExponent_tableCycle hk hi hj, posExponent_neg_tableCycle hk hi hj,
      monomial_sum_one, monomial_sum_one]
    simp only [X]

end TauCeti

namespace Matrix

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **A Markov basis of two-way tables.** Any two nonnegative integer tables with the same row sums
and the same column sums are joined, through such tables, by the alternating moves along the cycles
of the complete bipartite graph on the rows and the columns. -/
theorem isMarkovBasis_tableCycle [Fintype ι] [Fintype κ] :
    (tableMarginMatrix ι κ).IsMarkovBasis {c | ∃ (k : ℕ) (i : Fin k → ι) (j : Fin k → κ),
      2 ≤ k ∧ Injective i ∧ Injective j ∧ c = tableCycle i j} := by
  simpa only [← mem_graverBasis_tableMarginMatrix_iff, Set.ofPred_mem_eq] using
    isMarkovBasis_graverBasis (tableMarginMatrix ι κ)

/-- **The toric ideal of two-way tables** is generated, over every commutative ring, by the
binomials `∏ t, X (i t, j t) - ∏ t, X (i (t + 1), j t)` of the cycles of the complete bipartite
graph on the rows and the columns. -/
theorem span_tableCycle_eq_toricIdeal [Finite ι] [Finite κ] (R : Type*) [CommRing R] :
    Ideal.span {f : MvPolynomial (ι × κ) R | ∃ (k : ℕ) (i : Fin k → ι) (j : Fin k → κ),
      2 ≤ k ∧ Injective i ∧ Injective j ∧
        f = ∏ t, X (i t, j t) - ∏ t, X (i (finRotate k t), j t)} =
      toricIdeal R fun p a => tableMarginMatrix ι κ a p := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  rw [← (isMarkovBasis_graverBasis (tableMarginMatrix ι κ)).span_moveBinomial_eq_toricIdeal R
    fun _ => mulVec_eq_zero_of_mem_graverBasis]
  congr 1
  ext f
  simp only [Set.mem_image, mem_graverBasis_tableMarginMatrix_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, i, j, hk, hi, hj, rfl⟩
    exact ⟨_, ⟨k, i, j, hk, hi, hj, rfl⟩, moveBinomial_tableCycle R hi hj⟩
  · rintro ⟨_, ⟨k, i, j, hk, hi, hj, rfl⟩, rfl⟩
    exact ⟨k, i, j, hk, hi, hj, moveBinomial_tableCycle R hi hj⟩

end Matrix

namespace MonomialOrder

open Matrix

variable {ι κ R : Type*} [Finite ι] [Finite κ] [DecidableEq ι] [DecidableEq κ] [CommRing R]
  {m : MonomialOrder (ι × κ)} {G : Set (MvPolynomial (ι × κ) R)} {g : MvPolynomial (ι × κ) R}

/-- **Reduced Gröbner bases of two-way tables.** Every element of a reduced Gröbner basis of the
toric ideal of the margin matrix, for any monomial order, is the binomial
`∏ t, X (i t, j t) - ∏ t, X (i (t + 1), j t)` of a cycle of the complete bipartite graph on the rows
and the columns, and its leading term is the first product. -/
theorem IsReducedGroebnerBasis.exists_eq_prod_X_sub_prod_X_tableMarginMatrix
    (hG : m.IsReducedGroebnerBasis G (toricIdeal R fun p a => tableMarginMatrix ι κ a p))
    (hg : g ∈ G) :
    ∃ (k : ℕ) (i : Fin k → ι) (j : Fin k → κ), 2 ≤ k ∧ Injective i ∧ Injective j ∧
      g = ∏ t, X (i t, j t) - ∏ t, X (i (finRotate k t), j t) ∧
      m.degree g = ∑ t, Finsupp.single (i t, j t) 1 := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨v, hv, rfl, hdeg⟩ := hG.exists_mem_graverBasis_eq_moveBinomial hg
  obtain ⟨k, i, j, hk, hi, hj, rfl⟩ := mem_graverBasis_tableMarginMatrix_iff.1 hv
  exact ⟨k, i, j, hk, hi, hj, moveBinomial_tableCycle R hi hj,
    hdeg.trans (posExponent_tableCycle hk hi hj)⟩

end MonomialOrder
