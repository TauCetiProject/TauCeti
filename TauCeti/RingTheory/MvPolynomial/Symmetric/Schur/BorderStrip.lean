/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Combinatorics.Young.BorderStripTableau
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MurnaghanNakayama

/-!
# Schur polynomials times products of power sums

Iterating the Murnaghan–Nakayama rule along a list `a = (a₀, …, a_(k-1))` of positive integers
expands the product of a Schur polynomial with the power sums `p_(a_i)` in Schur polynomials. The
coefficients are the skew characters, the signed counts of border-strip tableaux:

`s_μ · p_(a₀) ⋯ p_(a_(k-1)) = ∑_λ χ^(λ / μ)(a) · s_λ`.

This is the expansion that identifies the skew characters with characters of symmetric groups.

## Main statements

* `TauCeti.diagramSchurPoly_mul_prod_psum`, `TauCeti.schurPoly_mul_prod_psum`: the skew characters
  are the coefficients of `s_μ · p_a` in the Schur polynomials.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 3, Example 11, and Section 7.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Theorem 7.17.3.
-/

public section

open MvPolynomial Finset

namespace TauCeti

open YoungDiagram (ofPartition card_ofPartition)

/-- **The skew characters as coefficients**, for a Young diagram `μ` in the alphabet `Fin N`: for a
list `a` of positive integers, `s_μ · ∏ i, p_(a i) = ∑_λ χ^(λ / μ)(a) · s_λ`, the sum running over
the partitions `λ` of `m = |μ| + ∑ i, a i`. The parts of `a` must be positive: `p_0` is the number
of variables, while no rim hook is empty. -/
theorem diagramSchurPoly_mul_prod_psum {R : Type*} [CommRing R] {N m : ℕ} (μ : YoungDiagram)
    {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (hm : μ.card + a.sum = m) :
    diagramSchurPoly N R μ * (a.map (psum (Fin N) R)).prod =
      ∑ lam : m.Partition,
        skewCharacter μ (ofPartition lam) a • diagramSchurPoly N R (ofPartition lam) := by
  classical
  induction a generalizing μ with
  | nil =>
    have hμ : μ.card = m := by simpa using hm
    rw [sum_eq_single (μ.toPartition hμ)]
    · simp
    · intro lam _ hlam
      rw [skewCharacter_nil, ite_eq_right, zero_smul]
      rintro rfl
      exact hlam (by simp)
    · simp
  | cons x a ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, mul_comm (diagramSchurPoly N R μ),
      psum_mul_diagramSchurPoly μ (ha x List.mem_cons_self), sum_mul]
    simp_rw [skewCharacter_cons, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun κ _ ↦ ?_
    rw [mul_assoc, ih (ofPartition κ) (fun y hy ↦ ha y (List.mem_cons_of_mem x hy))
      (by rw [card_ofPartition, ← hm, List.sum_cons, Nat.add_assoc]), mul_sum]
    refine sum_congr rfl fun lam _ ↦ ?_
    simp [zsmul_eq_mul, mul_assoc]

/-- **The skew characters as coefficients**, for a partition `μ` in a finite alphabet: for a list
`a` of positive integers, `s_μ · ∏ i, p_(a i) = ∑_λ χ^(λ / μ)(a) · s_λ`, the sum running over the
partitions `λ` of `m = n + ∑ i, a i`. -/
theorem schurPoly_mul_prod_psum {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] {n m : ℕ}
    (μ : n.Partition) {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (hm : n + a.sum = m) :
    schurPoly σ R μ * (a.map (psum σ R)).prod =
      ∑ lam : m.Partition,
        skewCharacter (ofPartition μ) (ofPartition lam) a • schurPoly σ R lam := by
  have h := congrArg (rename (Fintype.equivFin σ).symm)
    (diagramSchurPoly_mul_prod_psum (R := R) (N := Fintype.card σ) (ofPartition μ) ha
      ((congrArg (· + a.sum) (card_ofPartition μ)).trans hm))
  simpa [map_list_prod, Function.comp_def, rename_psum, ← schurPoly_eq_rename, map_sum,
    map_zsmul] using h

end TauCeti
