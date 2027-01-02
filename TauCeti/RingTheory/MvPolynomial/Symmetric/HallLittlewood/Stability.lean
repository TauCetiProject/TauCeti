/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.RingTheory.MvPolynomial.Symmetric.HallLittlewood
import TauCeti.Combinatorics.Young.Partitions

/-!
# Stability of the Hall–Littlewood polynomials

Setting the last variable to zero turns the Hall–Littlewood polynomial of the weight `(λ, 0)` in
`N + 1` variables into the one of `λ` in `N` variables, over every commutative ring and for every
`t`. If all the entries of the weight are positive, the polynomial is a multiple of the product of
the variables and becomes zero. So the Hall–Littlewood polynomials `P_μ` of a partition `μ` in
different numbers of variables are compatible, with the convention that `P_μ = 0` in fewer variables
than `μ` has parts, like its monomial symmetric polynomials (`TauCeti.aeval_snoc_zero_msymm`) and
Schur polynomials (`TauCeti.aeval_snoc_zero_schurPoly`). The convention is not built into
`TauCeti.hallLittlewood`: the weight `i ↦ μᵢ` in `N` variables only records the `N` largest parts of
`μ`, and its polynomial is not zero in general if `μ` has more parts.

## Main results

* `TauCeti.aeval_snoc_zero_hallLittlewood`: the restriction of the polynomial of `(λ, 0)`.
* `TauCeti.aeval_snoc_zero_hallLittlewood_of_forall_ne_zero`: the restriction is `0` if no entry of
  the weight is zero.
* `TauCeti.aeval_snoc_zero_hallLittlewood_rowLen`: the restriction for a partition.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter III, §2, (2.5).
-/

public section

open Finset MvPolynomial YoungDiagram

namespace TauCeti

variable {R : Type*} [CommRing R] {N : ℕ}

/-- **Stability of the Hall–Littlewood polynomials**: setting the last of `N + 1` variables to `0`
turns `P_{(λ, 0)}(x; t)` into `P_λ(x; t)` in `N` variables. The weight `λ` need not be decreasing.

Not a `simp` lemma, for the reason recorded at `TauCeti.aeval_snoc_zero_diagramSchurPoly`. -/
theorem aeval_snoc_zero_hallLittlewood (t : R) (lam : Fin N → ℕ) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0)
        (hallLittlewood t (Fin.snoc lam 0 : Fin (N + 1) → ℕ)) = hallLittlewood t lam := by
  -- Each `xᵢ` with `i < N` divides the numerator: it occurs in `x^λ` or in the factor of `(i, N)`.
  have hdvd : (∏ i : Fin N, X i.castSucc : MvPolynomial (Fin (N + 1)) R) ∣
      hallLittlewoodNumerator t (Fin.snoc lam 0 : Fin (N + 1) → ℕ) := by
    rw [hallLittlewoodNumerator_snoc, hallLittlewoodNumerator_def, map_mul, map_prod, pow_zero,
      mul_one, mul_right_comm, ← prod_mul_distrib]
    refine Dvd.dvd.mul_right (prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_) _
    split_ifs with hi
    · exact dvd_mul_left _ _
    · rw [map_pow, rename_X]
      exact Dvd.dvd.mul_right (dvd_pow_self _ hi) _
  obtain ⟨p, hp⟩ := hdvd
  have hpN : aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) p =
      hallLittlewoodNumerator t lam := by
    refine (isRegular_prod_X univ).left ?_
    have h := congrArg (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0)) hp
    rw [hallLittlewoodNumerator_snoc] at h
    simpa [aeval_rename, Function.comp_def, aeval_X_left_apply, apply_ite, mul_comm] using h.symm
  rw [hallLittlewood_eq_symmetrizer, hp, aeval_snoc_zero_symmetrizer_prod_X_castSucc_mul, hpN,
    hallLittlewood_eq_symmetrizer]

/-- If every entry of the weight `λ` is nonzero, then setting the last variable to `0` turns
`P_λ(x; t)` into `0`. -/
theorem aeval_snoc_zero_hallLittlewood_of_forall_ne_zero (t : R) {lam : Fin (N + 1) → ℕ}
    (hlam : ∀ i, lam i ≠ 0) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) (hallLittlewood t lam) = 0 := by
  have h := hallLittlewood_add_const t (fun i ↦ lam i - 1) 1
  simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (hlam _))] at h
  rw [h]
  simp [Fin.prod_univ_castSucc]

/-- **Stability of the Hall–Littlewood polynomials of a partition**: setting the last of `N + 1`
variables to `0` turns the Hall–Littlewood polynomial of the weight of the `N + 1` largest parts of
`μ`, completed by zeros, into the one of `μ` in `N` variables if `μ` has at most `N` parts, and into
`0` otherwise. If `μ` has more than `N + 1` parts, the weight on the left omits some of them. -/
theorem aeval_snoc_zero_hallLittlewood_rowLen {n : ℕ} (t : R) (μ : n.Partition) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0)
        (hallLittlewood t fun i : Fin (N + 1) ↦ (ofPartition μ).rowLen i) =
      if μ.parts.card ≤ N then hallLittlewood t fun i : Fin N ↦ (ofPartition μ).rowLen i
      else 0 := by
  split_ifs with hμ
  · rw [← aeval_snoc_zero_hallLittlewood t fun i : Fin N ↦ (ofPartition μ).rowLen i]
    congr 2
    funext i
    induction i using Fin.lastCases with
    | last => simpa using rowLen_eq_zero_iff.2 ((colLen_zero_ofPartition μ).trans_le hμ)
    | cast i => simp
  · refine aeval_snoc_zero_hallLittlewood_of_forall_ne_zero t fun i ↦ ?_
    exact (rowLen_ofPartition_pos_iff.2 (by omega)).ne'

end TauCeti
