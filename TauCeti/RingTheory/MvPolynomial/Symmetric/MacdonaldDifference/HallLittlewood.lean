/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.HallLittlewood
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Eigenvalue
import TauCeti.Algebra.BigOperators.Fin.SplitAt
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Data.Fintype.Fin
import TauCeti.RingTheory.MvPolynomial.Symmetric.HallLittlewood.Stability

/-!
# Hall–Littlewood polynomials are eigenfunctions of Macdonald's operator at `q = 0`

At `q = 0`, Macdonald's first difference operator in `N` variables sets one variable to zero at a
time:

`D_N^1 f = ∑ᵢ ∏_{j ≠ i} (t xᵢ - xⱼ) / (xᵢ - xⱼ) · f|_{xᵢ = 0}`.

We prove that the Hall–Littlewood polynomial `P_λ(x; t)` of a decreasing weight `λ` with `m` zero
entries is an eigenfunction,

`D_N^1 P_λ = (1 + t + ⋯ + t^{m-1}) P_λ`.

For a partition with `ℓ ≤ N` parts, `m = N - ℓ` and the eigenvalue is the value at `q = 0` of the
eigenvalue `∑ᵢ q^{λᵢ} t^{N-1-i}` of `D_N^1` on the Macdonald polynomial `P_λ(x; q, t)`
(`TauCeti.Macdonald.eigenvalue`). At `q = 0` these eigenvalues only depend on the number of parts,
so that, unlike for generic `q`, the equation does not characterize `P_λ(x; t)` among the monic
dominance-triangular polynomials. It only determines the coefficients of the `m_μ` for which `μ`
has more parts than `λ` from the other ones, provided `t ≠ 0` and no `1 + t + ⋯ + t^{k-1}` with
`1 ≤ k ≤ N` vanishes.

## Main results

* `TauCeti.Macdonald.difference_one_q_zero_eq_algebraMap_symmetrizer`: for a symmetric polynomial
  `f` in `N + 1` variables, `D_{N+1}^1 f` at `q = 0` as the symmetrizer
  (`TauCeti.symmetrizer`) of a polynomial, given such an expression of `f|_{x_N = 0}`.
* `TauCeti.Macdonald.difference_one_q_zero_hallLittlewood`: the eigenvector equation of `P_λ(x; t)`,
  and `TauCeti.Macdonald.difference_one_q_zero_hallLittlewood_rowLen` for a partition.

## Proof

The symmetrizer in `N + 1` variables is a sum over the `(N + 1)!` permutations of the variables. It
can be computed by first symmetrizing in the first `N` variables, and then summing over the variable
`xᵢ` that takes the last place. If `f|_{x_N = 0}` is the symmetrizer of `p`, the outer sum for
`p ∏_{i < N} (xᵢ - t x_N)` is `D_{N+1}^1 f`. Let `λ = (μ, 0)`. By stability,
`P_λ|_{x_N = 0} = P_μ` is the symmetrizer of the numerator of `P_μ`, and the symmetrizer of this
numerator times `∏_{i < N} (xᵢ - t x_N)` is `(1 + t + ⋯ + t^{m-1}) P_λ`
(`TauCeti.symmetrizer_rename_castSucc_hallLittlewoodNumerator_mul`).

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter III, §2, for the polynomials `P_λ(x; t)`, and Chapter VI, §3, pp. 315–317, for the
  operator and §4, (4.14), p. 324, for the specializations of `P_λ(x; q, t)`.

The statements follow `TauCeti.Macdonald.difference_q_q_schurPoly` and
`TauCeti.Macdonald.difference_t_one_msymm`, the cases `t = q` and `t = 1`.
-/

public section

open MvPolynomial Finset YoungDiagram Equiv

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] {N : ℕ}

/-- Rescaling the last variable of the descending staircase alternant in `N + 1` variables by `t`
gives the one in the first `N` variables times `∏_{i < N} (xᵢ - t x_N)`. -/
private theorem rescale_last_alternant_rev (t : R) :
    rescale (fun k ↦ if k = Fin.last N then t else 1)
        (TauCeti.alternant (Fin (N + 1)) R fun i ↦ (Fin.rev i).val) =
      rename Fin.castSucc (TauCeti.alternant (Fin N) R fun i ↦ (Fin.rev i).val) *
        ∏ i : Fin N, (X i.castSucc - C t * X (Fin.last N)) := by
  simp only [alternant_rev_fin_val_eq_vandermonde, Fin.prod_univ_castSucc, Fin.prod_Ioi_castSucc,
    ← Fin.top_eq_last, Ioi_top, prod_empty]
  simp [Fin.top_eq_last, prod_mul_distrib, mul_comm]

variable [IsDomain R]

/-- **Macdonald's first operator at `q = 0` through the symmetrizer.** Let `f` be a symmetric
polynomial in `N + 1` variables that becomes the symmetrizer of `p` when its last variable is set to
`0`. Then `D_{N+1}^1 f`, with parameters `0` and `t`, is the symmetrizer in `N + 1` variables of
`p ∏_{i < N} (xᵢ - t x_N)`. -/
theorem difference_one_q_zero_eq_algebraMap_symmetrizer (t : R) {f : MvPolynomial (Fin (N + 1)) R}
    (hf : f.IsSymmetric) {p : MvPolynomial (Fin N) R}
    (hp : aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) f = symmetrizer N R p) :
    difference 0 t 1 f = algebraMap (MvPolynomial (Fin (N + 1)) R) _
      (symmetrizer (N + 1) R
        (rename Fin.castSucc p * ∏ i : Fin N, (X i.castSucc - C t * X (Fin.last N)))) := by
  set a := TauCeti.alternant (Fin (N + 1)) R fun i ↦ (Fin.rev i).val with ha
  have ha0 : algebraMap _ (FractionRing (MvPolynomial (Fin (N + 1)) R)) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 isRegular_alternant_rev_fin_val.ne_zero
  have hfix (π : Perm (Fin N)) : rename (Perm.snocFin (Fin.last N) π)
      (∏ i : Fin N, (X i.castSucc - C t * X (Fin.last N)) : MvPolynomial (Fin (N + 1)) R) =
        ∏ i : Fin N, (X i.castSucc - C t * X (Fin.last N)) := by
    simpa using Equiv.prod_comp π fun i ↦
      (X i.castSucc - C t * X (Fin.last N) : MvPolynomial (Fin (N + 1)) R)
  -- Rescaling the variable `X j` is rescaling the last one, up to a permutation of the variables.
  have hmove (j : Fin (N + 1)) (u : R) (g : MvPolynomial (Fin (N + 1)) R) :
      rename (Perm.snocFin j 1) (rescale (fun k ↦ if k = Fin.last N then u else 1) g) =
        rescale (fun k ↦ if k = j then u else 1) (rename (Perm.snocFin j 1) g) := by
    have hc : (fun k ↦ if k = Fin.last N then u else 1) =
        (fun k ↦ if k = j then u else 1) ∘ Perm.snocFin j (1 : Perm (Fin N)) := by
      ext k
      induction k using Fin.lastCases <;> simp [Fin.succAbove_ne]
    rw [rescale_rename, hc]
  have hR : antisymmetrization (Fin (N + 1)) R
      (rename Fin.castSucc p * ∏ i : Fin N, (X i.castSucc - C t * X (Fin.last N))) =
        ∑ j, rescale (fun k ↦ if k = j then t else 1) a *
          rescale (fun k ↦ if k = j then 0 else 1) f := by
    rw [antisymmetrization_rename_castSucc_mul p hfix]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← alternant_mul_symmetrizer p, ← hp, map_mul (rename Fin.castSucc),
      rename_castSucc_aeval_snoc_zero, mul_right_comm, ← rescale_last_alternant_rev, ← ha]
    have hsign : rename (Perm.snocFin j 1) a = ((-1) ^ (j.val + N) : ℤˣ) • a := by
      simp [ha, rename_alternant, Perm.sign_snocFin]
    simp only [map_mul, hmove, hf (Perm.snocFin j 1), hsign, Units.smul_def, map_zsmul,
      smul_mul_assoc, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  have hL : algebraMap _ _ a * difference 0 t 1 f = algebraMap _ _
      (∑ j, rescale (fun k ↦ if k = j then t else 1) a *
        rescale (fun k ↦ if k = j then 0 else 1) f) := by
    have h := algebraMap_alternant_mul_difference 0 t 1 f
    simp only [sum_powersetCard_one, mem_singleton] at h
    simp only [ha, alternant_rev_fin_val_eq_sign_smul, Units.smul_def, map_zsmul, smul_mul_assoc,
      h, ← smul_sum]
  exact mul_left_cancel₀ ha0 (by rw [hL, ← map_mul, alternant_mul_symmetrizer, hR])

/-- **Hall–Littlewood polynomials are eigenfunctions of Macdonald's operator at `q = 0`**: for a
decreasing weight `λ` with `m` zero entries, the operator `D_N^1` with parameters `0` and `t`
multiplies `P_λ(x; t)` by `1 + t + ⋯ + t^{m-1}`, which is `0` for `m = 0`. -/
theorem difference_one_q_zero_hallLittlewood (t : R) {lam : Fin N → ℕ} (hlam : Antitone lam) :
    difference 0 t 1 (hallLittlewood t lam) =
      algebraMap R _ (∑ k ∈ range #{i | lam i = 0}, t ^ k) *
        algebraMap (MvPolynomial (Fin N) R) _ (hallLittlewood t lam) := by
  obtain _ | N := N
  · simp [difference_eq_zero_of_lt]
  by_cases h0 : ∀ i, lam i ≠ 0
  · -- Setting the last variable to `0` gives `0`, the symmetrizer of `0`.
    rw [difference_one_q_zero_eq_algebraMap_symmetrizer t (hallLittlewood_isSymmetric t _) (p := 0)
      ((aeval_snoc_zero_hallLittlewood_of_forall_ne_zero t h0).trans (map_zero _).symm)]
    simp [h0]
  · obtain ⟨i, hi⟩ := not_forall_not.1 h0
    obtain ⟨μ, rfl⟩ : ∃ μ : Fin N → ℕ, lam = Fin.snoc μ 0 := by
      have hlast : lam (Fin.last N) = 0 := Nat.le_zero.1 (hi ▸ hlam i.le_last)
      exact ⟨Fin.init lam, by rw [← hlast, Fin.snoc_init_self]⟩
    have hμ : Antitone μ := fun i j hij ↦ by simpa using hlam (Fin.castSucc_le_castSucc_iff.2 hij)
    have hcard : #{i | (Fin.snoc μ 0 : Fin (N + 1) → ℕ) i = 0} = #{i | μ i = 0} + 1 := by
      simp [Fin.card_filter_univ_castSucc]
    have key := symmetrizer_rename_castSucc_hallLittlewoodNumerator_mul t hμ fun i ↦ Nat.zero_le _
    rw [pow_zero, mul_one] at key
    rw [difference_one_q_zero_eq_algebraMap_symmetrizer t (hallLittlewood_isSymmetric t _)
      ((aeval_snoc_zero_hallLittlewood t μ).trans (hallLittlewood_eq_symmetrizer t μ)), key, hcard,
      smul_eq_C_mul, map_mul, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]

/-- **The Hall–Littlewood polynomial of a partition is an eigenfunction at `q = 0`**: the operator
`D_N^1` with parameters `0` and `t` multiplies the Hall–Littlewood polynomial of `μ` in `N`
variables by `eigenvalue 0 t N 1 μ`. If `μ` has more than `N` parts, this is a statement about the
weight of its `N` largest parts, and the eigenvalue is `0`. -/
theorem difference_one_q_zero_hallLittlewood_rowLen {n : ℕ} (t : R) (μ : n.Partition) :
    difference 0 t 1 (hallLittlewood t fun i : Fin N ↦ (ofPartition μ).rowLen i) =
      algebraMap R _ (eigenvalue 0 t N 1 μ) * algebraMap (MvPolynomial (Fin N) R) _
        (hallLittlewood t fun i : Fin N ↦ (ofPartition μ).rowLen i) := by
  have hcard : #{i : Fin N | (ofPartition μ).rowLen i = 0} = N - μ.parts.card := by
    rw [← Fin.card_filter_le_val]
    exact congrArg card (filter_congr fun i _ ↦ by
      rw [← not_lt, ← rowLen_ofPartition_pos_iff, Nat.pos_iff_ne_zero, not_not])
  rw [difference_one_q_zero_hallLittlewood t fun i j hij ↦ rowLen_anti _ _ _ hij, hcard,
    eigenvalue_one_q_zero]

end TauCeti.Macdonald
