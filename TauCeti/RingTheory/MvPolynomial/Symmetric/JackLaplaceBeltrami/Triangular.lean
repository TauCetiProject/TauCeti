/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Combinatorics.Young.Partitions.JackContentSum
public import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

/-!
# The Laplace–Beltrami operator is triangular on monomial symmetric polynomials

Stanley's operator `D(α)` (`TauCeti.Jack.laplaceBeltrami`) acts on the monomial symmetric
polynomial `m_λ` of a partition `λ` with at most `N` parts, in `N` variables, by

`D(α) m_λ = (α n(λ') - n(λ) + (N - 1) |λ|) m_λ + ∑_{μ ◁ λ} c_{λμ} m_μ`,

a combination of `m_λ` and of the `m_μ` with `μ` dominated by `λ`, where `n(λ) = ∑ᵢ i λᵢ` (rows
numbered from `0`) and `n(λ') = ∑ᵢ (λᵢ choose 2)`
(`TauCeti.Jack.exists_sum_smul_msymm_eq_laplaceBeltrami_msymm`). The part `α n(λ') - n(λ)` of the
diagonal coefficient is the `α`-content sum `YoungDiagram.jackContentSum` of the diagram of `λ`.
When `λ` has more than `N` parts, `m_λ = 0` in `N` variables, so its coefficient in an expansion of
`D(α) m_λ` is not determined.

This triangularity is the starting point for constructing the Jack polynomials as eigenfunctions
of `D(α)`. The diagonal coefficients of two partitions `λ` and `μ` of the same size, `λ` strictly
dominating `μ`, differ by `a α + b` with positive integers `a` and `b`
(`Nat.Partition.StrictlyDominates.exists_jackContentSum_eq_add`), so they are distinct whenever no
such `a α + b` vanishes.

On a monomial `xᵃ`, `D(α)` gives the multiple `α (∑ᵢ (aᵢ choose 2)) xᵃ` of `xᵃ` (which can
vanish) plus the divided differences `Δᵢⱼ (aᵢ x^(a + eᵢ))` for `i < j`
(`TauCeti.Jack.laplaceBeltrami_monomial`). Each monomial `xᵉ` of such a divided difference moves
the pair of exponents `(aᵢ, aⱼ)` to a pair `(eᵢ, eⱼ)` with the same sum and a minimum at least as
large (`TauCeti.coeff_demazure_monomial`), which can only lower the partition of the exponents in
the dominance order (`TauCeti.weightPartition_dominates_of_min_le`). For `λ` with at most `N`
parts, the coefficient of `D(α) m_λ` at the decreasing monomial `x^λ` comes from `x^λ` alone:
another monomial of `m_λ` would have to exchange two exponents
(`TauCeti.sym2_eq_of_weightPartition_eq`) in a way the divided differences do not produce. This
gives the diagonal coefficient.

## Main results

* `TauCeti.Jack.dominates_weightPartition_of_coeff_laplaceBeltrami_msymm_ne_zero`: over any
  finite linearly ordered alphabet, every monomial occurring in `D(α) m_λ` has exponents forming
  a partition dominated by `λ`.
* `TauCeti.Jack.coeff_rowLenWeight_laplaceBeltrami_msymm`: for `λ` with at most `N` parts, the
  coefficient of `D(α) m_λ` in `N` variables at the decreasing monomial `x^λ`.
* `TauCeti.Jack.exists_sum_smul_msymm_eq_laplaceBeltrami_msymm`: the expansion of `D(α) m_λ` in
  `N` variables in the `m_μ`, with its diagonal coefficient.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, Example 3, pp. 319–320: the triangularity of `D(α)` on the `m_λ`.
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77
  (1989), 76–115, §3, Theorem 3.1, p. 84, for the operator `D(α)` and its eigenvalue
  `α n(λ') - n(λ) + (N - 1) |λ|`.
-/

public section

open MvPolynomial Finset YoungDiagram

namespace TauCeti.Jack

variable {R σ : Type*} [CommRing R] {n : ℕ} [Fintype σ] [LinearOrder σ] [LocallyFiniteOrderTop σ]

/-- **`D(α)` is triangular on the monomial symmetric polynomials.** Every monomial `xᵉ` occurring
in `D(α) m_λ` has exponents forming a partition dominated by `λ`. -/
theorem dominates_weightPartition_of_coeff_laplaceBeltrami_msymm_ne_zero (α : R)
    (lam : n.Partition) {e : σ →₀ ℕ} (he : e.degree = n)
    (h : (laplaceBeltrami α (msymm σ R lam)).coeff e ≠ 0) :
    lam.Dominates (weightPartition e he) := by
  rw [as_sum (msymm σ R lam), map_sum, coeff_sum] at h
  obtain ⟨a, ha, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  -- The exponents of a monomial of `m_λ` form the partition `λ`.
  have hdeg := degree_eq_of_mem_support_msymm R lam ha
  obtain rfl : weightPartition a hdeg = lam := weightPartition_eq_of_mem_support_msymm R lam ha
  -- `xᵉ` is `xᵃ`, or moves one pair of exponents of `a` closer together.
  rw [coeff_laplaceBeltrami_monomial] at hne
  by_cases hae : e = a
  · subst hae
    exact Nat.Partition.dominates_refl _
  rw [ite_eq_right hae, zero_add] at hne
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨j, hj, hij⟩ := exists_ne_zero_of_sum_ne_zero hi
  split_ifs at hij with h₁ h₂ h₃
  · exact weightPartition_dominates_of_min_le hdeg he (mem_Ioi.1 hj).ne h₁.1 (by omega)
  · exact weightPartition_dominates_of_min_le hdeg he (mem_Ioi.1 hj).ne h₁.1 (by omega)
  all_goals exact absurd rfl hij

/-- **The diagonal coefficient of `D(α)` on the monomial symmetric polynomials.** For a partition
`λ` with at most `N` parts, the coefficient of `D(α) m_λ` in `N` variables at the decreasing
monomial `x^λ = x₀^{λ₀} x₁^{λ₁} ⋯` is `α n(λ') - n(λ) + (N - 1) |λ|`, where
`α n(λ') - n(λ)` is the `α`-content sum `YoungDiagram.jackContentSum` of `λ`. -/
theorem coeff_rowLenWeight_laplaceBeltrami_msymm {N : ℕ} (α : R) (lam : n.Partition)
    (hlam : lam.parts.card ≤ N) :
    (laplaceBeltrami α (msymm (Fin N) R lam)).coeff (rowLenWeight N (ofPartition lam)) =
      (ofPartition lam).jackContentSum α + (N - 1) * n := by
  set b := rowLenWeight N (ofPartition lam)
  have hb : b.degree = n := degree_rowLenWeight_ofPartition lam hlam
  have hanti {i j : Fin N} (hij : j ∈ Ioi i) : b j ≤ b i := by
    simpa [b] using (ofPartition lam).rowLen_anti i j (mem_Ioi.1 hij).le
  have hcoeff : (msymm (Fin N) R lam).coeff b = 1 := by
    rw [coeff_msymm R lam hb, ite_eq_left (weightPartition_rowLenWeight lam hlam hb)]
  rw [as_sum (msymm (Fin N) R lam), map_sum, coeff_sum,
    sum_eq_single b (fun a ha hab ↦ ?_) fun hb ↦ by rw [notMem_support_iff.1 hb]; simp,
    hcoeff, coeff_laplaceBeltrami_monomial, ite_eq_left rfl, mul_one]
  · -- Each pair `i < j` contributes `bᵢ`, because `bⱼ ≤ bᵢ`; row `i` has `N - 1 - i` such pairs.
    have hn : ∑ i : Fin N, ((N : R) - 1) * (ofPartition lam).rowLen i = (N - 1) * n := by
      rw [← mul_sum, ← Nat.cast_sum, sum_fin_rowLen_ofPartition hlam]
    rw [jackContentSum_eq_sum_fin _ α ((colLen_zero_ofPartition lam).trans_le hlam), ← hn,
      sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    congr 1
    · simp only [b, rowLenWeight_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_congr rfl fun j hj ↦ by rw [ite_eq_left ⟨fun _ _ _ ↦ rfl, rfl⟩,
      ite_eq_left ⟨hanti hj, le_rfl⟩, one_mul], sum_const, Fin.card_Ioi, nsmul_eq_mul,
      rowLenWeight_apply, ← sub_mul, Nat.cast_sub (Nat.le_sub_one_of_lt i.isLt),
      Nat.cast_pred i.pos]
  · -- A different monomial `xᵃ` of `m_λ` would have `(aᵢ, aⱼ) = (bⱼ, bᵢ)` with `bⱼ < bᵢ`, and then
    -- neither range of exponents in the divided difference contains `bᵢ`.
    have hdeg := degree_eq_of_mem_support_msymm R lam ha
    have hw : weightPartition a hdeg = weightPartition b hb := by
      rw [weightPartition_rowLenWeight lam hlam hb]
      exact weightPartition_eq_of_mem_support_msymm R lam ha
    rw [coeff_laplaceBeltrami_monomial, ite_eq_right (Ne.symm hab), zero_add]
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j hj ↦ ?_
    split_ifs with h₁ h₂ h₃ <;> try rfl
    all_goals
      exfalso
      have hne : ¬ (b i = a i ∧ b j = a j) := fun ⟨hbi, hbj⟩ ↦ hab <| Finsupp.ext fun l ↦ by
        by_cases hli : l = i
        · rw [hli, hbi]
        by_cases hlj : l = j
        · rw [hlj, hbj]
        · rw [h₁.1 l hli hlj]
      have := Sym2.eq_iff.1 (sym2_eq_of_weightPartition_eq hdeg hb hw (mem_Ioi.1 hj).ne h₁.1)
      have := hanti hj
      omega

/-- **The Laplace–Beltrami operator is triangular on the monomial symmetric polynomials.** In `N`
variables, `D(α) m_λ = ∑_μ c_μ m_μ` with coefficients `c_μ ∈ R` that vanish unless `λ` dominates
`μ`, and diagonal coefficient `c_λ = α n(λ') - n(λ) + (N - 1) |λ|`, where `α n(λ') - n(λ)` is the
`α`-content sum `YoungDiagram.jackContentSum` of `λ`. -/
theorem exists_sum_smul_msymm_eq_laplaceBeltrami_msymm {N : ℕ} (α : R) (lam : n.Partition) :
    ∃ c : n.Partition → R, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      c lam = (ofPartition lam).jackContentSum α + (N - 1) * n ∧
      ∑ μ, c μ • msymm (Fin N) R μ = laplaceBeltrami α (msymm (Fin N) R lam) := by
  classical
  by_cases hlam : lam.parts.card ≤ N
  swap
  · -- With more parts than variables, `m_λ = 0`.
    refine ⟨Pi.single lam _, fun μ hμ ↦ ?_, Pi.single_eq_same _ _, ?_⟩
    · exact (by_contra fun h ↦ hμ (Pi.single_eq_of_ne h _) : μ = lam) ▸ lam.dominates_refl
    · simp [Pi.single_apply, msymm_eq_zero_of_card_lt (σ := Fin N) R lam (by simpa using hlam)]
  refine ⟨fun μ ↦ if μ.parts.card ≤ N then
      (laplaceBeltrami α (msymm (Fin N) R lam)).coeff (rowLenWeight N (ofPartition μ)) else 0,
    fun μ hμ ↦ ?_, ?_, ?_⟩
  · beta_reduce at hμ
    by_cases hμN : μ.parts.card ≤ N
    · rw [ite_eq_left hμN] at hμ
      have hd := degree_rowLenWeight_ofPartition μ hμN
      simpa [weightPartition_rowLenWeight μ hμN hd] using
        dominates_weightPartition_of_coeff_laplaceBeltrami_msymm_ne_zero α lam hd hμ
    · exact absurd (ite_eq_right hμN) hμ
  · beta_reduce
    rw [ite_eq_left hlam, coeff_rowLenWeight_laplaceBeltrami_msymm α lam hlam]
  · -- `D(α) m_λ` is symmetric, so its coefficient at `xᵈ` is its coefficient at the decreasing
    -- rearrangement of `d`.
    refine (eq_sum_smul_msymm_of_coeff (laplaceBeltrami_isHomogeneous α (isHomogeneous_msymm R lam))
      _ fun d hd ↦ ?_).symm
    have hcard : (weightPartition d hd).parts.card ≤ N := by
      simpa using card_parts_weightPartition_le d hd
    have hd' := degree_rowLenWeight_ofPartition _ hcard
    have hS := laplaceBeltrami_isSymmetric α (msymm_isSymmetric (Fin N) R lam)
    rw [ite_eq_left hcard, coeff_eq_coeff_partWeight hS hd, coeff_eq_coeff_partWeight hS hd',
      weightPartition_rowLenWeight _ hcard hd']

end TauCeti.Jack
