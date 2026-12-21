/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.AlternantQuotient

/-!
# Macdonald's difference operators are triangular on monomial symmetric polynomials

Let `R` be a commutative domain and `q t : R`. Macdonald's difference operator `D_N^r` acts on the
monomial symmetric polynomial `m_λ` of a partition `λ` in `N` variables by

`D_N^r m_λ = ∑_{μ ⊴ λ} c_{λμ} m_μ`,

a combination of the `m_μ` with `μ` dominated by `λ`, with coefficients `c_{λμ}` in `R` itself and
diagonal coefficient `c_{λλ} = e_r(q^{λ₀} t^{N-1}, q^{λ₁} t^{N-2}, …, q^{λ_{N-1}})`
(`TauCeti.Macdonald.exists_algebraMap_sum_smul_msymm_eq_difference_msymm`).

The proof starts from the alternant form
`a_δ · D_N^r m_λ = ∑_α e_r(t^j q^{α_j} : j < N) a_{δ + α}`
(`TauCeti.Macdonald.algebraMap_alternant_mul_difference_sum_monomial`), the sum running over the
exponent vectors `α` of the monomials of `m_λ`, which are the rearrangements of the parts of `λ`.
Each quotient `a_{δ + α} / a_δ` is dominance-triangular in the `m_μ`, with diagonal coefficient `1`
for the one `α` listing the parts of `λ` in decreasing order from the last variable and `0` for
the others (`TauCeti.exists_alternant_val_add_eq_sum_zsmul_msymm_mul`).

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, pp. 315–317: the triangularity of `D_N^r` on the `m_λ` and its diagonal
  coefficients, which follow the alternant form (3.4)–(3.5).
-/

public section

open MvPolynomial Finset YoungDiagram

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] [IsDomain R] {n N : ℕ}

omit [IsDomain R] in
/-- Reversing the variables in the family `(t^j q^{d_j})_j` for `d_j = λ_{N - 1 - j}`. -/
private theorem map_univ_pow_mul_pow_rev (q t : R) {d : Fin N → ℕ} {lam : n.Partition}
    (hd : ∀ j, d j = (ofPartition lam).rowLen (Fin.rev j)) :
    (univ : Finset (Fin N)).val.map (fun j : Fin N ↦ t ^ (j : ℕ) * q ^ d j) =
      (univ : Finset (Fin N)).val.map fun i : Fin N ↦
        q ^ (ofPartition lam).rowLen i * t ^ (N - 1 - (i : ℕ)) := by
  conv_lhs => rw [← map_univ_equiv Fin.revPerm, map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, Equiv.toEmbedding_apply, Fin.revPerm_apply, hd, Fin.rev_rev]
  simp [mul_comm, Fin.val_rev, Nat.sub_sub, add_comm]

/-- **Macdonald's difference operators are triangular on the monomial symmetric polynomials.**
For a partition `λ`, `D_N^r m_λ = ∑_μ c_μ m_μ` with coefficients `c_μ ∈ R` that vanish unless `λ`
dominates `μ`, and diagonal coefficient `c_λ = e_r(q^{λ_i} t^{N - 1 - i} : i < N)`, where `λ_i` is
the `i`-th largest part of `λ` (zero for `i` beyond the number of parts). -/
theorem exists_algebraMap_sum_smul_msymm_eq_difference_msymm (q t : R) (r : ℕ)
    (lam : n.Partition) :
    ∃ c : n.Partition → R, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      c lam = ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
        q ^ (ofPartition lam).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm r ∧
      algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
        (∑ μ, c μ • msymm (Fin N) R μ) = difference q t r (msymm (Fin N) R lam) := by
  classical
  by_cases hlam : lam.parts.card ≤ N
  swap
  · -- With more parts than variables, `m_λ = 0`.
    refine ⟨Pi.single lam _, fun μ hμ ↦ ?_, Pi.single_eq_same _ _, ?_⟩
    · exact (by_contra fun h ↦ hμ (Pi.single_eq_of_ne h _) : μ = lam) ▸ lam.dominates_refl
    · simp [Pi.single_apply, difference_apply_zero,
        msymm_eq_zero_of_card_lt (σ := Fin N) R lam (by simpa using hlam)]
  set f := msymm (Fin N) R lam
  -- The coefficient `e_r(t^j q^{d_j})` of `a_{δ + d}` in the alternant form.
  set E : (Fin N →₀ ℕ) → R := fun d ↦
    ((univ : Finset (Fin N)).val.map fun j : Fin N ↦ t ^ (j : ℕ) * q ^ d j).esymm r
  have key := algebraMap_alternant_mul_difference_sum_monomial q t r f.support (fun d ↦ d)
    f.coeff (by rw [← as_sum]; exact msymm_isSymmetric _ _ _)
  rw [← as_sum] at key
  -- Each `d` in the support of `m_λ` rearranges the parts of `λ`.
  have hquot (d : Fin N →₀ ℕ) (hd : d ∈ f.support) := by
    have hdeg : d.degree = n :=
      by_contra fun h ↦ mem_support_iff.1 hd (coeff_msymm_eq_zero_of_degree_ne R lam h)
    refine exists_alternant_val_add_eq_sum_zsmul_msymm_mul (R := R) hlam hdeg (by_contra fun h ↦ ?_)
    exact mem_support_iff.1 hd (by rw [coeff_msymm R lam hdeg, ite_eq_right h])
  choose! c hc hclam halt using hquot
  refine ⟨fun μ ↦ ∑ d ∈ f.support, f.coeff d * E d * c d μ, fun μ hμ ↦ ?_, ?_, ?_⟩
  · obtain ⟨d, hd, hne⟩ := exists_ne_zero_of_sum_ne_zero hμ
    exact hc d hd μ (by rintro h; simp [h] at hne)
  · -- Only the exponent `d₀ = λ ∘ rev`, with coefficient `1` in `m_λ`, contributes to `c_λ`.
    set d₀ := Finsupp.mapDomain Fin.revPerm (rowLenWeight N (ofPartition lam)) with hd₀def
    have hd₀ (j : Fin N) : d₀ j = (ofPartition lam).rowLen (Fin.rev j) := by
      rw [hd₀def, Finsupp.mapDomain_equiv_apply, Fin.revPerm_symm, Fin.revPerm_apply,
        rowLenWeight_apply]
    have hcoeff : f.coeff d₀ = 1 := coeff_msymm_mapDomain_rowLenWeight R lam hlam _
    have hmem : d₀ ∈ f.support := mem_support_iff.2 (hcoeff ▸ one_ne_zero)
    beta_reduce
    rw [sum_eq_single_of_mem d₀ hmem fun d hd hne ↦ ?_, hcoeff, hclam d₀ hmem,
      ite_eq_left (funext fun i ↦ by rw [hd₀, Fin.rev_rev])]
    · simp only [E, Int.cast_one, one_mul, mul_one, map_univ_pow_mul_pow_rev q t hd₀]
    · refine mul_eq_zero_of_right _ ?_
      rw [hclam d hd, ite_eq_right fun h ↦ hne (Finsupp.ext fun j ↦ ?_), Int.cast_zero]
      simpa [hd₀] using congrFun h (Fin.rev j)
  · -- Cancel `a_δ` from the alternant form, where each `a_{δ + d}` is `(∑_μ c_{dμ} m_μ) a_δ`.
    refine mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective
      (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R)))).2
      (alternant_ne_zero_of_injective Fin.val_injective)) ?_
    rw [key, ← map_mul]
    congr 1
    have hsum : ∑ μ, (∑ d ∈ f.support, f.coeff d * E d * (c d μ : R)) • msymm (Fin N) R μ =
        ∑ d ∈ f.support, (f.coeff d * E d) • ∑ μ, c d μ • msymm (Fin N) R μ := by
      simpa only [sum_smul, smul_sum, mul_smul, Int.cast_smul_eq_zsmul] using sum_comm
    rw [mul_comm, hsum, sum_mul]
    exact (sum_congr rfl fun d hd ↦ by rw [halt d hd, smul_mul_assoc]).symm

end TauCeti.Macdonald
