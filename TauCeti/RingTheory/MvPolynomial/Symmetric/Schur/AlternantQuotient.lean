/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BetaNumbers.Dominance
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial
import TauCeti.Combinatorics.Young.Kostka
import TauCeti.Data.Fin.StrictAnti
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Alternant quotients of rearranged partitions

Let `λ` be a partition with at most `N` parts, `d : Fin N → ℕ` a rearrangement of its parts and
`δ = (N - 1, …, 1, 0)` the staircase. The alternant `a_{d + δ}` is divisible by the Vandermonde
alternant `a_δ`, and the quotient is triangular in the monomial symmetric polynomials for the
dominance order:

`a_{d + δ} = (∑_{μ ⊴ λ} c_μ m_μ) · a_δ`,

with integer coefficients `c_μ`, where `c_λ = 1` if `d` lists the parts of `λ` in decreasing order
and `c_λ = 0` otherwise (`TauCeti.exists_alternant_eq_sum_zsmul_msymm_mul`). The same holds for
the increasing staircase `(0, 1, …, N - 1)` and the exponent vectors of the monomials of `m_λ`
(`TauCeti.exists_alternant_val_add_eq_sum_zsmul_msymm_mul`), the form in which the alternants
appear in Macdonald's difference operators. Summing over all monomials of `m_λ`, with any weights
`E(d)`, gives a dominance-triangular combination of the `m_μ` whose diagonal coefficient is the
weight of the decreasing arrangement (`TauCeti.exists_sum_smul_alternant_eq_sum_smul_msymm_mul`).

Indeed `a_{d + δ}` vanishes when two shifted exponents agree. Otherwise sorting them into
decreasing order gives the beta-numbers of a partition `ν`, which `λ` dominates
(`Nat.Partition.dominates_of_betaNumber_eq`), so that `a_{d + δ} = ± s_ν a_δ` by Jacobi's
bialternant formula `TauCeti.diagramSchurPoly_mul_alternant`. The Schur polynomial `s_ν` is
dominance-triangular in the `m_μ` through the Kostka numbers, and `ν = λ` happens only for the
decreasing rearrangement (`Nat.Partition.eq_rowLen_of_betaNumber_eq`).

This expansion is how Macdonald's difference operators, written in alternant form, are seen to be
triangular on the monomial symmetric polynomials.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, pp. 315–317, where these quotients make the difference operators
  triangular, and Chapter I, §3, for the Schur functions as quotients of alternants.
-/

public section

open MvPolynomial Finset YoungDiagram

namespace TauCeti

variable {R : Type*} [CommRing R] {n N : ℕ}

/-- **The quotient `a_{d + δ} / a_δ` is dominance-triangular.** Let `d : Fin N → ℕ` rearrange the
parts of a partition `λ` with at most `N` parts, `d ∘ e` being the decreasing one, and let
`δ = (N - 1, …, 0)`. Then `a_{d + δ} = (∑_μ c_μ m_μ) · a_δ` for integers `c_μ` that vanish unless
`λ` dominates `μ`, with `c_λ = 1` if `d` itself is decreasing and `c_λ = 0` otherwise. -/
theorem exists_alternant_eq_sum_zsmul_msymm_mul {lam : n.Partition} (hlam : lam.parts.card ≤ N)
    {d : Fin N → ℕ} {e : Equiv.Perm (Fin N)}
    (hd : d ∘ e = fun i : Fin N ↦ (ofPartition lam).rowLen i) :
    ∃ c : n.Partition → ℤ, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      c lam = (if d = (fun i : Fin N ↦ (ofPartition lam).rowLen i) then 1 else 0) ∧
      alternant (Fin N) R (fun j ↦ d j + (N - 1 - j)) =
        (∑ μ, c μ • msymm (Fin N) R μ) * alternant (Fin N) R (fun j ↦ N - 1 - j) := by
  set β : Fin N → ℕ := fun j ↦ d j + (N - 1 - j) with hβ
  -- For the decreasing rearrangement, the shifted exponents are the beta-numbers of `λ`.
  have hβlam (hdl : d = fun i : Fin N ↦ (ofPartition lam).rowLen i) :
      β = fun j : Fin N ↦ (ofPartition lam).betaNumber N j := by
    simp [hβ, hdl, betaNumber_def]
  by_cases hinj : Function.Injective β
  swap
  · refine ⟨0, by simp, ?_, by rw [alternant_eq_zero_of_not_injective hinj]; simp⟩
    rw [Pi.zero_apply, eq_comm, ite_eq_right_iff]
    exact fun hdl ↦ absurd ((hβlam hdl).symm ▸ (strictAnti_betaNumber _ N).injective) hinj
  -- Sort the shifted exponents into the beta-numbers of a partition `ν`.
  have hsum : ∑ j, d j = n := by
    rw [← Equiv.sum_comp e d, ← sum_fin_rowLen_ofPartition hlam]
    exact sum_congr rfl fun i _ ↦ congrFun hd i
  obtain ⟨ν, w, hνN, hβν⟩ := Nat.Partition.exists_betaNumber_eq_of_injective hsum hinj
  have hbeta : β ∘ w = fun j : Fin N ↦ (ofPartition ν).betaNumber N j :=
    funext fun j ↦ (hβν j).symm
  -- `a_{β ∘ w} = sign w • a_β`, and `a_{β ∘ w} = s_ν a_δ` by the bialternant formula.
  have halt := alternant_comp_perm (R := R) w β
  rw [hbeta, ← diagramSchurPoly_mul_alternant N _ ((colLen_zero_ofPartition ν).trans_le hνN),
    ← schurPoly_fin_toPartition N (card_ofPartition ν), toPartition_ofPartition,
    schurPoly_eq_sum_kostkaNumber_smul_msymm] at halt
  have hdom := Nat.Partition.dominates_of_betaNumber_eq hlam hνN hd hβν
  refine ⟨fun μ ↦ (Equiv.Perm.sign w : ℤ) * kostkaNumber ν μ, fun μ hμ ↦
    hdom.trans (dominates_of_kostkaNumber_ne_zero (by simpa using hμ)), ?_, ?_⟩
  · split_ifs with hdl
    · -- The decreasing rearrangement needs no sorting, and then `ν = λ`.
      have hw : w = 1 := StrictAnti.perm_eq (hbeta ▸ strictAnti_betaNumber _ N)
        (by simpa [hβlam hdl] using strictAnti_betaNumber (ofPartition lam) N)
      have hνlam : ν = lam := ofPartition_injective (eq_of_betaNumber_eq
        ((colLen_zero_ofPartition ν).trans_le hνN) ((colLen_zero_ofPartition lam).trans_le hlam)
          fun i hi ↦ by simp only [hβν ⟨i, hi⟩, hw, hdl, Equiv.Perm.one_apply, betaNumber_def])
      simp [hw, hνlam]
    · -- Otherwise `ν ≠ λ`, and the Kostka number `K_{νλ}` vanishes.
      refine mul_eq_zero_of_right _ (Nat.cast_eq_zero.2 (by_contra fun hK ↦ hdl ?_))
      have hνlam := (dominates_of_kostkaNumber_ne_zero hK).antisymm hdom
      exact Nat.Partition.eq_rowLen_of_betaNumber_eq hd (hνlam ▸ hβν)
  · rw [← smul_left_cancel_iff (Equiv.Perm.sign w), ← halt, ← smul_mul_assoc]
    congr 1
    simp only [smul_sum, Units.smul_def, smul_smul, ← mul_assoc, Int.units_coe_mul_self, one_mul,
      Nat.cast_smul_eq_nsmul]

/-- **The quotient `a_{δ + d} / a_δ` for the increasing staircase.** Let `d` be the exponent
vector of a monomial of `m_λ`, for a partition `λ` with at most `N` parts, and let
`δ = (0, 1, …, N - 1)`. Then `a_{δ + d} = (∑_μ c_μ m_μ) · a_δ` for integers `c_μ` that vanish
unless `λ` dominates `μ`, with `c_λ = 1` if `d` lists the parts of `λ` in decreasing order from
the last variable, that is `d_{N - 1 - i} = λ_i`, and `c_λ = 0` otherwise. -/
theorem exists_alternant_val_add_eq_sum_zsmul_msymm_mul {lam : n.Partition}
    (hlam : lam.parts.card ≤ N) {d : Fin N →₀ ℕ} (hdeg : d.degree = n)
    (hd : weightPartition d hdeg = lam) :
    ∃ c : n.Partition → ℤ, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      c lam = (if (fun i ↦ d (Fin.rev i)) = (fun i : Fin N ↦ (ofPartition lam).rowLen i) then 1
        else 0) ∧
      alternant (Fin N) R (fun j ↦ j + d j) =
        (∑ μ, c μ • msymm (Fin N) R μ) * alternant (Fin N) R (fun j ↦ j) := by
  -- The exponent vector `d` rearranges the parts of `λ`.
  obtain ⟨e₀, he₀⟩ := exists_perm_mapDomain_eq_of_weightPartition_eq hdeg
    (degree_rowLenWeight_ofPartition lam hlam)
    (hd.trans (weightPartition_rowLenWeight lam hlam _).symm)
  obtain ⟨c, hc, hclam, halt⟩ := exists_alternant_eq_sum_zsmul_msymm_mul (R := R) hlam
    (d := fun i ↦ d (Fin.rev i)) (e := e₀.symm.trans Fin.revPerm) (funext fun i ↦ by
      simp [← rowLenWeight_apply, ← he₀, Finsupp.mapDomain_equiv_apply])
  refine ⟨c, hc, hclam, ?_⟩
  -- Pass to the decreasing staircase by reversing the variables.
  have hβ : (fun j : Fin N ↦ (j : ℕ) + d j) ∘ Fin.revPerm =
      fun i ↦ d (Fin.rev i) + (N - 1 - (i : ℕ)) :=
    funext fun i ↦ by
      simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
      omega
  have hδ : (fun j : Fin N ↦ (j : ℕ)) ∘ Fin.revPerm = fun i : Fin N ↦ N - 1 - (i : ℕ) :=
    funext fun i ↦ by
      simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
      omega
  rw [← smul_left_cancel_iff (Equiv.Perm.sign (Fin.revPerm (n := N))), ← alternant_comp_perm,
    ← mul_smul_comm, ← alternant_comp_perm, hβ, hδ, halt]

/-- **Weighted sums of the quotients `a_{d + δ} / a_δ` over the monomials of `m_λ`.** Let
`δ = (N - 1, …, 0)` and let `E` be any function on exponent vectors. Then
`∑_d [x^d] m_λ · E(d) a_{d + δ} = (∑_μ c_μ m_μ) · a_δ`, summing over the exponent vectors `d` of
the monomials of `m_λ`, for coefficients `c_μ` that vanish unless `λ` dominates `μ`. The diagonal
coefficient `c_λ` is the value of `E` at the decreasing arrangement of the parts of `λ`. If `λ` has
more than `N` parts, then `m_λ = 0` and both sides vanish. -/
theorem exists_sum_smul_alternant_eq_sum_smul_msymm_mul (lam : n.Partition)
    (E : (Fin N →₀ ℕ) → R) :
    ∃ c : n.Partition → R, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      c lam = E (rowLenWeight N (ofPartition lam)) ∧
      ∑ d ∈ (msymm (Fin N) R lam).support, ((msymm (Fin N) R lam).coeff d * E d) •
          alternant (Fin N) R (fun j ↦ d j + (N - 1 - j)) =
        (∑ μ, c μ • msymm (Fin N) R μ) * alternant (Fin N) R (fun j ↦ N - 1 - j) := by
  classical
  -- Over the zero ring there is nothing to prove.
  cases subsingleton_or_nontrivial R
  · exact ⟨0, by simp, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  by_cases hlam : lam.parts.card ≤ N
  swap
  · have h0 : msymm (Fin N) R lam = 0 := msymm_eq_zero_of_card_lt R lam (by simpa using hlam)
    refine ⟨Pi.single lam _, fun μ hμ ↦ ?_, Pi.single_eq_same _ _, ?_⟩
    · exact (by_contra fun h ↦ hμ (Pi.single_eq_of_ne h _) : μ = lam) ▸ lam.dominates_refl
    · simp [Pi.single_apply, h0]
  set f := msymm (Fin N) R lam
  set d₀ := rowLenWeight N (ofPartition lam)
  -- Each `d` in the support of `m_λ` rearranges the parts of `λ`.
  have hquot (d : Fin N →₀ ℕ) (hd : d ∈ f.support) :
      ∃ c : n.Partition → ℤ, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
        c lam = (if (d : Fin N → ℕ) = (fun i : Fin N ↦ (ofPartition lam).rowLen i) then 1 else 0) ∧
        alternant (Fin N) R (fun j ↦ d j + (N - 1 - j)) =
          (∑ μ, c μ • msymm (Fin N) R μ) * alternant (Fin N) R (fun j ↦ N - 1 - j) := by
    obtain ⟨e, he⟩ := exists_perm_mapDomain_eq_of_weightPartition_eq
      (degree_eq_of_mem_support_msymm R lam hd) (degree_rowLenWeight_ofPartition lam hlam)
      ((weightPartition_eq_of_mem_support_msymm R lam hd).trans
        (weightPartition_rowLenWeight lam hlam _).symm)
    exact exists_alternant_eq_sum_zsmul_msymm_mul (R := R) hlam (d := d) (e := e.symm)
      (funext fun i ↦ by simp [← rowLenWeight_apply, ← he, Finsupp.mapDomain_equiv_apply])
  choose! c hc hclam halt using hquot
  refine ⟨fun μ ↦ ∑ d ∈ f.support, f.coeff d * E d * c d μ, fun μ hμ ↦ ?_, ?_, ?_⟩
  · obtain ⟨d, hd, hne⟩ := exists_ne_zero_of_sum_ne_zero hμ
    exact hc d hd μ (by rintro h; simp [h] at hne)
  · -- Only `d₀`, with coefficient `1` in `m_λ`, contributes to `c_λ`.
    have hcoeff : f.coeff d₀ = 1 := by
      simpa using coeff_msymm_mapDomain_rowLenWeight R lam hlam (Equiv.refl _)
    have hd₀' : (d₀ : Fin N → ℕ) = fun i : Fin N ↦ (ofPartition lam).rowLen i :=
      funext fun i ↦ rowLenWeight_apply ..
    have hmem : d₀ ∈ f.support := mem_support_iff.2 (hcoeff ▸ one_ne_zero)
    beta_reduce
    rw [sum_eq_single_of_mem d₀ hmem fun d hd hne ↦ ?_, hcoeff, hclam d₀ hmem, ite_eq_left hd₀',
      one_mul, Int.cast_one, mul_one]
    rw [hclam d hd, ite_eq_right fun h ↦ hne (DFunLike.coe_injective (h.trans hd₀'.symm)),
      Int.cast_zero, mul_zero]
  · have hsum : ∑ μ, (∑ d ∈ f.support, f.coeff d * E d * (c d μ : R)) • msymm (Fin N) R μ =
        ∑ d ∈ f.support, (f.coeff d * E d) • ∑ μ, c d μ • msymm (Fin N) R μ := by
      simpa only [sum_smul, smul_sum, mul_smul, Int.cast_smul_eq_zsmul] using sum_comm
    rw [hsum, sum_mul]
    exact sum_congr rfl fun d hd ↦ by rw [halt d hd, smul_mul_assoc]

end TauCeti
