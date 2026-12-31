/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Majorization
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
and `c_λ = 0` otherwise (`TauCeti.exists_alternant_eq_sum_zsmul_msymm_mul`). Summing over all
monomials of `m_λ`, with any weights `E(d)`, gives a dominance-triangular combination of the `m_μ`
whose diagonal coefficient is the weight of the first `N` row lengths of `λ`
(`Nat.Partition.exists_sum_smul_alternant_eq_sum_smul_msymm_mul`).

More generally, `a_β` is divisible by `a_δ` with a dominance-triangular quotient for every
exponent vector `β` majorized by the beta-numbers `ρ = λ + δ` of `λ`, the diagonal coefficient
being the sign of a rearrangement of `β` onto `ρ` if there is one and `0` otherwise
(`TauCeti.exists_alternant_eq_sum_zsmul_msymm_mul_of_majorizes`). The shifted rearrangements
`d + δ` are majorized by `ρ`; other exponent vectors of this kind arise from the symmetrizations
defining Hall–Littlewood polynomials.

Indeed `a_β` vanishes when two exponents agree. Otherwise sorting them into decreasing order
gives the beta-numbers of a partition `ν`, which `λ` dominates because `β` is majorized by `ρ`,
so that `a_β = ± s_ν a_δ` by Jacobi's bialternant formula
`TauCeti.diagramSchurPoly_mul_alternant`. The Schur polynomial `s_ν` is dominance-triangular in
the `m_μ` through the Kostka numbers, and `ν = λ` happens only when `β` rearranges `ρ`; for
`β = d + δ` this means that `d` is the decreasing rearrangement
(`Nat.Partition.eq_rowLen_of_betaNumber_eq`).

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

/-- **Alternant quotients of exponents majorized by beta-numbers.** Let `λ` be a partition with
at most `N` parts, with beta-numbers `ρ = (λᵢ + N - 1 - i)ᵢ`, and let `β : Fin N → ℕ` be majorized
by `ρ`. Then `a_β = (∑_μ c_μ m_μ) · a_δ`, for `δ = (N - 1, …, 0)` and integers `c_μ` that vanish
unless `λ` dominates `μ`. The diagonal coefficient `c_λ` vanishes unless `β` is a rearrangement
of `ρ`, and `c_λ = sgn(w)` when `β ∘ w = ρ`. -/
theorem exists_alternant_eq_sum_zsmul_msymm_mul_of_majorizes {lam : n.Partition}
    (hlam : lam.parts.card ≤ N) {β : Fin N → ℕ}
    (hβ : Majorizes β fun j : Fin N ↦ (ofPartition lam).betaNumber N j) :
    ∃ c : n.Partition → ℤ, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      (c lam ≠ 0 → ∃ w : Equiv.Perm (Fin N),
        β ∘ w = fun j : Fin N ↦ (ofPartition lam).betaNumber N j) ∧
      (∀ w : Equiv.Perm (Fin N), β ∘ w = (fun j : Fin N ↦ (ofPartition lam).betaNumber N j) →
        c lam = Equiv.Perm.sign w) ∧
      alternant (Fin N) R β =
        (∑ μ, c μ • msymm (Fin N) R μ) * alternant (Fin N) R (fun j ↦ N - 1 - j) := by
  set ρ : Fin N → ℕ := fun j ↦ (ofPartition lam).betaNumber N j
  have hlam0 : (ofPartition lam).colLen 0 ≤ N := (colLen_zero_ofPartition lam).trans_le hlam
  by_cases hinj : Function.Injective β
  swap
  · -- Repeated exponents make the alternant vanish, and `β` is then no rearrangement of `ρ`.
    refine ⟨0, by simp, by simp, fun w hw ↦ absurd ?_ hinj, ?_⟩
    · exact (Equiv.injective_comp w β).mp (hw ▸ (strictAnti_betaNumber _ N).injective)
    · rw [alternant_eq_zero_of_not_injective hinj]
      simp
  -- Sort `β` into the beta-numbers of a partition `ν` dominated by `λ`.
  set σ := Tuple.sortDesc β
  obtain ⟨ν, hνN, hlamν, hνβ⟩ := Nat.Partition.exists_betaNumber_eq_of_majorizes hlam hinj hβ
  have hβν : β ∘ σ = fun j : Fin N ↦ (ofPartition ν).betaNumber N j :=
    funext fun j ↦ (hνβ j).symm
  -- `a_{β ∘ σ} = sgn(σ) a_β`, and `a_{β ∘ σ} = s_ν a_δ` by the bialternant formula.
  have halt := alternant_comp_perm (R := R) σ β
  rw [hβν, ← diagramSchurPoly_mul_alternant N _ ((colLen_zero_ofPartition ν).trans_le hνN),
    ← schurPoly_fin_toPartition N (card_ofPartition ν), toPartition_ofPartition,
    schurPoly_eq_sum_kostkaNumber_smul_msymm] at halt
  refine ⟨fun μ ↦ (Equiv.Perm.sign σ : ℤ) * kostkaNumber ν μ, fun μ hμ ↦
    hlamν.trans (dominates_of_kostkaNumber_ne_zero (by simpa using hμ)), fun hc ↦ ⟨σ, ?_⟩,
    fun w hw ↦ ?_, ?_⟩
  · -- A nonzero Kostka number `K_{νλ}` forces `ν = λ`.
    have hK : kostkaNumber ν lam ≠ 0 := by simpa using hc
    rw [hβν, (dominates_of_kostkaNumber_ne_zero hK).antisymm hlamν]
  · -- The only rearrangement of `β` onto `ρ` is the sorting permutation, and then `ν = λ`.
    obtain rfl : w = σ := StrictAnti.perm_eq (hw ▸ strictAnti_betaNumber _ N)
      hinj.strictAnti_sortDesc
    have hνlam : ν = lam := ofPartition_injective <|
      eq_of_betaNumber_eq ((colLen_zero_ofPartition ν).trans_le hνN) hlam0 fun i hi ↦
        congrFun (hβν.symm.trans hw) ⟨i, hi⟩
    simp [hνlam]
  · rw [← smul_left_cancel_iff (Equiv.Perm.sign σ), ← halt, ← smul_mul_assoc]
    congr 1
    simp only [smul_sum, Units.smul_def, smul_smul, ← mul_assoc, Int.units_coe_mul_self, one_mul,
      Nat.cast_smul_eq_nsmul]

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
  set δ : Fin N → ℕ := fun j ↦ N - 1 - j with hδ
  have hδanti : Antitone δ := fun i j hij ↦ Nat.sub_le_sub_left (Fin.le_def.mp hij) _
  have hlamanti : Antitone fun i : Fin N ↦ (ofPartition lam).rowLen i :=
    fun i j hij ↦ rowLen_anti _ _ _ hij
  -- The shifted exponents `d + δ` are majorized by the beta-numbers `λ + δ`.
  have hmaj : Majorizes (d + δ) fun j : Fin N ↦ (ofPartition lam).betaNumber N j := by
    have hρ : (fun j : Fin N ↦ (ofPartition lam).betaNumber N j) =
        (fun j : Fin N ↦ (ofPartition lam).rowLen j) + δ :=
      funext fun j ↦ betaNumber_def _ _ _
    rw [hρ]
    exact ((majorizes_comp_perm_left_iff e).1 (hd ▸ Majorizes.refl _)).add (.refl δ) hlamanti hδanti
  obtain ⟨c, hc, hcne, hcw, halt⟩ := exists_alternant_eq_sum_zsmul_msymm_mul_of_majorizes
    (R := R) hlam hmaj
  refine ⟨c, hc, ?_, halt⟩
  split_ifs with hdl
  · -- For the decreasing rearrangement, the shifted exponents are the beta-numbers of `λ`.
    exact (hcw 1 (funext fun j ↦ by simp [hdl, betaNumber_def, hδ])).trans (by simp)
  · -- Otherwise no rearrangement of `d + δ` is the sequence of beta-numbers of `λ`.
    by_contra hne
    obtain ⟨w, hw⟩ := hcne hne
    exact hdl (Nat.Partition.eq_rowLen_of_betaNumber_eq (w := w) hd fun i ↦
      (congrFun hw i).symm)

/-- **Weighted sums of the quotients `a_{d + δ} / a_δ` over the monomials of `m_λ`.** Let
`δ = (N - 1, …, 0)` and let `E` be any function on exponent vectors. Then
`∑_d [x^d] m_λ · E(d) a_{d + δ} = (∑_μ c_μ m_μ) · a_δ`, summing over the exponent vectors `d` of
the monomials of `m_λ`, for coefficients `c_μ` that vanish unless `λ` dominates `μ`. The diagonal
coefficient `c_λ` is the value of `E` at the first `N` row lengths of `λ`, padded with zeros; when
`λ` has at most `N` parts, these list its parts in decreasing order. If `λ` has more than `N` parts,
then `m_λ = 0` and both sides vanish, and the formula for `c_λ` specifies a choice of coefficients.
-/
theorem _root_.Nat.Partition.exists_sum_smul_alternant_eq_sum_smul_msymm_mul (lam : n.Partition)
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
