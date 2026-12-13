/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary

/-!
# The complete homogeneous symmetric polynomials as generators

Let `R` be a commutative ring and `σ` a finite type of `N` variables. The complete homogeneous
symmetric polynomials `h₁, …, h_N` generate the `R`-algebra of symmetric polynomials and are
algebraically independent over `R`: `R[x_σ]^{S_σ} = R[h₁, …, h_N]`.

As for Mathlib's `MvPolynomial.esymmAlgHom`, the statements concern the `R`-algebra homomorphism
`TauCeti.hsymmAlgHom σ R n` from `R[Y₁, …, Yₙ]` to the symmetric subalgebra with `Yᵢ ↦ hᵢ`: it is
injective for `n ≤ N` and surjective for `N ≤ n`. Both follow from the fundamental theorem for the
`eₖ` through the relations `∑_{r=0}^k (-1)^r e_r h_{k-r} = 0` (`k ≥ 1`), which express each of
`e₁, …, eₖ` and `h₁, …, hₖ` as an integral polynomial in the other family
(`TauCeti.sum_range_hsymm_mul_neg_one_pow_mul_esymm`).

Surjectivity fails over commutative semirings: over `ℕ` in two variables, `e₂ = h₁² - h₂` is not
an `ℕ`-linear combination of `h₁²` and `h₂`.

## Main definitions

* `TauCeti.varSeq n R`: the sequence `1, Y₁, …, Yₙ, 0, 0, …` in `R[Y₁, …, Yₙ]`.
* `TauCeti.hsymmAlgHom σ R n`: the homomorphism `R[Y₁, …, Yₙ] → R[x_σ]^{S_σ}`, `Yᵢ ↦ hᵢ`.
* `TauCeti.hsymmAlgEquiv σ R hn`: the isomorphism for `n = N`.
* `TauCeti.esymmOfHsymm n R k`: `eₖ` written as a polynomial in `Y₁, …, Yₙ`, with `Yᵣ` standing
  for `hᵣ`.

## Main results

* `TauCeti.hsymmAlgHom_injective`: `h₁, …, hₙ` are algebraically independent for `n ≤ N`.
* `TauCeti.hsymmAlgHom_surjective`: `h₁, …, hₙ` generate the symmetric polynomials for `N ≤ n`.
* `TauCeti.algebraicIndependent_hsymm`: algebraic independence in the language of
  `AlgebraicIndependent`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter I, (2.8), p. 22, with the Remark there for finitely many variables.
* The definitions and proofs are adapted from B. Braams, `lean-POLY`, files
  `POLY/Symmetric/Complete.lean` and `POLY/Symmetric/VarSeq.lean`,
  <https://github.com/bjbraams/lean-POLY>.
-/

public section

namespace TauCeti

open MvPolynomial

section VarSeq

variable (n : ℕ) (R : Type*) [CommSemiring R]

/-- The sequence `1, Y₁, …, Yₙ, 0, 0, …` in `R[Y₁, …, Yₙ]`, where the variable `i : Fin n` is
`Y_{i+1}`: its term of index `0` is `1`, its term of index `r + 1` is the variable `r` for
`r < n`, and `0` otherwise. -/
noncomputable def varSeq : ℕ → MvPolynomial (Fin n) R
  | 0 => 1
  | r + 1 => if h : r < n then X ⟨r, h⟩ else 0

variable {n R}

/-- The term of index `0` of `varSeq` is `1`. -/
@[simp]
theorem varSeq_zero : varSeq n R 0 = 1 :=
  (rfl)

/-- For `r < n` the term of index `r + 1` of `varSeq` is the variable `r`. -/
theorem varSeq_succ_of_lt {r : ℕ} (h : r < n) : varSeq n R (r + 1) = X ⟨r, h⟩ :=
  dite_eq_left h

/-- For `n ≤ r` the term of index `r + 1` of `varSeq` is `0`. -/
theorem varSeq_succ_of_le {r : ℕ} (h : n ≤ r) : varSeq n R (r + 1) = 0 :=
  dite_eq_right (Nat.not_lt.mpr h)

/-- The variable `i` is the term of index `i + 1` of `varSeq`. -/
theorem varSeq_val_add_one (i : Fin n) : varSeq n R (i + 1) = X i :=
  varSeq_succ_of_lt i.isLt

/-- Every term of `varSeq` lies in every subalgebra containing all variables. -/
theorem varSeq_mem {S : Subalgebra R (MvPolynomial (Fin n) R)} (hS : ∀ i, X i ∈ S) (r : ℕ) :
    varSeq n R r ∈ S := by
  rcases r with _ | r
  · exact S.one_mem
  · by_cases h : r < n
    · rw [varSeq_succ_of_lt h]
      exact hS _
    · rw [varSeq_succ_of_le (Nat.not_lt.mp h)]
      exact S.zero_mem

end VarSeq

variable (σ R : Type*) [Fintype σ] [DecidableEq σ]

section CommSemiring

variable [CommSemiring R] (n : ℕ)

/-- The `R`-algebra homomorphism from `R[Y₁, …, Yₙ]` (variables indexed by `Fin n`) to the
symmetric polynomials in the variables `σ`, sending the variable `i` to the complete homogeneous
symmetric polynomial `h_{i+1}`. -/
noncomputable def hsymmAlgHom : MvPolynomial (Fin n) R →ₐ[R] symmetricSubalgebra σ R :=
  aeval fun i ↦ ⟨hsymm σ R (i + 1), hsymm_isSymmetric σ R _⟩

variable {σ R n}

/-- The underlying polynomial of `hsymmAlgHom σ R n p` is `p(h₁, …, hₙ)`. -/
theorem hsymmAlgHom_apply (p : MvPolynomial (Fin n) R) :
    (hsymmAlgHom σ R n p : MvPolynomial σ R) = aeval (fun i : Fin n ↦ hsymm σ R (i + 1)) p :=
  (Subalgebra.mvPolynomial_aeval_coe _ _ _).symm

/-- `hsymmAlgHom σ R n` sends the variable `i` to `h_{i+1}`. -/
@[simp]
theorem hsymmAlgHom_X (i : Fin n) :
    (hsymmAlgHom σ R n (X i) : MvPolynomial σ R) = hsymm σ R (i + 1) := by
  simp [hsymmAlgHom_apply]

end CommSemiring

variable {σ R} [CommRing R]

section Recursion

variable {n : ℕ}

/-- The elementary symmetric polynomials written through the complete homogeneous ones, as
elements of `R[Y₁, …, Yₙ]` with `Yᵣ` standing for `hᵣ`: `E₀ = 1` and
`E_{k+1} = -(-1)^{k+1} ∑_{r=0}^{k} Y_{r+1} (-1)^{k-r} E_{k-r}`, the recursion
`∑_{r=0}^{m} hᵣ (-1)^{m-r} e_{m-r} = 0` (`m ≥ 1`) solved for `eₘ`, with `Yᵣ = 0` for `r > n`. -/
noncomputable def esymmOfHsymm (n : ℕ) (R : Type*) [CommRing R] : ℕ → MvPolynomial (Fin n) R
  | 0 => 1
  | k + 1 => -(-1) ^ (k + 1) * ∑ r ∈ Finset.range (k + 1),
      varSeq n R (r + 1) * ((-1) ^ (k - r) * esymmOfHsymm n R (k - r))
decreasing_by omega

/-- `E₀ = 1`. -/
@[simp]
theorem esymmOfHsymm_zero : esymmOfHsymm n R 0 = 1 := by
  rw [esymmOfHsymm]

/-- The recursion defining `TauCeti.esymmOfHsymm`. -/
theorem esymmOfHsymm_succ (k : ℕ) :
    esymmOfHsymm n R (k + 1) = -(-1) ^ (k + 1) * ∑ r ∈ Finset.range (k + 1),
      varSeq n R (r + 1) * ((-1) ^ (k - r) * esymmOfHsymm n R (k - r)) := by
  rw [esymmOfHsymm]

/-- The recursion `eₘ = -(-1)^m ∑_{r=0}^{m-1} h_{r+1} (-1)^{m-1-r} e_{m-1-r}` for `m ≥ 1`,
from `∑_{r=0}^{m} hᵣ (-1)^{m-r} e_{m-r} = 0`. -/
theorem esymm_succ_eq_sum_hsymm (k : ℕ) :
    esymm σ R (k + 1) = -(-1) ^ (k + 1) * ∑ r ∈ Finset.range (k + 1),
      hsymm σ R (r + 1) * ((-1) ^ (k - r) * esymm σ R (k - r)) := by
  have h := TauCeti.sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := σ) R (k + 1)
  rw [Finset.sum_range_succ', ite_eq_right k.succ_ne_zero] at h
  simp only [Nat.add_sub_add_right, hsymm_zero, one_mul, Nat.sub_zero] at h
  have hs : ((-1 : MvPolynomial σ R) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (-1 : MvPolynomial σ R) ^ (k + 1) * h - esymm σ R (k + 1) * hs

/-- The image of `Eₖ` under `Yᵣ ↦ hᵣ` is `eₖ`, for `k ≤ n`. -/
theorem hsymmAlgHom_esymmOfHsymm {k : ℕ} (hk : k ≤ n) :
    (hsymmAlgHom σ R n (esymmOfHsymm n R k) : MvPolynomial σ R) = esymm σ R k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · simp
  set F := (symmetricSubalgebra σ R).val.comp (hsymmAlgHom σ R n)
  change F _ = _
  rw [esymmOfHsymm_succ, esymm_succ_eq_sum_hsymm, map_mul, map_sum]
  simp only [map_neg, map_pow, map_one, map_mul]
  refine congrArg _ (Finset.sum_congr rfl fun r hr ↦ ?_)
  rw [Finset.mem_range] at hr
  rw [varSeq_succ_of_lt (by omega)]
  simp only [F, AlgHom.comp_apply, Subalgebra.coe_val, hsymmAlgHom_X]
  rw [ih (k - r) (by omega) (by omega)]

/-- Following the substitution `Yᵣ ↦ Eᵣ` of `R[Y₁, …, Yₙ]` by `Yᵣ ↦ hᵣ` gives `Yᵣ ↦ eᵣ`. -/
theorem hsymmAlgHom_comp_aeval_esymmOfHsymm :
    (hsymmAlgHom σ R n).comp (aeval (R := R) fun i : Fin n ↦ esymmOfHsymm n R (i + 1)) =
      esymmAlgHom σ R n := by
  refine MvPolynomial.algHom_ext fun i ↦ Subtype.ext ?_
  rw [AlgHom.comp_apply, aeval_X, hsymmAlgHom_esymmOfHsymm (by omega), esymmAlgHom_apply,
    aeval_X]

/-- The substitution `Yᵣ ↦ Eᵣ` of `R[Y₁, …, Yₙ]` is surjective: each `Y_{k+1}` is recovered
from `E_{k+1}` and the lower terms. -/
theorem aeval_esymmOfHsymm_surjective :
    Function.Surjective (aeval (R := R) fun i : Fin n ↦ esymmOfHsymm n R (i + 1)) := by
  set φ := aeval (R := R) fun i : Fin n ↦ esymmOfHsymm n R (i + 1)
  have hE (j : ℕ) (hj : j ≤ n) : esymmOfHsymm n R j ∈ φ.range := by
    rcases j with _ | j
    · simp
    · exact ⟨X ⟨j, hj⟩, by simp [φ]⟩
  have hY (k : ℕ) (hk : k ≤ n) : varSeq n R k ∈ φ.range := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    rcases k with _ | k
    · simp
    have h := esymmOfHsymm_succ (n := n) (R := R) k
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, esymmOfHsymm_zero, one_mul, mul_one] at h
    have hs : ((-1 : MvPolynomial (Fin n) R) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hk' : varSeq n R (k + 1) = -((-1) ^ (k + 1) * esymmOfHsymm n R (k + 1)) -
        ∑ r ∈ Finset.range k, varSeq n R (r + 1) * ((-1) ^ (k - r) * esymmOfHsymm n R (k - r)) := by
      linear_combination (-1 : MvPolynomial (Fin n) R) ^ (k + 1) * h -
        (∑ r ∈ Finset.range k, varSeq n R (r + 1) * ((-1) ^ (k - r) * esymmOfHsymm n R (k - r)) +
          varSeq n R (k + 1)) * hs
    have hm1 : (-1 : MvPolynomial (Fin n) R) ∈ φ.range := neg_mem φ.range.one_mem
    rw [hk']
    refine sub_mem (neg_mem (mul_mem (pow_mem hm1 _) (hE _ hk))) (sum_mem fun r hr ↦ ?_)
    rw [Finset.mem_range] at hr
    exact mul_mem (ih _ (by omega) (by omega)) (mul_mem (pow_mem hm1 _) (hE _ (by omega)))
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  simpa [varSeq_val_add_one] using hY (i + 1) i.isLt

end Recursion

/-- **Algebraic independence of `h₁, …, hₙ`**: over a commutative ring `R`, if `n` is at most the
number of variables, the homomorphism `Y_{i+1} ↦ h_{i+1}` from `R[Y₁, …, Yₙ]` to the symmetric
polynomials is injective. Macdonald, I, (2.8), p. 22. -/
theorem hsymmAlgHom_injective {n : ℕ} (hn : n ≤ Fintype.card σ) :
    Function.Injective (hsymmAlgHom σ R n) := by
  refine Function.Injective.of_comp_right ?_ aeval_esymmOfHsymm_surjective
  rw [← AlgHom.coe_comp, hsymmAlgHom_comp_aeval_esymmOfHsymm]
  exact esymmAlgHom_injective R hn

/-- **The `hₖ` generate the symmetric polynomials**: over a commutative ring `R`, if the number
of variables is at most `n`, every symmetric polynomial is a polynomial in `h₁, …, hₙ`.
Macdonald, I, (2.8), p. 22. -/
theorem hsymmAlgHom_surjective {n : ℕ} (hn : Fintype.card σ ≤ n) :
    Function.Surjective (hsymmAlgHom σ R n) := by
  refine Function.Surjective.of_comp
    (g := aeval (R := R) fun i : Fin n ↦ esymmOfHsymm n R (i + 1)) ?_
  rw [← AlgHom.coe_comp, hsymmAlgHom_comp_aeval_esymmOfHsymm]
  exact esymmAlgHom_surjective R hn

variable (σ R) in
/-- **The fundamental theorem for the complete homogeneous symmetric polynomials**: over a
commutative ring `R`, the symmetric polynomials in `n` variables form the polynomial algebra
`R[h₁, …, hₙ]`. -/
noncomputable def hsymmAlgEquiv {n : ℕ} (hn : Fintype.card σ = n) :
    MvPolynomial (Fin n) R ≃ₐ[R] symmetricSubalgebra σ R :=
  AlgEquiv.ofBijective (hsymmAlgHom σ R n)
    ⟨hsymmAlgHom_injective hn.ge, hsymmAlgHom_surjective hn.le⟩

/-- The isomorphism `hsymmAlgEquiv` is `hsymmAlgHom`. -/
@[simp]
theorem hsymmAlgEquiv_apply {n : ℕ} (hn : Fintype.card σ = n) (p : MvPolynomial (Fin n) R) :
    hsymmAlgEquiv σ R hn p = hsymmAlgHom σ R n p :=
  (rfl)

/-- **Algebraic independence of the complete homogeneous symmetric polynomials**: over a
commutative ring, `h₁, …, hₙ` are algebraically independent whenever `n` is at most the number
of variables. -/
theorem algebraicIndependent_hsymm {n : ℕ} (hn : n ≤ Fintype.card σ) :
    AlgebraicIndependent R fun i : Fin n ↦ hsymm σ R (i + 1) := by
  intro p q hpq
  apply hsymmAlgHom_injective hn
  apply Subtype.ext
  simpa [hsymmAlgHom_apply] using hpq

end TauCeti
