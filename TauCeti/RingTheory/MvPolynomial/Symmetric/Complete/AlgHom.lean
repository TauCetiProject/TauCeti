/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Chern
public import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity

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

* `TauCeti.hsymmAlgHom σ R n`: the homomorphism `R[Y₁, …, Yₙ] → R[x_σ]^{S_σ}`, `Yᵢ ↦ hᵢ`.
* `TauCeti.hsymmAlgEquiv σ R hn`: the isomorphism for `n = N`.
* `TauCeti.symmetricInversionPoly n R k`: the polynomial in `Y₁, …, Yₙ` giving `eₖ` when
  `Yᵢ = hᵢ` and `hₖ` when `Yᵢ = eᵢ`.

## Main results

* `TauCeti.hsymmAlgHom_injective`: `h₁, …, hₙ` are algebraically independent for `n ≤ N`.
* `TauCeti.hsymmAlgHom_surjective`: `h₁, …, hₙ` generate the symmetric polynomials for `N ≤ n`.
* `TauCeti.algebraicIndependent_hsymm`: algebraic independence in the language of
  `AlgebraicIndependent`.

* `TauCeti.esymmAlgHom_symmetricInversionPoly`: substitution of the elementary generators gives
  the complete homogeneous symmetric polynomials.
* `TauCeti.chernPolynomial_X_mul_mk_signed_symmetricInversionPoly`: the signed generating series
  of the inversion polynomials is inverse to `1 + Y₁ t + ⋯ + Yₙ tⁿ`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter I, (2.4) and (2.6′) for the generating series and (2.8), p. 22, with the
  Remark there for finitely many variables.
* The definitions and proofs are adapted from B. Braams, `lean-POLY`, files
  `POLY/Symmetric/Complete.lean` and `POLY/Symmetric/VarSeq.lean`,
  <https://github.com/bjbraams/lean-POLY>.
-/

public section

namespace TauCeti

open MvPolynomial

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
    hsymmAlgHom σ R n (X i) = symmetricHsymm σ R (i + 1) :=
  Subtype.ext (by simp [hsymmAlgHom_apply])

end CommSemiring

variable {σ R} [CommRing R]

section Recursion

variable {n : ℕ}

/-- The polynomials that express elementary and complete homogeneous symmetric polynomials
in terms of each other. They are the coefficients of the inverse to
`1 - Y₁ t + Y₂ t² - ⋯ + (-1)^n Yₙ tⁿ`. Substituting `Yᵢ = hᵢ` gives `eₖ` for `k ≤ n`,
and substituting the elementary generators in `n` variables gives `hₖ` for every `k`. -/
noncomputable def symmetricInversionPoly (n : ℕ) (R : Type*) [CommRing R] :
    ℕ → MvPolynomial (Fin n) R
  | 0 => 1
  | k + 1 => -(-1) ^ (k + 1) * ∑ r ∈ Finset.range (k + 1),
      varSeq n R (r + 1) * ((-1) ^ (k - r) * symmetricInversionPoly n R (k - r))
decreasing_by omega

/-- `E₀ = 1`. -/
@[simp]
theorem symmetricInversionPoly_zero : symmetricInversionPoly n R 0 = 1 := by
  rw [symmetricInversionPoly]

/-- The recursion defining `TauCeti.symmetricInversionPoly`. -/
theorem symmetricInversionPoly_succ (k : ℕ) :
    symmetricInversionPoly n R (k + 1) = -(-1) ^ (k + 1) * ∑ r ∈ Finset.range (k + 1),
      varSeq n R (r + 1) * ((-1) ^ (k - r) * symmetricInversionPoly n R (k - r)) := by
  rw [symmetricInversionPoly]

/-- In the recursion for the inversion polynomials, the term indexed by `i` has sign
`(-1)^i` and is zero for `i ≥ n`. -/
theorem symmetricInversionPoly_succ_eq_sum (k : ℕ) :
    symmetricInversionPoly n R (k + 1) =
      ∑ i ∈ Finset.range (k + 1),
        (-1) ^ i * varSeq n R (i + 1) * symmetricInversionPoly n R (k - i) := by
  rw [symmetricInversionPoly_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hs : -(-1 : MvPolynomial (Fin n) R) ^ (k + 1) * (-1) ^ (k - i) = (-1) ^ i := by
    rw [← neg_one_mul, ← pow_succ', show k + 1 + 1 = k - i + (i + 2) by omega,
      neg_one_pow_add_mul_neg_one_pow, neg_one_pow_add_two_mul i 1]
  rw [show -(-1 : MvPolynomial (Fin n) R) ^ (k + 1) *
      (varSeq n R (i + 1) * ((-1) ^ (k - i) * symmetricInversionPoly n R (k - i))) =
      (-(-1) ^ (k + 1) * (-1) ^ (k - i)) * varSeq n R (i + 1) *
        symmetricInversionPoly n R (k - i) by ring, hs]

/-- Substituting the elementary generators into the inversion polynomial of degree `k`
gives the complete homogeneous symmetric polynomial `hₖ`. -/
@[simp]
theorem esymmAlgHom_symmetricInversionPoly (hn : Fintype.card σ = n) (k : ℕ) :
    esymmAlgHom σ R n (symmetricInversionPoly n R k) = symmetricHsymm σ R k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp
    rw [symmetricInversionPoly_succ_eq_sum, map_sum]
    have h := sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := σ) R (k + 1)
    rw [Finset.sum_range_succ, ← Finset.sum_range_reflect] at h
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, esymm_zero, mul_one] at h
    apply Subtype.ext
    rw [coe_symmetricHsymm, eq_neg_of_add_eq_zero_right h, ← Finset.sum_neg_distrib]
    rw [← Subalgebra.val_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    simp only [map_mul, map_pow, map_neg, map_one, esymmAlgHom_varSeq hn, ih (k - i) (by omega)]
    rw [Subalgebra.val_apply]
    push_cast
    rw [Subalgebra.val_apply, coe_symmetricHsymm, show k + 1 - (k - i) = i + 1 by omega]
    ring

/-- In one variable the inversion polynomial of degree `k` is `Y₁^k`. -/
@[simp]
theorem symmetricInversionPoly_one_left (k : ℕ) :
    symmetricInversionPoly 1 R k = X 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [symmetricInversionPoly_succ_eq_sum, Finset.sum_range_succ',
      Finset.sum_eq_zero fun i _ ↦ by rw [varSeq_succ_of_le (by omega), mul_zero, zero_mul]]
    rw [varSeq_succ_of_lt Nat.one_pos, Nat.sub_zero, ih, pow_succ']
    simp

/-- The inversion polynomial of degree `k` is weighted homogeneous when `Yᵢ` has degree `i`. -/
theorem isWeightedHomogeneous_symmetricInversionPoly (k : ℕ) :
    (symmetricInversionPoly n R k).IsWeightedHomogeneous (fun i : Fin n ↦ (i : ℕ) + 1) k := by
  rw [← (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm_apply_apply
    (symmetricInversionPoly n R k), esymmAlgEquiv_apply,
    esymmAlgHom_symmetricInversionPoly (Fintype.card_fin n)]
  exact isWeightedHomogeneous_esymmAlgEquiv_symm _ (by simpa using isHomogeneous_hsymm k)

/-- The signed generating series of the inversion polynomials is inverse to
`1 + Y₁ t + ⋯ + Yₙ tⁿ`. -/
theorem chernPolynomial_X_mul_mk_signed_symmetricInversionPoly :
    (chernPolynomial (X : Fin n → MvPolynomial (Fin n) R) :
      PowerSeries (MvPolynomial (Fin n) R)) *
        PowerSeries.mk (fun k ↦ (-1) ^ k * symmetricInversionPoly n R k) = 1 := by
  have h (k : ℕ) :
      (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm (symmetricHsymm (Fin n) R k) =
        symmetricInversionPoly n R k := by
    rw [AlgEquiv.symm_apply_eq]
    rw [esymmAlgEquiv_apply, esymmAlgHom_symmetricInversionPoly (Fintype.card_fin n)]
  simpa [h] using RingHom.chernPolynomial_mul_mk_signed_hsymm
    (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm.toAlgHom.toRingHom

/-- The image of `Eₖ` under `Yᵣ ↦ hᵣ` is `eₖ`, for `k ≤ n`. -/
theorem hsymmAlgHom_symmetricInversionPoly {k : ℕ} (hk : k ≤ n) :
    (hsymmAlgHom σ R n (symmetricInversionPoly n R k) : MvPolynomial σ R) = esymm σ R k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · simp
  rw [hsymmAlgHom_apply, symmetricInversionPoly_succ, esymm_succ_eq_sum_hsymm, map_mul, map_sum]
  simp only [map_neg, map_pow, map_one, map_mul]
  refine congrArg _ (Finset.sum_congr rfl fun r hr ↦ ?_)
  rw [Finset.mem_range] at hr
  rw [varSeq_succ_of_lt (by omega), aeval_X, ← hsymmAlgHom_apply, ih (k - r) (by omega) (by omega)]

/-- Following the substitution `Yᵣ ↦ Eᵣ` of `R[Y₁, …, Yₙ]` by `Yᵣ ↦ hᵣ` gives `Yᵣ ↦ eᵣ`. -/
theorem hsymmAlgHom_comp_aeval_symmetricInversionPoly :
    (hsymmAlgHom σ R n).comp
        (aeval (R := R) fun i : Fin n ↦ symmetricInversionPoly n R (i + 1)) =
      esymmAlgHom σ R n := by
  refine MvPolynomial.algHom_ext fun i ↦ Subtype.ext ?_
  rw [AlgHom.comp_apply, aeval_X, hsymmAlgHom_symmetricInversionPoly (by omega), esymmAlgHom_apply,
    aeval_X]

/-- The substitution `Yᵣ ↦ Eᵣ` of `R[Y₁, …, Yₙ]` is surjective: each `Y_{k+1}` is recovered
from `E_{k+1}` and the lower terms. -/
theorem aeval_symmetricInversionPoly_surjective :
    Function.Surjective (aeval (R := R) fun i : Fin n ↦ symmetricInversionPoly n R (i + 1)) := by
  refine aeval_surjective_of_varSeq_mem (symmetricInversionPoly n R) symmetricInversionPoly_zero
    fun S hE k hk hY ↦ ?_
  have h := symmetricInversionPoly_succ (n := n) (R := R) k
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, symmetricInversionPoly_zero,
    one_mul, mul_one] at h
  set T := ∑ r ∈ Finset.range k,
    varSeq n R (r + 1) * ((-1) ^ (k - r) * symmetricInversionPoly n R (k - r))
  have hk' : varSeq n R (k + 1) = -((-1) ^ (k + 1) * symmetricInversionPoly n R (k + 1)) - T := by
    linear_combination (-1 : MvPolynomial (Fin n) R) ^ (k + 1) * h -
      (T + varSeq n R (k + 1)) * neg_one_pow_mul_neg_one_pow (α := MvPolynomial (Fin n) R) (k + 1)
  have hm1 : (-1 : MvPolynomial (Fin n) R) ∈ S := neg_mem S.one_mem
  rw [hk']
  refine sub_mem (neg_mem (mul_mem (pow_mem hm1 _) (hE _ hk))) (sum_mem fun r hr ↦ ?_)
  rw [Finset.mem_range] at hr
  exact mul_mem (hY _ (by omega)) (mul_mem (pow_mem hm1 _) (hE _ (by omega)))

end Recursion

/-- **Algebraic independence of `h₁, …, hₙ`**: over a commutative ring `R`, if `n` is at most the
number of variables, the homomorphism `Y_{i+1} ↦ h_{i+1}` from `R[Y₁, …, Yₙ]` to the symmetric
polynomials is injective. Macdonald, I, (2.8), p. 22. -/
theorem hsymmAlgHom_injective {n : ℕ} (hn : n ≤ Fintype.card σ) :
    Function.Injective (hsymmAlgHom σ R n) := by
  refine Function.Injective.of_comp_right ?_ aeval_symmetricInversionPoly_surjective
  rw [← AlgHom.coe_comp, hsymmAlgHom_comp_aeval_symmetricInversionPoly]
  exact esymmAlgHom_injective R hn

/-- **The `hₖ` generate the symmetric polynomials**: over a commutative ring `R`, if the number
of variables is at most `n`, every symmetric polynomial is a polynomial in `h₁, …, hₙ`.
Macdonald, I, (2.8), p. 22. -/
theorem hsymmAlgHom_surjective {n : ℕ} (hn : Fintype.card σ ≤ n) :
    Function.Surjective (hsymmAlgHom σ R n) := by
  refine Function.Surjective.of_comp
    (g := aeval (R := R) fun i : Fin n ↦ symmetricInversionPoly n R (i + 1)) ?_
  rw [← AlgHom.coe_comp, hsymmAlgHom_comp_aeval_symmetricInversionPoly]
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
  AlgEquiv.ofBijective_apply _ _ p

/-- **Algebraic independence of the complete homogeneous symmetric polynomials**: over a
commutative ring, `h₁, …, hₙ` are algebraically independent whenever `n` is at most the number
of variables. -/
theorem algebraicIndependent_hsymm {n : ℕ} (hn : n ≤ Fintype.card σ) :
    AlgebraicIndependent R fun i : Fin n ↦ hsymm σ R (i + 1) := by
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q hpq
  apply hsymmAlgHom_injective hn
  apply Subtype.ext
  simpa [hsymmAlgHom_apply] using hpq

end TauCeti
