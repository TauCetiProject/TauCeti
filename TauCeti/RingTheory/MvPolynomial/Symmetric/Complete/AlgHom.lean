/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.VarSeq
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity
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

/-- The image of `Eₖ` under `Yᵣ ↦ hᵣ` is `eₖ`, for `k ≤ n`. -/
theorem hsymmAlgHom_esymmOfHsymm {k : ℕ} (hk : k ≤ n) :
    (hsymmAlgHom σ R n (esymmOfHsymm n R k) : MvPolynomial σ R) = esymm σ R k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · simp
  rw [hsymmAlgHom_apply, esymmOfHsymm_succ, esymm_succ_eq_sum_hsymm, map_mul, map_sum]
  simp only [map_neg, map_pow, map_one, map_mul]
  refine congrArg _ (Finset.sum_congr rfl fun r hr ↦ ?_)
  rw [Finset.mem_range] at hr
  rw [varSeq_succ_of_lt (by omega), aeval_X, ← hsymmAlgHom_apply, ih (k - r) (by omega) (by omega)]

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
  refine aeval_surjective_of_varSeq_mem (esymmOfHsymm n R) esymmOfHsymm_zero
    fun S hE k hk hY ↦ ?_
  have h := esymmOfHsymm_succ (n := n) (R := R) k
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, esymmOfHsymm_zero, one_mul, mul_one] at h
  set T := ∑ r ∈ Finset.range k, varSeq n R (r + 1) * ((-1) ^ (k - r) * esymmOfHsymm n R (k - r))
  have hk' : varSeq n R (k + 1) = -((-1) ^ (k + 1) * esymmOfHsymm n R (k + 1)) - T := by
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
