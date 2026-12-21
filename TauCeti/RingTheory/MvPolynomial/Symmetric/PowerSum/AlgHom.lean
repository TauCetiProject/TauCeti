/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.VarSeq
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity
import TauCeti.Data.Nat.Factorial.NatCast

/-!
# The power sums as generators

Let `R` be a commutative ring and `σ` a finite type of `N` variables. The power sums
`p₁, …, pₙ` generate the `R`-algebra of symmetric polynomials when `N ≤ n` and `N!` is a unit of
`R`, and they are algebraically independent when `n ≤ N` and `n!` is a non-zero-divisor of `R`, in
particular over `ℤ`. Over `ℤ` they do not generate: in two variables `e₂ = (p₁² - p₂) / 2`.

As for Mathlib's `MvPolynomial.esymmAlgHom`, the statements concern the `R`-algebra homomorphism
`TauCeti.psumAlgHom σ R n` from `R[Y₁, …, Yₙ]` to the symmetric subalgebra with `Yᵢ ↦ pᵢ`. When
`n!` is a unit, Newton's identities `(k + 1) e_{k+1} = ∑_{i + j = k} (-1)ʲ eᵢ p_{j+1}`, solved
for the `eₖ` by the polynomials `TauCeti.esymmPsumPoly`, give a triangular change of variables
with unit diagonal between `psumAlgHom` and `esymmAlgHom`. When `n!` is only a
non-zero-divisor, injectivity follows by passing to the localization `R[1/n!]`, into which `R`
embeds.

## Main definitions

* `TauCeti.psumAlgHom σ R n`: the homomorphism `R[Y₁, …, Yₙ] → R[x_σ]^{S_σ}`, `Yᵢ ↦ pᵢ`.

## Main results

* `TauCeti.psumAlgHom_injective`: `p₁, …, pₙ` are algebraically independent for `n ≤ N` when `n!`
  is a non-zero-divisor of `R`.
* `TauCeti.psumAlgHom_surjective`: `p₁, …, pₙ` generate the symmetric polynomials for `N ≤ n`
  when `N!` is a unit of `R`.
* `TauCeti.esymm_two_notMem_adjoin_psum`: `e₂ ∉ ℤ[p₁, p₂]` in two variables.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter I, (2.12), p. 24.
* N. Bourbaki, *Algebra II, Chapters 4–7*, Springer, 1990, Chapter IV, §6, no. 4,
  Proposition 3(a), p. A.IV.71.
* The definitions and proofs are adapted from B. Braams, `lean-POLY`, file
  `POLY/Symmetric/PowerSum.lean`, <https://github.com/bjbraams/lean-POLY>.
-/

public section

namespace TauCeti

open MvPolynomial Finset

section PsumAlgHom

variable (σ R : Type*) [Fintype σ] [CommSemiring R] (n : ℕ)

/-- The `R`-algebra homomorphism from `R[Y₁, …, Yₙ]` (variables indexed by `Fin n`) to the
symmetric polynomials in the variables `σ`, sending the variable `i` to the power sum
`p_{i+1}`. -/
noncomputable def psumAlgHom : MvPolynomial (Fin n) R →ₐ[R] symmetricSubalgebra σ R :=
  aeval fun i ↦ ⟨psum σ R (i + 1), psum_isSymmetric σ R _⟩

variable {σ R n}

/-- The underlying polynomial of `psumAlgHom σ R n q` is `q(p₁, …, pₙ)`. -/
theorem psumAlgHom_apply (q : MvPolynomial (Fin n) R) :
    (psumAlgHom σ R n q : MvPolynomial σ R) = aeval (fun i : Fin n ↦ psum σ R (i + 1)) q :=
  (Subalgebra.mvPolynomial_aeval_coe _ _ _).symm

/-- `psumAlgHom σ R n` sends the variable `i` to `p_{i+1}`. -/
@[simp]
theorem psumAlgHom_X (i : Fin n) :
    (psumAlgHom σ R n (X i) : MvPolynomial σ R) = psum σ R (i + 1) := by
  simp [psumAlgHom_apply]

/-- `psumAlgHom` commutes with a change of coefficients `f : R →+* S`. -/
theorem map_psumAlgHom {S : Type*} [CommSemiring S] (f : R →+* S)
    (q : MvPolynomial (Fin n) R) :
    map f (psumAlgHom σ R n q : MvPolynomial σ R) = psumAlgHom σ S n (map f q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, Subalgebra.coe_mul, hp, map_X, psumAlgHom_X, psum,
      map_sum, map_pow]

end PsumAlgHom

variable {σ R : Type*} [Fintype σ] [CommRing R]

section Newton

variable {n : ℕ}

/-- Let `Eₖ` be Newton's polynomial `TauCeti.esymmPsumPoly R k`, read in `R[Y₁, …, Yₙ]`, with
`Yᵣ` standing for `pᵣ` and `Yᵣ = 0` for `r > n`. Its image under `Yᵣ ↦ pᵣ` is `eₖ`, for `k ≤ n`,
if `k!` is a unit. -/
theorem psumAlgHom_aeval_varSeq_esymmPsumPoly {k : ℕ} (hR : IsUnit (k.factorial : R))
    (hk : k ≤ n) :
    (psumAlgHom σ R n (aeval (fun r ↦ varSeq n R (r + 1)) (esymmPsumPoly R k)) :
      MvPolynomial σ R) = esymm σ R k := by
  rw [psumAlgHom_apply, ← AlgHom.comp_apply, comp_aeval, ← aeval_psum_esymmPsumPoly σ hR]
  -- only the variables `X r` with `r < k ≤ n` occur in `esymmPsumPoly R k`
  refine hom_congr_vars (by ext; simp) (fun r hr _ ↦ ?_) rfl
  simp [varSeq_succ_of_lt ((lt_of_mem_vars_esymmPsumPoly hr).trans_le hk)]

/-- Following the substitution `Yᵣ ↦ Eᵣ` of `R[Y₁, …, Yₙ]`, with `Eᵣ` Newton's polynomial
`TauCeti.esymmPsumPoly R r`, by `Yᵣ ↦ pᵣ` gives `Yᵣ ↦ eᵣ`, if `n!` is a unit. -/
theorem psumAlgHom_comp_aeval_esymmPsumPoly (hR : IsUnit (n.factorial : R)) :
    (psumAlgHom σ R n).comp (aeval (R := R) fun i : Fin n ↦
      aeval (fun r ↦ varSeq n R (r + 1)) (esymmPsumPoly R (i + 1))) = esymmAlgHom σ R n := by
  refine MvPolynomial.algHom_ext fun i ↦ Subtype.ext ?_
  rw [AlgHom.comp_apply, aeval_X,
    psumAlgHom_aeval_varSeq_esymmPsumPoly (hR.natCast_factorial_of_le i.isLt) i.isLt,
    esymmAlgHom_apply, aeval_X]

/-- If `n!` is a unit, the substitution `Yᵣ ↦ Eᵣ` of `R[Y₁, …, Yₙ]`, with `Eᵣ` Newton's polynomial
`TauCeti.esymmPsumPoly R r`, is surjective: each `Y_{k+1}` is recovered from `E_{k+1}` and the
lower terms. -/
theorem aeval_esymmPsumPoly_surjective (hR : IsUnit (n.factorial : R)) :
    Function.Surjective (aeval (R := R) fun i : Fin n ↦
      aeval (fun r ↦ varSeq n R (r + 1)) (esymmPsumPoly R (i + 1))) := by
  refine aeval_surjective_of_varSeq_mem
    (fun k ↦ aeval (fun r ↦ varSeq n R (r + 1)) (esymmPsumPoly R k)) (by simp)
    fun S hE k hk hY ↦ ?_
  have h := congrArg (aeval fun r ↦ varSeq n R (r + 1))
    (mul_esymmPsumPoly_succ (hR.natCast_of_natCast_factorial k.succ_pos hk))
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ'] at h
  simp only [map_mul, map_add, map_sum, map_pow, map_neg, map_one, map_natCast, aeval_X,
    Nat.sub_zero, esymmPsumPoly_zero, mul_one] at h
  set T := ∑ i ∈ range k, (-1) ^ (k - (i + 1)) *
    aeval (fun r ↦ varSeq n R (r + 1)) (esymmPsumPoly R (i + 1)) * varSeq n R (k - (i + 1) + 1)
  have hk' : varSeq n R (k + 1) = (-1) ^ k * (((k : MvPolynomial (Fin n) R) + 1) *
      aeval (fun r ↦ varSeq n R (r + 1)) (esymmPsumPoly R (k + 1)) - T) := by
    linear_combination (-(-1 : MvPolynomial (Fin n) R) ^ k) * h -
      varSeq n R (k + 1) * neg_one_pow_mul_neg_one_pow (α := MvPolynomial (Fin n) R) k
  have hm1 : (-1 : MvPolynomial (Fin n) R) ∈ S := neg_mem S.one_mem
  rw [hk']
  refine mul_mem (pow_mem hm1 _) (sub_mem (mul_mem (add_mem (natCast_mem _ _) S.one_mem)
    (hE _ hk)) (sum_mem fun i hi ↦ ?_))
  rw [mem_range] at hi
  exact mul_mem (mul_mem (pow_mem hm1 _) (hE _ (by omega))) (hY _ (by omega))

end Newton

/-- Algebraic independence of the power sums when `n!` is a unit. -/
private theorem psumAlgHom_injective_of_isUnit {n : ℕ} (hn : n ≤ Fintype.card σ)
    (hR : IsUnit (n.factorial : R)) : Function.Injective (psumAlgHom σ R n) := by
  refine Function.Injective.of_comp_right ?_ (aeval_esymmPsumPoly_surjective hR)
  rw [← AlgHom.coe_comp, psumAlgHom_comp_aeval_esymmPsumPoly hR]
  exact esymmAlgHom_injective R hn

/-- **The power sums are algebraically independent**: over a commutative ring `R` in which `n!`
is a non-zero-divisor, in particular over `ℤ`, if `n` is at most the number of variables, the
homomorphism `Yᵢ ↦ pᵢ` is injective. Over `𝔽₂` it is not (`p₂ = p₁²`).
Macdonald, I, (2.12), p. 24. -/
theorem psumAlgHom_injective {n : ℕ} (hn : n ≤ Fintype.card σ)
    (hR : IsRegular (n.factorial : R)) : Function.Injective (psumAlgHom σ R n) := by
  let S := Localization.Away (n.factorial : R)
  have hf : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S (Submonoid.powers_le.mpr hR.mem_nonZeroDivisors)
  have hu : IsUnit (n.factorial : S) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := S) (n.factorial : R)
  intro q q' h
  refine map_injective _ hf (psumAlgHom_injective_of_isUnit hn hu (Subtype.ext ?_))
  rw [← map_psumAlgHom, ← map_psumAlgHom, h]

/-- **The power sums generate the symmetric polynomials**: over a commutative ring `R` in which
`N!` is a unit, `N` the number of variables, every symmetric polynomial is a polynomial in
`p₁, …, pₙ` for every `n ≥ N`. Macdonald, I, (2.12), p. 24; Bourbaki, IV, §6, no. 4,
Proposition 3(a), p. A.IV.71. -/
theorem psumAlgHom_surjective {n : ℕ} (hn : Fintype.card σ ≤ n)
    (hR : IsUnit ((Fintype.card σ).factorial : R)) :
    Function.Surjective (psumAlgHom σ R n) := by
  have hN : Function.Surjective (psumAlgHom σ R (Fintype.card σ)) := by
    refine Function.Surjective.of_comp
      (g := aeval (R := R) fun i : Fin (Fintype.card σ) ↦
        aeval (fun r ↦ varSeq _ R (r + 1)) (esymmPsumPoly R (i + 1))) ?_
    rw [← AlgHom.coe_comp, psumAlgHom_comp_aeval_esymmPsumPoly hR]
    exact esymmAlgHom_surjective R le_rfl
  have hc : (psumAlgHom σ R n).comp (rename (Fin.castLE hn)) =
      psumAlgHom σ R (Fintype.card σ) :=
    MvPolynomial.algHom_ext fun i ↦ Subtype.ext (by simp)
  refine Function.Surjective.of_comp (g := rename (R := R) (Fin.castLE hn)) ?_
  rw [← AlgHom.coe_comp, hc]
  exact hN

/-- **Algebraic independence of the power sums**: over a commutative ring in which `n!` is a
non-zero-divisor, `p₁, …, pₙ` are algebraically independent whenever `n` is at most the number of
variables. -/
theorem algebraicIndependent_psum {n : ℕ} (hn : n ≤ Fintype.card σ)
    (hR : IsRegular (n.factorial : R)) :
    AlgebraicIndependent R fun i : Fin n ↦ psum σ R (i + 1) := by
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q hpq
  apply psumAlgHom_injective hn hR
  apply Subtype.ext
  simpa [psumAlgHom_apply] using hpq

/-- **The power sums do not generate over `ℤ`**: in two variables, `e₂ = (p₁² - p₂) / 2` does not
lie in the subring `ℤ[p₁, p₂]`. Macdonald, I, (2.12), p. 24. -/
theorem esymm_two_notMem_adjoin_psum :
    esymm (Fin 2) ℤ 2 ∉ Algebra.adjoin ℤ {psum (Fin 2) ℤ 1, psum (Fin 2) ℤ 2} := by
  -- The values at `(1, 1)` and `(0, 0)` agree modulo `2` on `p₁` and `p₂`, but not on `e₂`.
  set φ₁ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ZMod 2 := aeval fun _ ↦ 1
  set φ₀ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ZMod 2 := aeval fun _ ↦ 0
  have hp₁ (k : ℕ) : φ₁ (psum (Fin 2) ℤ k) = 0 := by
    simp only [φ₁, psum, Fin.sum_univ_two, map_add, map_pow, aeval_X, one_pow]
    decide
  have hp₀ (k : ℕ) (hk : k ≠ 0) : φ₀ (psum (Fin 2) ℤ k) = 0 := by
    simp [φ₀, psum, hk]
  have hle : Algebra.adjoin ℤ {psum (Fin 2) ℤ 1, psum (Fin 2) ℤ 2} ≤ AlgHom.equalizer φ₁ φ₀ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (rfl | rfl)
    · exact (hp₁ 1).trans (hp₀ 1 one_ne_zero).symm
    · exact (hp₁ 2).trans (hp₀ 2 two_ne_zero).symm
  intro h
  have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by decide
  have h₁ : φ₁ (esymm (Fin 2) ℤ 2) = 1 := by simp [φ₁, esymm, h2]
  have h₀ : φ₀ (esymm (Fin 2) ℤ 2) = 0 := by simp [φ₀, esymm, h2]
  have h₁₀ : φ₁ (esymm (Fin 2) ℤ 2) = φ₀ (esymm (Fin 2) ℤ 2) := hle h
  rw [h₁, h₀] at h₁₀
  exact absurd h₁₀ (by decide)

end TauCeti
