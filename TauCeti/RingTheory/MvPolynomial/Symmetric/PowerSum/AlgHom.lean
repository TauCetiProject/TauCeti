/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.AlgHom
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Elementary

/-!
# The power sums as generators

Let `R` be a commutative ring and `σ` a finite type of `N` variables. The power sums
`p₁, …, pₙ` generate the `R`-algebra of symmetric polynomials when `N ≤ n` and `N!` is a unit of
`R`, and they are algebraically independent when `n ≤ N` and `n!` is a non-zero-divisor of `R`, in
particular over `ℤ`. Over `ℤ` they do not generate: in two variables `e₂ = (p₁² - p₂) / 2`.

As for Mathlib's `MvPolynomial.esymmAlgHom`, the statements concern the `R`-algebra homomorphism
`TauCeti.psumAlgHom σ R n` from `R[Y₁, …, Yₙ]` to the symmetric subalgebra with `Yᵢ ↦ pᵢ`. When
`n!` is a unit, Newton's identities `(k + 1) e_{k+1} = ∑_{i + j = k} (-1)ʲ eᵢ p_{j+1}`
(`TauCeti.mul_esymm_succ_eq_sum`) give a triangular change of variables with unit diagonal between
`psumAlgHom` and `esymmAlgHom`. When `n!` is only a non-zero-divisor, injectivity follows by
passing to the localization `R[1/n!]`, into which `R` embeds.

## Main definitions

* `TauCeti.psumAlgHom σ R n`: the homomorphism `R[Y₁, …, Yₙ] → R[x_σ]^{S_σ}`, `Yᵢ ↦ pᵢ`.
* `TauCeti.esymmOfPsum n R k`: `eₖ` written through `Y₁, …, Yₙ`, with `Yᵣ` standing for `pᵣ`, by
  Newton's identities; it is meaningful when `k!` is a unit of `R`.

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

end PsumAlgHom

variable {σ R : Type*} [Fintype σ] [CommRing R]

section Newton

/-- The elementary symmetric polynomials written through the power sums, as elements of
`R[Y₁, …, Yₙ]` with `Yᵣ` standing for `pᵣ`: `E₀ = 1` and
`E_{k+1} = (k + 1)⁻¹ ∑_{i + j = k} (-1)ʲ Eᵢ Y_{j+1}` (Newton's identities solved for `e_{k+1}`),
with `Yᵣ = 0` for `r > n`. The inverse is `Ring.inverse`, which is `0` at a non-unit, so the
recursion describes `eₖ` only when `k!` is a unit of `R`. -/
noncomputable def esymmOfPsum (n : ℕ) (R : Type*) [CommRing R] : ℕ → MvPolynomial (Fin n) R
  | 0 => 1
  | k + 1 => Ring.inverse ((k + 1 : ℕ) : R) •
      ∑ x ∈ (antidiagonal k).attach, (-1) ^ x.val.2 * esymmOfPsum n R x.val.1 *
        varSeq n R (x.val.2 + 1)
decreasing_by exact Finset.Nat.antidiagonal.fst_lt x.property

variable {n : ℕ}

/-- `E₀ = 1`. -/
@[simp]
theorem esymmOfPsum_zero : esymmOfPsum n R 0 = 1 := by
  rw [esymmOfPsum]

/-- Newton's recursion for `TauCeti.esymmOfPsum`, multiplied by `k + 1`, when `k + 1` is a unit
of `R`. -/
theorem natCast_mul_esymmOfPsum_succ {k : ℕ} (hk : IsUnit ((k + 1 : ℕ) : R)) :
    ((k + 1 : ℕ) : MvPolynomial (Fin n) R) * esymmOfPsum n R (k + 1) =
      ∑ x ∈ antidiagonal k, (-1) ^ x.2 * esymmOfPsum n R x.1 * varSeq n R (x.2 + 1) := by
  rw [esymmOfPsum, sum_attach (antidiagonal k)
      (fun x ↦ (-1) ^ x.2 * esymmOfPsum n R x.1 * varSeq n R (x.2 + 1)),
    ← map_natCast (algebraMap R (MvPolynomial (Fin n) R)), ← Algebra.smul_def, smul_smul,
    Ring.mul_inverse_cancel _ hk, one_smul]

/-- The image of `Eₖ` under `Yᵣ ↦ pᵣ` is `eₖ`, for `k ≤ n`, if `n!` is a unit. -/
theorem psumAlgHom_esymmOfPsum (hR : IsUnit (n.factorial : R)) {k : ℕ} (hk : k ≤ n) :
    (psumAlgHom σ R n (esymmOfPsum n R k) : MvPolynomial σ R) = esymm σ R k := by
  set F := (symmetricSubalgebra σ R).val.comp (psumAlgHom σ R n)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · simp
  have hk1 : IsUnit ((k + 1 : ℕ) : R) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial k.succ_pos hk)) hR
  have hu := hk1.map (algebraMap R (MvPolynomial σ R))
  rw [map_natCast] at hu
  refine hu.isRegular.left.eq_iff.mp ?_
  change ((k + 1 : ℕ) : MvPolynomial σ R) * F (esymmOfPsum n R (k + 1)) = _
  have e := mul_esymm_succ_eq_sum σ R k
  rw [← Nat.cast_succ] at e
  rw [e, ← map_natCast F, ← map_mul, natCast_mul_esymmOfPsum_succ hk1, map_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  have hx' := mem_antidiagonal.mp hx
  rw [map_mul, map_mul, map_pow, map_neg, map_one, varSeq_succ_of_lt (by omega)]
  simp only [F, AlgHom.comp_apply, Subalgebra.coe_val, psumAlgHom_X]
  rw [ih x.1 (by omega) (by omega)]

/-- Following the substitution `Yᵣ ↦ Eᵣ` of `R[Y₁, …, Yₙ]` by `Yᵣ ↦ pᵣ` gives `Yᵣ ↦ eᵣ`, if `n!`
is a unit. -/
theorem psumAlgHom_comp_aeval_esymmOfPsum (hR : IsUnit (n.factorial : R)) :
    (psumAlgHom σ R n).comp (aeval (R := R) fun i : Fin n ↦ esymmOfPsum n R (i + 1)) =
      esymmAlgHom σ R n := by
  refine MvPolynomial.algHom_ext fun i ↦ Subtype.ext ?_
  rw [AlgHom.comp_apply, aeval_X, psumAlgHom_esymmOfPsum hR (by omega), esymmAlgHom_apply,
    aeval_X]

/-- If `n!` is a unit, the substitution `Yᵣ ↦ Eᵣ` of `R[Y₁, …, Yₙ]` is surjective: each `Y_{k+1}`
is recovered from `E_{k+1}` and the lower terms. -/
theorem aeval_esymmOfPsum_surjective (hR : IsUnit (n.factorial : R)) :
    Function.Surjective (aeval (R := R) fun i : Fin n ↦ esymmOfPsum n R (i + 1)) := by
  set φ := aeval (R := R) fun i : Fin n ↦ esymmOfPsum n R (i + 1)
  have hE (j : ℕ) (hj : j ≤ n) : esymmOfPsum n R j ∈ φ.range := by
    rcases j with _ | j
    · simp
    · exact ⟨X ⟨j, hj⟩, by simp [φ]⟩
  have hm1 : (-1 : MvPolynomial (Fin n) R) ∈ φ.range := neg_mem φ.range.one_mem
  have hY (k : ℕ) (hk : k ≤ n) : varSeq n R k ∈ φ.range := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    rcases k with _ | k
    · simp
    have h := natCast_mul_esymmOfPsum_succ (n := n)
      (isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial k.succ_pos hk)) hR)
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ'] at h
    simp only [Nat.sub_zero, esymmOfPsum_zero, mul_one] at h
    have hs : ((-1 : MvPolynomial (Fin n) R) ^ k) * (-1) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    set T := ∑ i ∈ range k, (-1) ^ (k - (i + 1)) * esymmOfPsum n R (i + 1) *
      varSeq n R (k - (i + 1) + 1)
    have hk' : varSeq n R (k + 1) =
        (-1) ^ k * (((k + 1 : ℕ) : MvPolynomial (Fin n) R) * esymmOfPsum n R (k + 1) - T) := by
      linear_combination (-(-1 : MvPolynomial (Fin n) R) ^ k) * h - varSeq n R (k + 1) * hs
    rw [hk']
    refine mul_mem (pow_mem hm1 _) (sub_mem (mul_mem (natCast_mem _ _) (hE _ hk))
      (sum_mem fun i hi ↦ ?_))
    rw [mem_range] at hi
    exact mul_mem (mul_mem (pow_mem hm1 _) (hE _ (by omega))) (ih _ (by omega) (by omega))
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  simpa [varSeq_val_add_one] using hY (i + 1) i.isLt

end Newton

/-- `psumAlgHom` commutes with a change of coefficients `f : R →+* S`. -/
theorem map_psumAlgHom {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ}
    (q : MvPolynomial (Fin n) R) :
    map f (psumAlgHom σ R n q : MvPolynomial σ R) = psumAlgHom σ S n (map f q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, Subalgebra.coe_mul, hp, map_X, psumAlgHom_X, psum,
      map_sum, map_pow]

/-- Algebraic independence of the power sums when `n!` is a unit. -/
private theorem psumAlgHom_injective_of_isUnit {n : ℕ} (hn : n ≤ Fintype.card σ)
    (hR : IsUnit (n.factorial : R)) : Function.Injective (psumAlgHom σ R n) := by
  refine Function.Injective.of_comp_right ?_ (aeval_esymmOfPsum_surjective hR)
  rw [← AlgHom.coe_comp, psumAlgHom_comp_aeval_esymmOfPsum hR]
  exact esymmAlgHom_injective R hn

/-- **The power sums are algebraically independent**: over a commutative ring `R` in which `n!`
is a non-zero-divisor, in particular over `ℤ`, if `n` is at most the number of variables, the
homomorphism `Yᵢ ↦ pᵢ` is injective. Over `𝔽₂` it is not (`p₂ = p₁²`). The proof passes to the
localization `R[1/n!]`, into which `R` embeds. Macdonald, I, (2.12), p. 24. -/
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
      (g := aeval (R := R) fun i : Fin (Fintype.card σ) ↦ esymmOfPsum _ R (i + 1)) ?_
    rw [← AlgHom.coe_comp, psumAlgHom_comp_aeval_esymmOfPsum hR]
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
  have hle : Algebra.adjoin ℤ {psum (Fin 2) ℤ 1, psum (Fin 2) ℤ 2} ≤ AlgHom.equalizer φ₁ φ₀ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (rfl | rfl) <;>
      simp only [AlgHom.coe_equalizer, aeval_zero', algebraMap_int_eq, eq_intCast, psum,
        Fin.sum_univ_two, Set.mem_ofPred_eq, map_add, map_pow, aeval_X, one_pow, pow_one,
        constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Int.cast_zero, φ₁, φ₀] <;>
      decide
  intro h
  have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by decide
  have := hle h
  simp only [esymm, h2, sum_singleton, Fin.prod_univ_two, AlgHom.mem_equalizer, map_mul, aeval_X,
    mul_one, mul_zero, φ₁, φ₀] at this
  exact absurd this (by decide)

end TauCeti
