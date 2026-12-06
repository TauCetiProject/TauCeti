/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Basic

/-!
# Iterated divided differences along a chain of variables

For an injective chain of variables `v 0, v 1, …, v k`, `TauCeti.demazureChain R v` applies the
divided differences `∂_(v 0, v 1)`, `∂_(v 1, v 2)`, …, `∂_(v (k-1), v k)` in this order. It is
the polynomial operator of the crossing word `d_(k-1) ⋯ d_1 d_0` in the nilHecke algebra, and it
computes the classical iterated divided difference of a one-variable polynomial.

The main computation is that this operator sends `X (v 0) ^ j` to zero for `j < k` and
`X (v 0) ^ k` to one. Consequently it sends a one-variable polynomial `g (X (v 0))` of degree at
most `k` to the constant `g.coeff k`. In particular a monic polynomial of degree `k` becomes one;
this is the polynomial step in the vanishing of cyclotomic nilHecke algebras of level below the
number of strands. Everything holds over an arbitrary commutative ring.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the use of divided differences of dot
  polynomials in the finiteness of cyclotomic quotients.
* A. Lascoux, *Symmetric functions and combinatorial operators on polynomials*, CBMS Regional
  Conference Series in Mathematics 99 (2003), for iterated divided differences of powers of one
  variable.
-/

public section

namespace TauCeti

open MvPolynomial Finset

variable {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]

/-- Divided differences depend only on the two variables, so equal pairs of variables give the
same operator. This transports divided differences between different descriptions of the same
indices. -/
theorem demazure_congr {i i' j j' : σ} (hi : i = i') (hj : j = j') (h : i ≠ j) (h' : i' ≠ j') :
    demazure R h = demazure R h' := by
  subst hi hj
  rfl

variable (R) in
/-- The iterated divided difference along an injective chain of variables `v 0, …, v k`. It
applies `∂_(v 0, v 1)` first and `∂_(v (k-1), v k)` last; on a single variable it is the
identity. -/
noncomputable def demazureChain : {k : ℕ} → (Fin (k + 1) ↪ σ) →
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R
  | 0, _ => LinearMap.id
  | _ + 1, v => demazureChain ((Fin.succEmb _).trans v) ∘ₗ
      demazure R (v.injective.ne zero_ne_one)

/-- A chain of one variable applies no divided difference. -/
@[simp]
theorem demazureChain_zero (v : Fin 1 ↪ σ) : demazureChain R v = LinearMap.id := (rfl)

/-- A chain starts with the divided difference in its first two variables and continues along
the remaining variables. -/
theorem demazureChain_succ {k : ℕ} (v : Fin (k + 2) ↪ σ) :
    demazureChain R v = demazureChain R ((Fin.succEmb _).trans v) ∘ₗ
      demazure R (v.injective.ne zero_ne_one) := (rfl)

/-- The pointwise form of `demazureChain_succ`. -/
theorem demazureChain_succ_apply {k : ℕ} (v : Fin (k + 2) ↪ σ) (f : MvPolynomial σ R) :
    demazureChain R v f = demazureChain R ((Fin.succEmb _).trans v)
      (demazure R (v.injective.ne zero_ne_one) f) := (rfl)

/-- A set of polynomials stable under each divided difference of consecutive variables of the
chain is stable under the iterated divided difference. -/
theorem demazureChain_mem {k : ℕ} (v : Fin (k + 1) ↪ σ) {S : Set (MvPolynomial σ R)}
    (hS : ∀ (i : Fin k) (f : MvPolynomial σ R), f ∈ S →
      demazure R (v.injective.ne (Fin.castSucc_lt_succ (i := i)).ne) f ∈ S)
    {f : MvPolynomial σ R} (hf : f ∈ S) : demazureChain R v f ∈ S := by
  induction k generalizing f with
  | zero => simpa using hf
  | succ k ih =>
    rw [demazureChain_succ_apply]
    refine ih _ (fun i g hg ↦ hS i.succ g hg) ?_
    have h0 := hS 0 f hf
    rwa [demazure_congr (i' := v 0) (j' := v 1) (by simp) (by simp) _
      (v.injective.ne zero_ne_one)] at h0

/-- Factors fixed by every transposition of consecutive chain variables pass through the
iterated divided difference. -/
theorem demazureChain_mul_of_rename_eq {k : ℕ} (v : Fin (k + 1) ↪ σ)
    {c : MvPolynomial σ R}
    (hc : ∀ i : Fin k, rename (Equiv.swap (v i.castSucc) (v i.succ)) c = c)
    (f : MvPolynomial σ R) : demazureChain R v (c * f) = c * demazureChain R v f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hc0 : rename (Equiv.swap (v 0) (v 1)) c = c := by simpa using hc 0
    rw [demazureChain_succ_apply, demazureChain_succ_apply, demazure_mul_of_rename_eq _ hc0]
    exact ih _ (fun i ↦ by simpa using hc i.succ) _

/-- Powers of a variable outside the chain pass through the iterated divided difference. -/
theorem demazureChain_X_pow_mul {k : ℕ} (v : Fin (k + 1) ↪ σ) {b : σ}
    (hb : ∀ i, v i ≠ b) (m : ℕ) (f : MvPolynomial σ R) :
    demazureChain R v (X b ^ m * f) = X b ^ m * demazureChain R v f := by
  refine demazureChain_mul_of_rename_eq v (fun i ↦ ?_) f
  rw [map_pow, rename_X, Equiv.swap_apply_of_ne_of_ne (hb _).symm (hb _).symm]

/-- The iterated divided difference of a power of the first variable, of exponent at most the
length of the chain: it is one in top degree and zero below. -/
theorem demazureChain_X_pow_of_le {k : ℕ} (v : Fin (k + 1) ↪ σ) {j : ℕ} (hj : j ≤ k) :
    demazureChain R v (X (v 0) ^ j) = if j = k then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp
  | succ k ih =>
    set w : Fin (k + 1) ↪ σ := (Fin.succEmb _).trans v
    have hw : ∀ i, w i ≠ v 0 := fun i h ↦ Fin.succ_ne_zero i (v.injective h)
    have hw0 : w 0 = v 1 := (rfl)
    rw [demazureChain_succ_apply, demazure_X_left_pow, map_sum]
    rw [Finset.sum_congr rfl fun a _ ↦ by
      rw [demazureChain_X_pow_mul w hw, ← hw0, ih w (j := j - 1 - a) (by omega)]]
    by_cases hjk : j = k + 1
    · subst hjk
      rw [Finset.sum_eq_single 0 (fun a ha ha0 ↦ by
        simp only [mem_range] at ha
        simp [show k - a ≠ k by omega]) (by simp)]
      simp
    · simp only [hjk, ite_false]
      exact Finset.sum_eq_zero fun a ha ↦ by
        simp only [mem_range] at ha
        simp [show j - 1 - a ≠ k by omega]

/-- The iterated divided difference of a power of the first variable vanishes below the length
of the chain. -/
theorem demazureChain_X_pow_of_lt {k : ℕ} (v : Fin (k + 1) ↪ σ) {j : ℕ} (hj : j < k) :
    demazureChain R v (X (v 0) ^ j) = 0 := by
  simp [demazureChain_X_pow_of_le v hj.le, hj.ne]

/-- The iterated divided difference sends the power of the first variable equal to the length
of the chain to one. -/
@[simp]
theorem demazureChain_X_pow_self {k : ℕ} (v : Fin (k + 1) ↪ σ) :
    demazureChain R v (X (v 0) ^ k) = 1 := by
  simp [demazureChain_X_pow_of_le v le_rfl]

/-- A one-variable polynomial in the first chain variable, of degree at most the length of the
chain, is sent to its coefficient in that degree. -/
theorem demazureChain_aeval_X {k : ℕ} (v : Fin (k + 1) ↪ σ) {g : Polynomial R}
    (hg : g.natDegree ≤ k) :
    demazureChain R v (Polynomial.aeval (X (v 0)) g) = C (g.coeff k) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hg), map_sum]
  simp_rw [map_smul]
  rw [Finset.sum_eq_single k
    (fun j hj hjk ↦ by
      rw [demazureChain_X_pow_of_lt v (by simp at hj; omega), smul_zero])
    (by simp)]
  rw [demazureChain_X_pow_self, smul_eq_C_mul, mul_one]

/-- A monic one-variable polynomial in the first chain variable, of degree equal to the length
of the chain, is sent to one. -/
theorem demazureChain_aeval_X_of_monic {k : ℕ} (v : Fin (k + 1) ↪ σ) {g : Polynomial R}
    (hg : g.Monic) (hdeg : g.natDegree = k) :
    demazureChain R v (Polynomial.aeval (X (v 0)) g) = 1 := by
  rw [demazureChain_aeval_X v hdeg.le, ← hdeg, hg.coeff_natDegree, C_1]

end TauCeti
