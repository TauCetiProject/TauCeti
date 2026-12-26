/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Matrix.Coordinates
import TauCeti.RingTheory.Nilpotent.NewtonPolyPow
import Mathlib.Algebra.CharP.Reduced
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial characters of unipotent subgroups

In characteristic zero, a polynomial on the powers of a unipotent matrix gives a
polynomial in the exponent. For a character, the values at opposite powers multiply
to one. Both polynomials must therefore be constant. In characteristic `p > 0`, a
power of `p` sends the unipotent matrix to the identity and the field has no nontrivial roots of
unity of that order.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362.
-/

public section

open TauCeti

open MvPolynomial Set
open scoped Polynomial

namespace TauCeti

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Over a field of characteristic zero, a polynomial in the matrix entries of the
natural powers of a unipotent image is a polynomial in the exponent. -/
theorem exists_polynomial_eval_unipotent_pow {M : Type*} [Monoid M] [CharZero K]
    {ρ : M →* Matrix.GeneralLinearGroup ι K} {u : M}
    (hu : IsNilpotent ((ρ u).val - 1)) (p : MvPolynomial (ι × ι) K) :
    ∃ q : K[X], ∀ n : ℕ, q.eval (n : K) = eval (matrixCoordinates ρ (u ^ n)) p := by
  obtain ⟨d, hd⟩ := hu
  let F (ij : ι × ι) := newtonPolyPow d (ρ u).val (Matrix.entryAddMonoidHom K ij.1 ij.2)
  refine ⟨MvPolynomial.aeval F p, fun n ↦ ?_⟩
  have hC : (Polynomial.evalRingHom (n : K)).comp Polynomial.C = RingHom.id K := by ext; simp
  have hF : (fun s ↦ Polynomial.eval (n : K) (F s)) = matrixCoordinates ρ (u ^ n) := by
    ext ij
    rw [matrixCoordinates_def, map_pow, Units.val_pow_eq_pow_val]
    exact eval_newtonPolyPow_natCast hd (Matrix.entryAddMonoidHom K ij.1 ij.2) n
  rw [MvPolynomial.aeval_def, Polynomial.algebraMap_eq, MvPolynomial.polynomial_eval_eval₂, hC,
    MvPolynomial.eval₂_id, hF]

variable {G : Type*} [Group G] {ρ : G →* Matrix.GeneralLinearGroup ι K}

/-- A polynomial that is multiplicative on a unipotent subgroup and
takes the value one at the identity is constant on the subgroup. -/
theorem eval_eq_one_of_unipotent_character {U : Subgroup G}
    (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) {p : MvPolynomial (ι × ι) K}
    (h1 : eval (matrixCoordinates ρ 1) p = 1)
    (hm : ∀ x ∈ U, ∀ u ∈ U, eval (matrixCoordinates ρ (x * u)) p =
      eval (matrixCoordinates ρ x) p * eval (matrixCoordinates ρ u) p)
    {u : G} (hu : u ∈ U) : eval (matrixCoordinates ρ u) p = 1 := by
  rcases CharP.exists' K with hz | ⟨l, hl, hchar⟩
  · obtain ⟨q, hq⟩ := exists_polynomial_eval_unipotent_pow (hn u hu) p
    obtain ⟨r, hr⟩ := exists_polynomial_eval_unipotent_pow (hn u⁻¹ (U.inv_mem hu)) p
    have he : q * r = 1 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
      rintro _ ⟨n, rfl⟩
      rw [Set.mem_ofPred_eq]
      rw [Polynomial.eval_mul, hq, hr, ← hm _ (U.pow_mem hu n) _ (U.pow_mem (U.inv_mem hu) n),
        inv_pow, mul_inv_cancel, h1, Polynomial.eval_one]
    have hc := Polynomial.eq_C_of_natDegree_eq_zero
      (Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one r he))
    have hq₀ := hq 0
    have hq₁ := hq 1
    rw [hc, Polynomial.eval_C, pow_zero, h1] at hq₀
    rw [hc, Polynomial.eval_C, pow_one] at hq₁
    exact hq₁.symm.trans hq₀
  obtain ⟨n, hn⟩ := hn u hu
  have hpow : (ρ u).val ^ (l ^ n) = 1 := by
    cases isEmpty_or_nonempty ι with
    | inl h => exact Subsingleton.elim _ _
    | inr h =>
      have he := pow_eq_zero_of_le (Nat.lt_pow_self hl.out.one_lt).le hn
      rw [sub_pow_char_pow_of_commute l n (Commute.one_right _), one_pow] at he
      exact sub_eq_zero.mp he
  have hmul (k : ℕ) : eval (matrixCoordinates ρ (u ^ k)) p =
      eval (matrixCoordinates ρ u) p ^ k := by
    induction k with
    | zero => rw [pow_zero, h1, pow_zero]
    | succ k ih => rw [pow_succ, hm _ (U.pow_mem hu _) _ hu, ih, pow_succ]
  have he : ρ (u ^ (l ^ n)) = ρ 1 := by
    rw [map_pow, map_one]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, hpow, Units.val_one])
  apply iterateFrobenius_inj K l n
  rw [iterateFrobenius_def, ← hmul, map_one]
  simpa only [matrixCoordinates_def, he] using h1

end TauCeti
