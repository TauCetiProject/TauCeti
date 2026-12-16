/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Order.Filter.AtTopBot.Ring
import TauCeti.LinearAlgebra.FiniteDimensional.Kernel

/-!
# Low-degree polynomials vanishing on a finite set

Over a nontrivial commutative ring `K`, evaluation at the points of a finite set `S ⊆ Kⁿ`
is a linear map from a submodule of polynomials to `K^S`, of rank `#S`. When the submodule
has larger finite rank, some nonzero polynomial in it vanishes on `S`. This gives the first
step of the polynomial method in combinatorics. The polynomials of total degree at most
`b` have rank `(b + n choose n)`. For `n ≥ 1`, the homogeneous ones of degree `b` have rank
`(b + n - 1 choose n - 1)`. These counts give the bounds used in the proofs of Dvir's theorem
on Kakeya sets over finite fields and the joints theorem.

## Main results

* `Submodule.exists_ne_zero_mem_eval_eq_zero`: a submodule of polynomials of finite rank larger
  than `#S` contains a nonzero polynomial vanishing on `S`.
* `Finset.exists_ne_zero_totalDegree_le_eval_eq_zero`: if `#S < (b + n choose n)`, a nonzero
  polynomial of total degree at most `b` vanishes on `S`.
* `Finset.exists_ne_zero_totalDegree_pow_le_eval_eq_zero`: for `n ≥ 1`, one can take the
  total degree `b` to satisfy `b ^ n ≤ n! * #S`.
* `TauCeti.exists_isHomogeneous_ne_zero_eval_eq_zero`: over a field, if `n ≥ 1` and
  `#S < (b + n - 1 choose n - 1)`, a nonzero homogeneous polynomial of degree `b` vanishes on `S`.

## References

* H. Kaplan, M. Sharir, E. Shustin, *On lines and joints*, Discrete Comput. Geom. 44 (2010),
  Proposition 2.
* Z. Dvir, *On the size of Kakeya sets in finite fields*, J. Amer. Math. Soc. 22 (2009), proof of
  Theorem 2.
-/

public section

open MvPolynomial Finset

variable {σ K : Type*}

section CommRing

variable [CommRing K] [Nontrivial K]

namespace Submodule

/-- A submodule `V` of polynomials whose finite rank exceeds the size of a finite set
`S` of points contains a nonzero polynomial vanishing at every point of `S`. -/
theorem exists_ne_zero_mem_eval_eq_zero (V : Submodule K (MvPolynomial σ K))
    (S : Finset (σ → K)) (hS : #S < Module.finrank K V) :
    ∃ P ∈ V, P ≠ 0 ∧ ∀ x ∈ S, eval x P = 0 := by
  obtain ⟨⟨P, hPV⟩, hP, hzero⟩ :=
    TauCeti.exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank
      (fun x : S ↦ (aeval (x : σ → K)).toLinearMap ∘ₗ V.subtype)
      (by simpa [Nat.card_eq_fintype_card] using hS)
  refine ⟨P, hPV, fun h ↦ hP (Subtype.ext h), fun x hx ↦ ?_⟩
  simpa [aeval_eq_eval] using hzero ⟨x, hx⟩

end Submodule

variable [Fintype σ]

namespace Finset

/-- Fewer than `(b + n choose n)` points of `Kⁿ`, where `n = card σ`, are common zeros of a
nonzero polynomial of total degree at most `b`. -/
theorem exists_ne_zero_totalDegree_le_eval_eq_zero (S : Finset (σ → K)) (b : ℕ)
    (hS : #S < (b + Fintype.card σ).choose (Fintype.card σ)) :
    ∃ P : MvPolynomial σ K, P ≠ 0 ∧ P.totalDegree ≤ b ∧ ∀ x ∈ S, eval x P = 0 := by
  obtain ⟨P, hPV, hP0, hPS⟩ := (restrictTotalDegree σ K b).exists_ne_zero_mem_eval_eq_zero S
    (by rwa [TauCeti.finrank_restrictTotalDegree])
  exact ⟨P, hP0, (mem_restrictTotalDegree σ b P).mp hPV, hPS⟩

/-- For `n ≥ 1`, a finite set `S` in `Kⁿ` lies in the zero set of a nonzero polynomial
whose total degree to the power `n` is at most `n! * #S`. -/
theorem exists_ne_zero_totalDegree_pow_le_eval_eq_zero [Nonempty σ] (S : Finset (σ → K)) :
    ∃ P : MvPolynomial σ K, P ≠ 0 ∧
      P.totalDegree ^ Fintype.card σ ≤ (Fintype.card σ).factorial * #S ∧
      ∀ x ∈ S, eval x P = 0 := by
  let n := Fintype.card σ
  have hn : n ≠ 0 := Fintype.card_ne_zero
  obtain ⟨b, -, hb, hnext⟩ := (Filter.tendsto_pow_atTop hn).exists_le_lt_succ
    (a := 0) (x := n.factorial * #S) (by simp [hn])
  have hS : #S < (b + n).choose n := by
    apply Nat.lt_of_mul_lt_mul_left (a := n.factorial)
    rw [← Nat.ascFactorial_eq_factorial_mul_choose]
    exact hnext.trans_le (Nat.pow_succ_le_ascFactorial _ _)
  obtain ⟨P, hp, hdeg, hzero⟩ := S.exists_ne_zero_totalDegree_le_eval_eq_zero b hS
  exact ⟨P, hp, (Nat.pow_le_pow_left hdeg n).trans hb, hzero⟩

end Finset

end CommRing

variable [Field K] [Fintype σ]

namespace TauCeti

/-- For `n = card σ ≥ 1`, fewer than `(b + n - 1 choose n - 1)` points of `Kⁿ` are common zeros
of a nonzero polynomial homogeneous of degree `b`. -/
theorem exists_isHomogeneous_ne_zero_eval_eq_zero (hσ : 1 ≤ Fintype.card σ)
    (S : Finset (σ → K)) (b : ℕ)
    (hS : #S < (b + Fintype.card σ - 1).choose (Fintype.card σ - 1)) :
    ∃ P : MvPolynomial σ K, P ≠ 0 ∧ P.IsHomogeneous b ∧ ∀ x ∈ S, eval x P = 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hσ
  have hdim : n + 1 + b - 1 = b + n := by omega
  have hbound : b + (n + 1) - 1 = b + n := by omega
  obtain ⟨P, hPV, hP0, hPS⟩ := (homogeneousSubmodule σ K b).exists_ne_zero_mem_eval_eq_zero S
    (by
      rw [finrank_homogeneousSubmodule_eq_multichoose, Nat.multichoose_eq, hn, hdim,
        Nat.choose_symm_add]
      rwa [hn, hbound, Nat.add_sub_cancel] at hS)
  exact ⟨P, hP0, (mem_homogeneousSubmodule b P).mp hPV, hPS⟩

end TauCeti
