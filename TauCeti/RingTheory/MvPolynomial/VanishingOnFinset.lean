/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Low-degree polynomials vanishing on a finite set

Evaluation at the points of a finite set `S ⊆ Kⁿ` is a linear map from any space of polynomials
to `K^S`, of dimension `#S`. When the space of polynomials has larger dimension, this map has a
nonzero kernel: some nonzero polynomial of the space vanishes at every point of `S`. This is the
first step of the polynomial method in combinatorics: a small configuration lies on the zero set
of a polynomial of low degree. Applied to the polynomials of total degree at most `b`, of
dimension `(b + n choose n)`, and to the homogeneous ones of degree `b`, of dimension
`(b + n - 1 choose n - 1)`, it gives the two forms used in Dvir's bounds for Kakeya sets over
finite fields and in the proof of the joints theorem.

## Main results

* `Submodule.exists_ne_zero_mem_eval_eq_zero`: a space of polynomials of finite dimension larger
  than `#S` contains a nonzero polynomial vanishing on `S`.
* `Finset.exists_ne_zero_totalDegree_le_eval_eq_zero`: if `#S < (b + n choose n)`, a nonzero
  polynomial of total degree at most `b` vanishes on `S`.
* `TauCeti.exists_isHomogeneous_ne_zero_eval_eq_zero`: if `n ≥ 1` and
  `#S < (b + n - 1 choose n - 1)`, a nonzero homogeneous polynomial of degree `b` vanishes on `S`.

## References

* H. Kaplan, M. Sharir, E. Shustin, *On lines and joints*, Discrete Comput. Geom. 44 (2010),
  Proposition 2.
* Z. Dvir, *On the size of Kakeya sets in finite fields*, J. Amer. Math. Soc. 22 (2009), proof of
  Theorem 2.
-/

public section

open MvPolynomial Finset

variable {σ K : Type*} [Field K]

namespace Submodule

/-- A space `V` of polynomials whose dimension exceeds the size of a finite set
`S` of points contains a nonzero polynomial vanishing at every point of `S`. -/
theorem exists_ne_zero_mem_eval_eq_zero (V : Submodule K (MvPolynomial σ K))
    (S : Finset (σ → K)) (hS : #S < Module.finrank K V) :
    ∃ P ∈ V, P ≠ 0 ∧ ∀ x ∈ S, eval x P = 0 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  let f : V →ₗ[K] S → K :=
    LinearMap.pi fun x ↦ (aeval (x : σ → K)).toLinearMap ∘ₗ V.subtype
  have hker : LinearMap.ker f ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rwa [Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe])
  obtain ⟨⟨P, hPV⟩, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨P, hPV, fun h ↦ hP0 (Subtype.ext h), fun x hx ↦ ?_⟩
  simpa [f, aeval_eq_eval] using congrFun (LinearMap.mem_ker.mp hP) ⟨x, hx⟩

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

end Finset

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
