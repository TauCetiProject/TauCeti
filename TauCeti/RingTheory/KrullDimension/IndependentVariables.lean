/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.MvPolynomial.Quotient.Variables
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Krull dimension and independent sets of variables

Let `J` be an ideal of a polynomial ring `k[X_i : i ∈ σ]` over a field. A set `T` of variables is
*independent modulo `J`* if no nonzero member of `J` involves only the variables in `T`,
equivalently if the classes of the variables in `T` are algebraically independent in `k[X] ⧸ J`.
For finite-type quotients the Krull dimension is the supremum of the sizes of independent sets.
For proper ideals this supremum is attained. For the zero quotient it is `⊥`.

In nontrivial finitely generated algebras, algebraically independent elements
bound the dimension from below (`AlgebraicIndependent.natCard_le_ringKrullDim`), and the dimension
is attained by algebraically independent members of any generating set
(`TauCeti.exists_algebraicIndependent_of_le_ringKrullDim`), here by classes of variables.

## Main results for finite-type quotients

* `Ideal.natCast_le_ringKrullDim_mvPolynomial_quotient_iff`: `n ≤ dim k[X] ⧸ J` if and only if
  some set of `n` variables is independent modulo `J`.
* `Ideal.ringKrullDim_mvPolynomial_quotient_eq_iSup`: `dim k[X] ⧸ J` is the supremum of the sizes
  of the sets of variables independent modulo `J`.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer UTM, 2015,
  §9.5, Corollary 4, p. 509.
-/

public section

open MvPolynomial

namespace Ideal

variable {σ : Type*}

variable {k : Type*} [Field k]

/-- A dimension lower bound gives independent variables in any polynomial presentation. -/
theorem exists_independent_variables_of_le_ringKrullDim (J : Ideal (MvPolynomial σ k)) {n : ℕ}
    (h : (n : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ k ⧸ J)) :
    ∃ T : Finset σ, T.card = n ∧ ∀ p ∈ J, p.vars ⊆ T → p = 0 := by
  classical
  obtain ⟨x, hx, hind⟩ := TauCeti.exists_algebraicIndependent_of_le_ringKrullDim k
    J.adjoin_range_quotient_mk_X_eq_top h
  choose j hj using hx
  obtain rfl := funext hj
  have hinj : Function.Injective j := fun a b hab ↦ hind.injective (by simp only [hab])
  refine ⟨Finset.univ.map ⟨j, hinj⟩, by simp, fun p hp hpT ↦ ?_⟩
  exact (J.algebraicIndependent_mk_X_iff hinj).1 hind p hp
    (by simpa using Finset.coe_subset.2 hpT)

/-- **Dimension and independent variables.** For `J` with finite-type quotient over a field,
the Krull dimension of `k[X] ⧸ J` is at least `n` if and only if there is a
set of `n` variables such that no nonzero member of `J` involves only these variables. For `J = ⊤`
both sides fail for every `n`. -/
theorem natCast_le_ringKrullDim_mvPolynomial_quotient_iff (J : Ideal (MvPolynomial σ k))
    [Algebra.FiniteType k (MvPolynomial σ k ⧸ J)] {n : ℕ} :
    (n : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ k ⧸ J) ↔
    ∃ T : Finset σ, T.card = n ∧ ∀ p ∈ J, p.vars ⊆ T → p = 0 := by
  classical
  refine ⟨J.exists_independent_variables_of_le_ringKrullDim, ?_⟩
  rintro ⟨T, rfl, hT⟩
  have := ((J.algebraicIndependent_mk_X_iff (Subtype.val_injective (p := (· ∈ T)))).2
      (by simpa using hT)).natCard_le_ringKrullDim
  simpa using this

/-- **Dimension and independent variables.** For `J` with finite-type quotient over a field,
the Krull dimension of `k[X] ⧸ J` is the supremum of the sizes of sets `T` of
variables such that no nonzero member of `J` involves only variables in `T`. For `J = ⊤` there is
no such set, and both sides are `⊥`. -/
theorem ringKrullDim_mvPolynomial_quotient_eq_iSup (J : Ideal (MvPolynomial σ k))
    [Algebra.FiniteType k (MvPolynomial σ k ⧸ J)] :
    ringKrullDim (MvPolynomial σ k ⧸ J) =
      ⨆ T : {T : Finset σ // ∀ p ∈ J, p.vars ⊆ T → p = 0}, (T.val.card : WithBot ℕ∞) := by
  refine le_antisymm ?_ (iSup_le fun T ↦
    J.natCast_le_ringKrullDim_mvPolynomial_quotient_iff.2 ⟨T, rfl, T.property⟩)
  -- The dimension is `⊥` or a natural number `n`, which is attained by a set of `n` variables.
  have htop := TauCeti.ringKrullDim_lt_top_of_finiteType k (MvPolynomial σ k ⧸ J)
  induction h : ringKrullDim (MvPolynomial σ k ⧸ J) using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe d =>
    lift d to ℕ using by rintro rfl; exact htop.ne h
    obtain ⟨T, rfl, hT⟩ := J.natCast_le_ringKrullDim_mvPolynomial_quotient_iff.1 h.ge
    exact le_iSup (fun T : {T : Finset σ // ∀ p ∈ J, p.vars ⊆ T → p = 0} ↦
      (T.val.card : WithBot ℕ∞)) ⟨T, hT⟩

end Ideal
