/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Krull dimension and independent sets of variables

Let `J` be an ideal of a polynomial ring `k[X_i : i ∈ σ]` over a field. A set `T` of variables is
*independent modulo `J`* if no nonzero member of `J` involves only the variables in `T`,
equivalently if the classes of the variables in `T` are algebraically independent in `k[X] ⧸ J`.
For finite `σ` the Krull dimension of `k[X] ⧸ J` is the largest size of an independent set of
variables.

Both bounds are known for arbitrary finitely generated algebras: algebraically independent elements
bound the dimension from below (`AlgebraicIndependent.natCard_le_ringKrullDim`), and the dimension
is attained by algebraically independent members of any generating set
(`TauCeti.exists_algebraicIndependent_of_le_ringKrullDim`), here by classes of variables.

## Main results

* `Ideal.algebraicIndependent_mk_X_iff`: the classes of a family of distinct variables are
  algebraically independent modulo `J` if and only if no nonzero member of `J` involves only these
  variables.
* `Ideal.natCast_le_ringKrullDim_mvPolynomial_quotient_iff`: `n ≤ dim k[X] ⧸ J` if and only if
  some set of `n` variables is independent modulo `J`.
* `Ideal.ringKrullDim_mvPolynomial_quotient_eq_iSup`: `dim k[X] ⧸ J` is the supremum of the sizes
  of the sets of variables independent modulo `J`.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer UTM, 2015,
  §9.5, Corollary 4, p. 509.
* The criterion for independence is adapted from B. Braams, `lean-POLY`
  (<https://github.com/bjbraams/lean-POLY>), `POLY/Groebner/KrullDimension.lean`.
-/

public section

open MvPolynomial

namespace Ideal

variable {σ : Type*}

/-- Let `j` be an injective family of indices of variables. The classes of the variables `X (j i)`
in `R[X] ⧸ J` are algebraically independent over `R` if and only if no nonzero member of `J`
involves only these variables. -/
theorem algebraicIndependent_mk_X_iff {ι R : Type*} [CommRing R] (J : Ideal (MvPolynomial σ R))
    {j : ι → σ} (hj : Function.Injective j) :
    AlgebraicIndependent R (fun i ↦ Ideal.Quotient.mk J (X (j i))) ↔
      ∀ p ∈ J, (p.vars : Set σ) ⊆ Set.range j → p = 0 := by
  have key (q : MvPolynomial ι R) :
      aeval (fun i ↦ Ideal.Quotient.mk J (X (j i))) q = 0 ↔ rename j q ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R, rename_eq_aeval,
      comp_aeval_apply]
    simp only [Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  simp only [algebraicIndependent_iff, key]
  refine ⟨fun h p hp hpj ↦ ?_, fun h q hq ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range p j hj hpj
    rw [h q hp, map_zero]
  · classical
    refine (rename_eq_zero_iff_of_injective _ hj).1 (h _ hq fun i hi ↦ ?_)
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ q hi)
    exact Set.mem_range_self l

variable {k : Type*} [Field k] [Finite σ]

/-- **Dimension and independent variables.** For an ideal `J` of a polynomial ring in finitely many
variables over a field, the Krull dimension of `k[X] ⧸ J` is at least `n` if and only if there is a
set of `n` variables such that no nonzero member of `J` involves only these variables. For `J = ⊤`
both sides fail for every `n`. -/
theorem natCast_le_ringKrullDim_mvPolynomial_quotient_iff (J : Ideal (MvPolynomial σ k)) {n : ℕ} :
    (n : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ k ⧸ J) ↔
      ∃ T : Finset σ, T.card = n ∧ ∀ p ∈ J, p.vars ⊆ T → p = 0 := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x, hx, hind⟩ := TauCeti.exists_algebraicIndependent_of_le_ringKrullDim k
      J.adjoin_range_quotient_mk_X_eq_top h
    choose j hj using hx
    obtain rfl := funext hj
    have hinj : Function.Injective j := fun a b hab ↦ hind.injective (by simp only [hab])
    refine ⟨Finset.univ.map ⟨j, hinj⟩, by simp, fun p hp hpT ↦ ?_⟩
    exact (J.algebraicIndependent_mk_X_iff hinj).1 hind p hp
      (by simpa using Finset.coe_subset.2 hpT)
  · rintro ⟨T, rfl, hT⟩
    have := ((J.algebraicIndependent_mk_X_iff (Subtype.val_injective (p := (· ∈ T)))).2
      (by simpa using hT)).natCard_le_ringKrullDim
    simpa using this

/-- **Dimension and independent variables.** For an ideal `J` of a polynomial ring in finitely many
variables over a field, the Krull dimension of `k[X] ⧸ J` is the largest size of a set `T` of
variables such that no nonzero member of `J` involves only variables in `T`. For `J = ⊤` there is
no such set, and both sides are `⊥`. -/
theorem ringKrullDim_mvPolynomial_quotient_eq_iSup (J : Ideal (MvPolynomial σ k)) :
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
