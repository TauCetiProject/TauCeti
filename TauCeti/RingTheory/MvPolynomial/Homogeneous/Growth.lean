/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Dimension
import TauCeti.Analysis.Polynomial.Basic
import TauCeti.Data.Finsupp.LowerSet
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous
import TauCeti.RingTheory.Polynomial.HilbertPoly

/-!
# Krull dimension and growth of the Hilbert function

For a homogeneous ideal in a polynomial ring over a field, the Krull dimension of the
quotient is one more than the degree of its Hilbert polynomial when this polynomial is
nonzero. The polynomial vanishes exactly when the ideal contains a power of the ideal
of the variables.

The upper bound on the Hilbert function complements `Ideal.multichoose_le_hilbertFunction`.
By `MonomialOrder.finrank_map_weightedHomogeneousSubmodule` we can count standard monomials.
Every coordinate subspace of standard monomials gives independent variables in the quotient,
so its dimension is bounded by the Krull dimension. Finitely many translates of such
subspaces cover the standard monomials.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., §9.3,
  Theorem 11 and Exercise 15(a).
* The Stacks Project, Lemma 10.117.1 (Tag 00P6).
* B. Braams, `lean-POLY`, `POLY/Groebner/HilbertPolynomial.lean` and
  `POLY/Groebner/KrullDimension.lean`, for related results.
-/

public section

open MvPolynomial Filter

namespace Ideal

variable {σ k : Type*} [Field k] [Finite σ] {I : Ideal (MvPolynomial σ k)}
  {P : Polynomial ℚ}

/-- Vanishing in degree `s` means the ideal contains the `s`th power of the ideal of the
variables. This holds even if the ideal is not homogeneous. -/
theorem hilbertFunction_eq_zero_iff_pow_idealOfVars_le {s : ℕ} :
    I.hilbertFunction s = 0 ↔ idealOfVars σ k ^ s ≤ I := by
  rw [hilbertFunction_eq_zero_iff]
  constructor
  · rw [pow_idealOfVars_eq_span, span_le]
    rintro h _ ⟨d, hd, rfl⟩
    exact h _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial 1 hd))
  · intro h p hp
    apply h
    rw [mem_pow_idealOfVars_iff']
    exact fun _ hd ↦ ((mem_homogeneousSubmodule _ _).mp hp).coeff_eq_zero hd.ne

/-- A polynomial agreeing eventually with the Hilbert function vanishes identically
exactly when some power of the ideal of the variables lies in `I`. -/
theorem hilbertPolynomial_eq_zero_iff
    (hP : ∀ᶠ s in atTop, (I.hilbertFunction s : ℚ) = P.eval (s : ℚ)) :
    P = 0 ↔ ∃ r : ℕ, idealOfVars σ k ^ r ≤ I := by
  constructor
  · rintro rfl
    obtain ⟨s, hs⟩ := hP.exists
    exact ⟨s, hilbertFunction_eq_zero_iff_pow_idealOfVars_le.mp (by simpa using hs)⟩
  · rintro ⟨r, hr⟩
    apply hilbertPolynomial_eq_of_eventually_eq hP
    filter_upwards [eventually_ge_atTop r] with s hs
    rw [hilbertFunction_eq_zero_iff_pow_idealOfVars_le.mpr ((pow_le_pow_right hs).trans hr),
      Nat.cast_zero, Polynomial.eval_zero]

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace IsHomogeneous

/-- In dimension at most `n`, the Hilbert function of a homogeneous quotient is eventually
bounded by a fixed multiple of the Hilbert function of a polynomial ring in `n` variables. -/
theorem exists_eventually_hilbertFunction_le_mul_multichoose
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) {n : ℕ}
    (hn : ringKrullDim (MvPolynomial σ k ⧸ I) ≤ n) :
    ∃ C : ℕ, ∀ᶠ s in atTop, I.hilbertFunction s ≤ C * n.multichoose s := by
  let := (exists_wellFoundedGT σ).choose
  have := (exists_wellFoundedGT σ).choose_spec
  let m : MonomialOrder σ := MonomialOrder.lex
  have hdim (T : Set σ) (hT : {d : σ →₀ ℕ | ↑d.support ⊆ T} ⊆ m.standardMonomials I) :
      T.ncard ≤ n := by
    have hle : (T.ncard : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ k ⧸ I) := by
      refine I.natCast_le_ringKrullDim_mvPolynomial_quotient_iff.mpr ⟨T, rfl, ?_⟩
      intro p hp hvars
      by_contra hp0
      have hstd : m.degree p ∈ m.standardMonomials I :=
        hT ((Finset.coe_subset.mpr (support_subset_vars_of_mem_support
          (m.degree_mem_support hp0))).trans hvars)
      exact MonomialOrder.mem_standardMonomials_iff.mp hstd p hp hp0 le_rfl
    exact_mod_cast hle.trans hn
  obtain ⟨C, hC⟩ := (m.isLowerSet_standardMonomials I)
    |>.exists_eventually_ncard_inter_setOf_degree_eq_le_mul_multichoose hdim
  refine ⟨C, ?_⟩
  filter_upwards [hC] with s hs
  rw [hilbertFunction_def, TauCeti.GradedAlgebra.quotientPiece_def,
    ← weightedHomogeneousSubmodule_one, m.finrank_map_weightedHomogeneousSubmodule
      (isHomogeneous_weightedHomogeneousSubmodule_one_iff.mpr hI),
    Nat.card_coe_set_eq, Pi.one_def, ← Finsupp.degree_eq_weight_one]
  exact hs

/-- The Krull dimension of a homogeneous quotient is at most `n` exactly when its
Hilbert polynomial has degree strictly less than `n`, with the zero polynomial of
degree `⊥`. -/
theorem ringKrullDim_quotient_le_iff_degree_hilbertPolynomial_lt
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (hP : ∀ᶠ s in atTop, (I.hilbertFunction s : ℚ) = P.eval (s : ℚ)) {n : ℕ} :
    ringKrullDim (MvPolynomial σ k ⧸ I) ≤ n ↔ P.degree < (n : WithBot ℕ) := by
  refine ⟨fun hn ↦ ?_, I.ringKrullDim_quotient_le_of_degree_hilbertPolynomial_lt hP⟩
  obtain ⟨C, hC⟩ := hI.exists_eventually_hilbertFunction_le_mul_multichoose hn
  refine lt_of_le_of_lt ?_ ((Polynomial.degree_smul_le (C : ℚ) _).trans_lt
    (Polynomial.degree_hilbertPoly_lt (1 : Polynomial ℚ) n))
  apply Polynomial.degree_le_of_eventually_norm_eval_natCast_le
  filter_upwards [hP, hC, hilbertPolynomial_bot (σ := Fin n) (k := k)] with s hs hle hbot
  simp only [hilbertFunction_bot, Fintype.card_fin] at hbot
  rw [Polynomial.eval_smul, smul_eq_mul, ← hs, ← hbot, ← Nat.cast_mul]
  simpa only [← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast, Nat.cast_le] using hle

/-- **Dimension theorem for the Hilbert polynomial.** A homogeneous quotient with nonzero
Hilbert polynomial has Krull dimension one more than the degree of that polynomial. -/
theorem ringKrullDim_quotient_eq_natDegree_hilbertPolynomial_add_one
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (hP : ∀ᶠ s in atTop, (I.hilbertFunction s : ℚ) = P.eval (s : ℚ)) (hP0 : P ≠ 0) :
    ringKrullDim (MvPolynomial σ k ⧸ I) = (P.natDegree + 1 : ℕ) := by
  apply le_antisymm
  · rw [hI.ringKrullDim_quotient_le_iff_degree_hilbertPolynomial_lt hP,
      Polynomial.degree_eq_natDegree hP0]
    exact_mod_cast Nat.lt_succ_self P.natDegree
  · rw [Nat.cast_add, Nat.cast_one, ENat.WithBot.add_one_le_iff, ← not_le,
      hI.ringKrullDim_quotient_le_iff_degree_hilbertPolynomial_lt hP,
      Polynomial.degree_eq_natDegree hP0]
    exact lt_irrefl _

end IsHomogeneous

end Ideal
