/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Analysis.Complex.Polynomial.Conjugation
import TauCeti.Data.Multiset.Filter

/-!
# Real factors selected by complex roots

A conjugation-invariant selection of the complex roots of a monic real polynomial partitions
it into two coprime real monic factors. The statement identifies the complex root multisets of
the factors, retaining repeated roots and both roots of a non-real conjugate pair.
-/

public section

namespace Polynomial

open scoped ComplexConjugate

/-- A conjugation-invariant predicate on the complex roots splits a monic real polynomial into
two coprime monic factors with the selected and unselected complex root multisets. -/
theorem Monic.exists_isCoprime_factors_of_conj_invariant {f : ℝ[X]} (hf : f.Monic)
    (P : ℂ → Prop) [DecidablePred P]
    (hP : ∀ z ∈ (f.map (algebraMap ℝ ℂ)).roots, P (starRingEnd ℂ z) ↔ P z) :
    ∃ p q : ℝ[X], p.Monic ∧ q.Monic ∧ IsCoprime p q ∧ p * q = f ∧
      (p.map (algebraMap ℝ ℂ)).roots = (f.map (algebraMap ℝ ℂ)).roots.filter P ∧
      (q.map (algebraMap ℝ ℂ)).roots = (f.map (algebraMap ℝ ℂ)).roots.filter (fun z ↦ ¬ P z) := by
  let fC := f.map (algebraMap ℝ ℂ)
  let s := fC.roots
  have hspl : fC.Splits := IsAlgClosed.splits _
  have hreal : fC.map (starRingEnd ℂ) = fC := by
    ext n
    simp only [fC, coeff_map]
    exact Complex.conj_ofReal (f.coeff n)
  have hs : s.map (starRingEnd ℂ) = s :=
    (hspl.roots_map (starRingEnd ℂ)).symm.trans (congrArg roots hreal)
  obtain ⟨p, hp, hpmap⟩ := exists_monic_map_roots_of_map_conj_eq _
    (Multiset.map_filter_eq_filter_of_map_eq_self hs P hP)
  obtain ⟨q, hq, hqmap⟩ := exists_monic_map_roots_of_map_conj_eq _
    (Multiset.map_filter_eq_filter_of_map_eq_self hs (fun z ↦ ¬ P z)
      fun z hz ↦ not_congr (hP z hz))
  have hrp : (p.map (algebraMap ℝ ℂ)).roots = s.filter P :=
    (congrArg roots hpmap).trans (roots_multiset_prod_X_sub_C _)
  have hrq : (q.map (algebraMap ℝ ℂ)).roots = s.filter (fun z ↦ ¬ P z) :=
    (congrArg roots hqmap).trans (roots_multiset_prod_X_sub_C _)
  refine ⟨p, q, hp, hq, ?_, ?_, hrp, hrq⟩
  · refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ p q).2 fun z ↦ ?_
    by_contra! h
    have h₁ : z ∈ (p.map (algebraMap ℝ ℂ)).roots := by
      rw [mem_roots (hp.map _).ne_zero, IsRoot, eval_map_algebraMap]
      exact h.1
    have h₂ : z ∈ (q.map (algebraMap ℝ ℂ)).roots := by
      rw [mem_roots (hq.map _).ne_zero, IsRoot, eval_map_algebraMap]
      exact h.2
    rw [hrp, Multiset.mem_filter] at h₁
    rw [hrq, Multiset.mem_filter] at h₂
    exact h₂.2 h₁.2
  · apply map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    rw [Polynomial.map_mul, hpmap, hqmap, ← Multiset.prod_add, ← Multiset.map_add,
      Multiset.filter_add_not]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (hf.map _) hspl.natDegree_eq_card_roots.symm

end Polynomial
