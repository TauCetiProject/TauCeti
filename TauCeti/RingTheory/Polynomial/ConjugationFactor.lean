/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Real factors selected by complex roots

A conjugation-invariant selection of the complex roots of a monic real polynomial partitions
it into two coprime real monic factors. The statement identifies the complex root multisets of
the factors, retaining repeated roots and both roots of a non-real conjugate pair.
-/

public section

namespace Polynomial

open scoped ComplexConjugate

private theorem exists_map_of_map_conj_eq {p : ℂ[X]}
    (hp : p.map (starRingEnd ℂ) = p) : ∃ q : ℝ[X], q.map (algebraMap ℝ ℂ) = p := by
  let q : ℝ[X] := ∑ i ∈ p.support, monomial i (p.coeff i).re
  refine ⟨q, ?_⟩
  ext n
  have hc : q.coeff n = (p.coeff n).re := by
    classical
    by_cases hn : n ∈ p.support
    · simp [q, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', hn]
    · have hzero : p.coeff n = 0 := notMem_support_iff.1 hn
      simp [q, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', hn, hzero]
  have h := congrArg (fun r : ℂ[X] ↦ r.coeff n) hp
  rw [coeff_map] at h
  rw [coeff_map, hc]
  exact Complex.conj_eq_iff_re.1 h

private theorem exists_monic_map_roots_of_map_conj_eq (s : Multiset ℂ)
    (hs : s.map (starRingEnd ℂ) = s) :
    ∃ q : ℝ[X], q.Monic ∧
      q.map (algebraMap ℝ ℂ) = (s.map fun z ↦ X - C z).prod := by
  let p := (s.map fun z ↦ X - C z).prod
  have hmap : p.map (starRingEnd ℂ) = p := by
    calc
      p.map (starRingEnd ℂ) = ((s.map (starRingEnd ℂ)).map fun z ↦ X - C z).prod := by
        simp only [p, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
          Polynomial.map_sub, map_X, map_C]
      _ = p := by rw [hs]
  obtain ⟨q, hq⟩ := exists_map_of_map_conj_eq hmap
  refine ⟨q, ?_, hq⟩
  apply ((algebraMap ℝ ℂ).injective.monic_map_iff).2
  rw [hq]
  exact monic_multisetProd_X_sub_C s

private theorem map_conj_roots_filter (s : Multiset ℂ) (hs : s.map (starRingEnd ℂ) = s)
    (P : ℂ → Prop) [DecidablePred P] (hP : ∀ z, P (starRingEnd ℂ z) ↔ P z) :
    (s.filter P).map (starRingEnd ℂ) = s.filter P := by
  have he := congrArg (Multiset.filter P) hs
  rw [Multiset.filter_map] at he
  have h : s.filter (P ∘ ⇑(starRingEnd ℂ)) = s.filter P :=
    Multiset.filter_congr fun z _ ↦ hP z
  exact (congrArg (Multiset.map (starRingEnd ℂ)) h).symm.trans he

/-- A conjugation-invariant predicate on the complex roots splits a monic real polynomial into
two coprime monic factors with the selected and unselected complex root multisets. -/
theorem Monic.exists_isCoprime_factors_of_conj_invariant {f : ℝ[X]} (hf : f.Monic)
    (P : ℂ → Prop) [DecidablePred P] (hP : ∀ z, P (starRingEnd ℂ z) ↔ P z) :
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
  obtain ⟨p, hp, hpmap⟩ := exists_monic_map_roots_of_map_conj_eq _ (map_conj_roots_filter s hs P hP)
  obtain ⟨q, hq, hqmap⟩ := exists_monic_map_roots_of_map_conj_eq _
    (map_conj_roots_filter s hs (fun z ↦ ¬ P z) fun z ↦ not_congr (hP z))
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
