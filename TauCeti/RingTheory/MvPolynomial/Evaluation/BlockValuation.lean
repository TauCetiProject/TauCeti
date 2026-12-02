/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Evaluation.Valuation
import TauCeti.RingTheory.MvPolynomial.Block.LinearIndependent

/-!
# Valuation bounds from evaluation in separate blocks

For polynomial families that stay linearly independent on reduction, evaluations with
independent choices in each block detect every coefficient of a linear combination of their
products.
-/

public section

open IsLocalRing MvPolynomial

namespace Valuation

open Classical in
/-- In a linear combination of products of integral polynomials in separate variable blocks,
each scalar coefficient is bounded in valuation by a suitable integral evaluation, provided
the family in each block remains linearly independent over the infinite residue field. -/
theorem exists_le_map_sum_mul_prod_eval {K Γ S σ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [Fintype S] (v : Valuation K Γ)
    [Infinite (ResidueField v.valuationSubring)] {ι : S → Type*} [∀ s, Fintype (ι s)]
    (P : ∀ s, ι s → MvPolynomial σ v.valuationSubring)
    (hP : ∀ s, LinearIndependent (ResidueField v.valuationSubring)
      (fun i ↦ MvPolynomial.map (residue v.valuationSubring) (P s i)))
    (c : (∀ s, ι s) → K) (i : ∀ s, ι s) :
    ∃ x : S → σ → v.valuationSubring,
      v (c i) ≤ v (∑ j, c j * ∏ s, (eval (x s) (P s (j s)) : K)) := by
  let Q (j : ∀ s, ι s) := ∏ s, rename (fun a ↦ (s, a)) (P s (j s))
  have hQ : LinearIndependent (ResidueField v.valuationSubring)
      (fun j ↦ MvPolynomial.map (residue v.valuationSubring) (Q j)) := by
    simpa only [Q, map_prod, map_rename] using linearIndependent_prod_rename _ hP
  obtain ⟨x, _, hx⟩ := v.exists_isUnit_eval_and_map_sum_mul_eval_eq_sup Q hQ 1 (by simp) c
  refine ⟨fun s ↦ x ∘ fun a ↦ (s, a), ?_⟩
  simp only [Q, map_prod, eval_rename] at hx
  push_cast at hx
  rw [hx]
  exact Finset.le_sup (f := fun j ↦ v (c j)) (Finset.mem_univ i)

end Valuation
