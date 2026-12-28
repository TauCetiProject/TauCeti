/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Data.Sym.Basic
import Mathlib.Data.Fintype.Order

/-!
# Almgren's matching distance on symmetric powers

An unordered tuple with repetitions is a point of `Sym α n`. Its distance from another tuple
is the least Euclidean cost of pairing their entries, with each occurrence used once.
`Sym.qDist_ofFn_eq_iInf` reduces the infimum over two orderings to a minimum over permutations
of the second tuple. The reduction needs no metric axioms and includes the empty tuple.

See De Lellis and Spadaro, *Q-valued functions revisited*, Definitions 0.1 and 0.2.
-/

@[expose] public section

namespace Sym

variable {α : Type*} [Dist α] {n : ℕ}

/-- The infimum of the ℓ² matching costs over all ordered representatives of two unordered
tuples. For a metric space this is Almgren's distance on `n`-points. -/
noncomputable def qDist (s t : Sym α n) : ℝ :=
  ⨅ (v : {v : Fin n → α // ofFn v = s}) (w : {w : Fin n → α // ofFn w = t}),
    √(∑ i, dist (v.val i) (w.val i) ^ 2)

/-- Pairing entries in the given order bounds the matching distance from above. -/
theorem qDist_ofFn_le (v w : Fin n → α) :
    qDist (ofFn v) (ofFn w) ≤ √(∑ i, dist (v i) (w i) ^ 2) := by
  have := (finite_setOf_ofFn_eq (ofFn v)).to_subtype
  have := (finite_setOf_ofFn_eq (ofFn w)).to_subtype
  unfold qDist
  refine Finite.ciInf_le_of_le ⟨v, rfl⟩ ?_
  exact Finite.ciInf_le_of_le ⟨w, rfl⟩ le_rfl

/-- **Optimal matching formula.** Keeping the first tuple fixed and permuting the second
suffices to compute the matching distance. -/
theorem qDist_ofFn_eq_iInf (v w : Fin n → α) :
    qDist (ofFn v) (ofFn w) =
      ⨅ σ : Equiv.Perm (Fin n), √(∑ i, dist (v i) (w (σ i)) ^ 2) := by
  refine le_antisymm (le_ciInf fun σ ↦ ?_) ?_
  · simpa only [ofFn_comp_perm, Function.comp_apply] using qDist_ofFn_le v (w ∘ σ)
  · have : Nonempty {u // ofFn u = ofFn v} := ⟨v, rfl⟩
    have : Nonempty {u // ofFn u = ofFn w} := ⟨w, rfl⟩
    refine le_ciInf fun ⟨x, hx⟩ ↦ le_ciInf fun ⟨y, hy⟩ ↦ ?_
    obtain ⟨σ, rfl⟩ := ofFn_eq_ofFn_iff.mp hx.symm
    obtain ⟨τ, rfl⟩ := ofFn_eq_ofFn_iff.mp hy.symm
    -- Reindex both tuples by the inverse of the first permutation.
    refine Finite.ciInf_le_of_le (σ.symm.trans τ) (le_of_eq ?_)
    exact congrArg Real.sqrt (by
      simpa using σ.symm.sum_comp (fun i ↦ dist (v (σ i)) (w (τ i)) ^ 2))

/-- Some permutation realizes the matching distance, including when entries repeat. -/
theorem exists_perm_qDist_eq (v w : Fin n → α) :
    ∃ σ : Equiv.Perm (Fin n),
      qDist (ofFn v) (ofFn w) = √(∑ i, dist (v i) (w (σ i)) ^ 2) := by
  rw [qDist_ofFn_eq_iInf]
  exact (exists_eq_ciInf_of_finite (f := fun σ : Equiv.Perm (Fin n) ↦
    √(∑ i, dist (v i) (w (σ i)) ^ 2))).imp fun _ h ↦ h.symm

end Sym
