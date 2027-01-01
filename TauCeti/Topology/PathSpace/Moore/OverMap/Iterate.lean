/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.OverMap

/-!
# Iterates along a sequence of maps over a space up to Moore paths

Let `θₙ : Dₙ → X` be a sequence of maps to the same space, and let `jₙ` be maps from `θₙ` to `θₙ₊₁`
over `X` up to Moore paths (`TauCeti.MooreOverMap`). This file defines their composites
`jₙ₊ₖ₋₁ ∘ ⋯ ∘ jₙ` from `θₙ` to `θₙ₊ₖ`, and shows that they are compatible with homotopies over `X`:
a family of maps over `X` between two sequences, which commutes with the maps of the sequences up to
homotopy, commutes with their iterates up to homotopy.

## Main definitions

* `TauCeti.MooreOverMap.iterate`: the composite of `k` consecutive maps of a sequence.

## Main results

* `TauCeti.MooreOverMap.Homotopic.iterate`: homotopic sequences of maps have homotopic iterates.
* `TauCeti.MooreOverMap.homotopic_comp_iterate`: iterates are natural up to homotopy.
* `TauCeti.MooreOverMap.iterate_ofCompEq`: the iterates of maps with constant paths have constant
  paths.
-/

public section

noncomputable section

namespace TauCeti.MooreOverMap

variable {X : Type*} [TopologicalSpace X] {D D' : ℕ → Type*} [∀ n, TopologicalSpace (D n)]
  [∀ n, TopologicalSpace (D' n)] {θ : ∀ n, C(D n, X)} {θ' : ∀ n, C(D' n, X)}

/-- The composite `jₙ₊ₖ₋₁ ∘ ⋯ ∘ jₙ` of `k` consecutive maps of a sequence of maps over `X` up to
Moore paths. -/
def iterate (j : ∀ n, MooreOverMap (θ n) (θ (n + 1))) (n : ℕ) :
    ∀ k : ℕ, MooreOverMap (θ n) (θ (n + k))
  | 0 => .id (θ n)
  | k + 1 => (j (n + k)).comp (iterate j n k)

@[simp]
theorem iterate_zero (j : ∀ n, MooreOverMap (θ n) (θ (n + 1))) (n : ℕ) :
    iterate j n 0 = .id (θ n) := (rfl)

theorem iterate_succ (j : ∀ n, MooreOverMap (θ n) (θ (n + 1))) (n k : ℕ) :
    iterate j n (k + 1) = (j (n + k)).comp (iterate j n k) := (rfl)

/-- Sequences of maps over `X` which are homotopic term by term have homotopic iterates. -/
theorem Homotopic.iterate {j j' : ∀ n, MooreOverMap (θ n) (θ (n + 1))}
    (h : ∀ n, (j n).Homotopic (j' n)) (n k : ℕ) :
    (iterate j n k).Homotopic (iterate j' n k) := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact (h (n + k)).comp ih

/-- **Iterates are natural up to homotopy**: maps over `X` between two sequences which commute with
the maps of the sequences up to homotopy commute with the iterates up to homotopy. -/
theorem homotopic_comp_iterate {j : ∀ n, MooreOverMap (θ n) (θ (n + 1))}
    {j' : ∀ n, MooreOverMap (θ' n) (θ' (n + 1))} (i : ∀ n, MooreOverMap (θ n) (θ' n))
    (hi : ∀ n, ((i (n + 1)).comp (j n)).Homotopic ((j' n).comp (i n))) (n k : ℕ) :
    ((i (n + k)).comp (iterate j n k)).Homotopic ((iterate j' n k).comp (i n)) := by
  induction k with
  | zero => simpa using Homotopic.refl (i n)
  | succ k ih =>
    rw [iterate_succ, iterate_succ, ← comp_assoc, comp_assoc (j' (n + k))]
    refine ((hi (n + k)).comp_left _).trans ?_
    rw [comp_assoc]
    exact ih.comp_right _

/-- **Iterates of maps with constant paths**: if the maps of the sequence are given by maps `f n` of
parameter spaces compatible with the maps `θₙ`, then so are the iterates, by the composites `g k` of
the maps `f n`. -/
theorem iterate_ofCompEq {f : ∀ n, C(D n, D (n + 1))} (hf : ∀ n, (θ (n + 1)).comp (f n) = θ n)
    {n : ℕ} {g : ∀ k, C(D n, D (n + k))} (hg₀ : g 0 = .id (D n))
    (hg : ∀ k, g (k + 1) = (f (n + k)).comp (g k)) (k : ℕ) (h : (θ (n + k)).comp (g k) = θ n) :
    iterate (fun n ↦ ofCompEq (f n) (hf n)) n k = ofCompEq (g k) h := by
  induction k with
  | zero =>
    -- `n + 0` is `n` by definition, so `ofCompEq_id` applies to the index `n + 0`.
    rw [iterate_zero]
    simp only [hg₀]
    exact ofCompEq_id.symm
  | succ k ih =>
    -- `n + (k + 1)` is `(n + k) + 1` by definition, so the statements at `n + k` below match the
    -- goals by unification rather than by `rw`.
    have hk : (θ (n + k)).comp (g k) = θ n := by
      rw [← h, hg, ← ContinuousMap.comp_assoc]
      exact congrArg (ContinuousMap.comp · (g k)) (hf (n + k)).symm
    rw [iterate_succ, ih hk]
    simp only [hg]
    exact ofCompEq_comp_ofCompEq hk (hf (n + k))

end TauCeti.MooreOverMap
