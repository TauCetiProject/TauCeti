/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Non-separability from a separated family indexed by the subsets of `ℕ`

A pseudometric space containing points `V_A`, one for each set `A ⊆ ℕ`, with
`ε ≤ dist (V A) (V B)` whenever some `m` lies in `A` but not in `B`, is not separable: the open
balls of radius `ε / 2` around the `V_A` are pairwise disjoint, so in a separable space they would
be countably many, while the subsets of `ℕ` are not. This is the closing step of the usual proofs
that spaces such as `ℓ∞` or the Besov spaces `B^s_{p,∞}` are not separable.

## Main statements

* `TauCeti.not_separableSpace_of_le_dist`: such a space is not separable.
-/

public section

open Metric TopologicalSpace

namespace TauCeti

/-- **A family indexed by the subsets of `ℕ` and separated by `ε > 0` rules out separability.**
If `ε ≤ dist (V A) (V B)` whenever some `m` lies in `A` but not in `B`, then `X` is not
separable. -/
theorem not_separableSpace_of_le_dist {X : Type*} [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε)
    (V : Set ℕ → X) (hV : ∀ {A B : Set ℕ} {m : ℕ}, m ∈ A → m ∉ B → ε ≤ dist (V A) (V B)) :
    ¬ SeparableSpace X := by
  intro _
  -- Two different sets differ at some `m`, so the balls of radius `ε / 2` are disjoint.
  have hdisj : Pairwise fun A B ↦ Disjoint (ball (V A) (ε / 2)) (ball (V B) (ε / 2)) := by
    intro A B hAB
    obtain ⟨m, hm⟩ := not_forall.1 (Set.ext_iff.not.1 hAB)
    refine ball_disjoint_ball ?_
    by_cases hA : m ∈ A
    · linarith [hV hA fun hB ↦ hm (iff_of_true hA hB)]
    · linarith [dist_comm (V A) (V B), hV (A := B) (B := A) (by tauto) hA]
  have : Countable (Set ℕ) :=
    hdisj.countable_of_isOpen_disjoint (fun _ ↦ isOpen_ball)
      fun A ↦ ⟨V A, mem_ball_self (half_pos hε)⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

end TauCeti
