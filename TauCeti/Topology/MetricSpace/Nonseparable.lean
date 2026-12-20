/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Non-separability from a separated family

A pseudometric space containing an uncountable family of points that are pairwise at distance at
least `ε > 0` is not separable: the open balls of radius `ε / 2` around these points are pairwise
disjoint, so in a separable space they would be countably many. This is the closing step of the
usual proofs that spaces such as `ℓ∞` or the Besov spaces `B^s_{p,∞}` are not separable. Those
proofs usually index the family by the subsets `A ⊆ ℕ` and only check `ε ≤ dist (V A) (V B)`
when some `m` lies in `A` but not in `B`; the second statement below covers that form.

## Main statements

* `TauCeti.not_separableSpace_of_pairwise_le_dist`: an uncountable family that is pairwise
  separated by `ε > 0` rules out separability.
* `TauCeti.not_separableSpace_of_le_dist`: the same for a family indexed by the subsets of `ℕ`,
  separated whenever some `m` lies in one set but not in the other.
-/

public section

open Metric TopologicalSpace

namespace TauCeti

/-- **An uncountable family separated by `ε > 0` rules out separability.** If `V : ι → X` is an
uncountable family with `ε ≤ dist (V i) (V j)` for all `i ≠ j`, then `X` is not separable. -/
theorem not_separableSpace_of_pairwise_le_dist {ι X : Type*} [Uncountable ι] [PseudoMetricSpace X]
    {ε : ℝ} (hε : 0 < ε) (V : ι → X) (hV : Pairwise fun i j ↦ ε ≤ dist (V i) (V j)) :
    ¬ SeparableSpace X := by
  intro _
  -- The balls of radius `ε / 2` around the `V i` are pairwise disjoint.
  have hdisj : Pairwise fun i j ↦ Disjoint (ball (V i) (ε / 2)) (ball (V j) (ε / 2)) :=
    fun i j hij ↦ ball_disjoint_ball (by linarith [hV hij])
  exact not_countable <| hdisj.countable_of_isOpen_disjoint (fun _ ↦ isOpen_ball)
    fun i ↦ ⟨V i, mem_ball_self (half_pos hε)⟩

/-- **A family indexed by the subsets of `ℕ` and separated by `ε > 0` rules out separability.**
If `ε ≤ dist (V A) (V B)` whenever some `m` lies in `A` but not in `B`, then `X` is not
separable. -/
theorem not_separableSpace_of_le_dist {X : Type*} [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε)
    (V : Set ℕ → X) (hV : ∀ {A B : Set ℕ} {m : ℕ}, m ∈ A → m ∉ B → ε ≤ dist (V A) (V B)) :
    ¬ SeparableSpace X := by
  -- The subsets of `ℕ` are uncountable, by Cantor's theorem.
  have : Uncountable (Set ℕ) := ⟨fun _ ↦
    let ⟨f, hf⟩ := exists_surjective_nat (Set ℕ); Function.cantor_surjective f hf⟩
  -- Two different sets differ at some `m`.
  refine not_separableSpace_of_pairwise_le_dist hε V fun A B hAB ↦ ?_
  obtain ⟨m, hm⟩ := not_forall.1 (Set.ext_iff.not.1 hAB)
  by_cases hA : m ∈ A
  · exact hV hA fun hB ↦ hm (iff_of_true hA hB)
  · rw [dist_comm]
    exact hV (by tauto) hA

end TauCeti
