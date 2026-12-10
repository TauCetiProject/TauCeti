/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import TauCeti.Statistics.Learning.Online.MistakeBound
public import TauCeti.Statistics.Learning.Online.StandardOptimalLearner

/-!
# The halving bound

The version space `Set.versionSpace H s` of a class `H : Set (X → Bool)` after a sequence `s` of
labelled examples, defined in `TauCeti.Statistics.Learning.Online.MistakeBound`, is the set of
the members of `H` that give every example of `s` its label. The halving learner predicts `true`
at `x` exactly when `|V| ≤ 2 * |{h ∈ V | h x = true}|`, where `V` is the version space and `|·|`
is `Set.ncard`. On a finite version space this is the majority vote, with ties broken towards
`true`. On an infinite version space the left side is `0`, and the learner predicts `true`.

On a finite class, at each mistake the members that voted for the wrong label leave the version
space, and they are at least half of it. So after `M` mistakes the version space has at most
`|H| / 2 ^ M` members. On a realizable sequence it is never empty, and the learner makes at most
`⌊log₂ |H|⌋` mistakes.

## Main definitions

* `Set.halvingLearner H`: on a finite version space, the majority vote of the version space,
  ties to `true`.

## Main results

* `Set.two_mul_ncard_versionSpace_append_singleton_le`: a mistake of the halving learner at
  least halves a finite version space.
* `Set.two_pow_mistakes_halvingLearner_mul_ncard_versionSpace_le`: on a finite class,
  `2 ^ M * |versionSpace H s| ≤ |H|`, where `M` is the number of mistakes of the halving learner
  on `s`.
* `Set.mistakeBound_halvingLearner_le`: the halving bound, `mistakeBound (halvingLearner H) H
  ≤ ⌊log₂ |H|⌋` for a finite class `H`.
* `Set.mistakeBound_halvingLearner_univ`: on the class of all classifiers on `X`, the halving
  learner has mistake bound the number of elements of `X`. By Littlestone's theorem no learner
  does better, and on a finite type the halving bound is attained.

The finiteness of `H` is necessary: `Set.ncard` is `0` on an infinite set, so the right-hand side
is then `0`, while the halving learner on the thresholds `x ↦ decide (x < a)` on `ℕ` predicts
`true` in round `0` and errs on the realizable sequence `[(0, false)]`.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Theorem 21.3.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
  MIT Press (2018), Theorem 8.1.
-/

public section

namespace Set

open TauCeti

variable {X : Type*}

/-- The halving learner of the class `H`: it predicts `true` at `x` exactly when
`(versionSpace H s).ncard ≤ 2 * {h ∈ versionSpace H s | h x = true}.ncard`. On a finite version
space this is the majority vote, with ties to `true`. On an infinite version space the left side
is `0`, and the learner predicts `true`. -/
noncomputable def halvingLearner (H : Set (X → Bool)) : Learner X := fun s x ↦
  decide ((versionSpace H s).ncard ≤ 2 * {h ∈ versionSpace H s | h x = true}.ncard)

/-- The halving learner predicts `true` at `x` exactly when
`(versionSpace H s).ncard ≤ 2 * {h ∈ versionSpace H s | h x = true}.ncard`. For a finite version
space, this says that at least half of its members are `true` at `x`. -/
@[simp]
theorem halvingLearner_eq_true_iff {H : Set (X → Bool)} {s : List (X × Bool)} {x : X} :
    halvingLearner H s x = true ↔
      (versionSpace H s).ncard ≤ 2 * {h ∈ versionSpace H s | h x = true}.ncard := by
  simp [halvingLearner]

/-- A mistake of the halving learner at least halves a finite version space. -/
theorem two_mul_ncard_versionSpace_append_singleton_le {H : Set (X → Bool)}
    {s : List (X × Bool)} {x : X} {y : Bool} (hs : (versionSpace H s).Finite)
    (hy : halvingLearner H s x ≠ y) :
    2 * (versionSpace H (s ++ [(x, y)])).ncard ≤ (versionSpace H s).ncard := by
  rw [versionSpace_append_singleton]
  have hsplit : {h ∈ versionSpace H s | h x = true}.ncard +
      {h ∈ versionSpace H s | h x = false}.ncard = (versionSpace H s).ncard := by
    have hfalse : {h ∈ versionSpace H s | h x = false} =
        versionSpace H s \ {h | h x = true} := by
      ext h
      simp
    rw [hfalse]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ {h | h x = true} hs
  cases y with
  | false =>
    rw [ne_eq, Bool.not_eq_false, halvingLearner_eq_true_iff] at hy
    omega
  | true =>
    rw [ne_eq, halvingLearner_eq_true_iff] at hy
    omega

/-- On a finite class, after `M` mistakes of the halving learner on `s`, the version space has
at most `|H| / 2 ^ M` members: `2 ^ M * |versionSpace H s| ≤ |H|`. -/
theorem two_pow_mistakes_halvingLearner_mul_ncard_versionSpace_le (H : Set (X → Bool))
    (hH : H.Finite) (s : List (X × Bool)) :
    2 ^ mistakes (halvingLearner H) s * (versionSpace H s).ncard ≤ H.ncard := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s p ih =>
    obtain ⟨x, y⟩ := p
    have hs : (versionSpace H s).Finite := hH.subset (versionSpace_subset H s)
    rw [mistakes_append_singleton]
    by_cases hp : halvingLearner H s x = y
    · simp only [hp, ↓reduceIte, add_zero]
      exact (Nat.mul_le_mul_left _ (Set.ncard_le_ncard (versionSpace_append_subset H s _)
        hs)).trans ih
    · simp only [hp, ↓reduceIte, pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _
        (two_mul_ncard_versionSpace_append_singleton_le hs hp)).trans ih

/-- **The halving bound.** On a finite class `H`, the halving learner makes at most
`⌊log₂ |H|⌋` mistakes on every sequence realizable by `H`. -/
theorem mistakeBound_halvingLearner_le (H : Set (X → Bool)) (hH : H.Finite) :
    mistakeBound (halvingLearner H) H ≤ (Nat.log 2 H.ncard : ℕ∞) := by
  refine mistakeBound_le_iff.2 fun s hs ↦ ?_
  have hV : 0 < (versionSpace H s).ncard :=
    (Set.ncard_pos (hH.subset (versionSpace_subset H s))).2
      (isRealizable_iff_versionSpace_nonempty.1 hs)
  exact_mod_cast Nat.le_log_of_pow_le one_lt_two
    ((Nat.le_mul_of_pos_right _ hV).trans
      (two_pow_mistakes_halvingLearner_mul_ncard_versionSpace_le H hH s))

/-- On the class of all classifiers on `X`, the halving learner makes at most as many mistakes as
`X` has elements, and no learner does better: its mistake bound is the number of elements of `X`,
`⊤` when `X` is infinite. On a finite type this attains the halving bound. -/
theorem mistakeBound_halvingLearner_univ :
    mistakeBound (halvingLearner univ) (univ : Set (X → Bool)) = ENat.card X := by
  refine le_antisymm ?_ (littlestoneDim_univ.symm.trans_le (littlestoneDim_le_mistakeBound _ _))
  cases finite_or_infinite X
  · exact (mistakeBound_halvingLearner_le _ (toFinite _)).trans_eq
      (littlestoneDim_univ_eq_log_ncard.symm.trans littlestoneDim_univ)
  · simp [ENat.card_eq_top_of_infinite]

end Set
