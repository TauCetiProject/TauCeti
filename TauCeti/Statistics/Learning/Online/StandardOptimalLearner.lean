/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Online.LittlestoneDim
public import TauCeti.Statistics.Learning.Online.MistakeBound

/-!
# The standard optimal learner and Littlestone's theorem

Littlestone's theorem says that the Littlestone dimension of a class `H : Set (X → Bool)` is the
least mistake bound of a deterministic online learner on `H`. It holds for every class, finite or
not, and for the empty class, where both sides are `0`.

The lower bound is an adversary walking down a shattered tree. Given a learner and a tree of
depth `d` shattered by `H`, present the instance at the current node, label it with the opposite
of the prediction, and move to the child given by that label. After `d` rounds the learner has
erred `d` times, on a sequence that the member of `H` following this path labels correctly.

The upper bound is attained by the standard optimal learner. At the instance `x`, with `V` the
version space of `H` after the examples seen so far, it compares the members of `V` that are
`false` at `x` with those that are `true` at `x` by the depths of the trees they shatter, and
predicts the label of the part that shatters the deeper trees, ties going to `true`. An empty
part shatters no tree at all, not even one of depth `0`, so it ranks below a part with one
member, although both have Littlestone dimension `0`. Ranking the parts by `Set.littlestoneDim`
would fail already for the one-member class `{fun _ ↦ false}` on one point: the tie would send
every prediction to `true`, and the learner would err in every round of the realizable sequence
that repeats the instance with the label `false`. By the split characterization of the
Littlestone dimension, at each mistake of the standard optimal learner the Littlestone dimension
of the new version space, plus one, is at most that of the old one, while on a realizable
sequence the version space stays nonempty.

## Main definitions

* `Set.standardOptimalLearner H`: the learner that predicts the label whose part of the version
  space shatters the deeper trees, with ties to `true`.

## Main results

* `Set.IsShatteredTree.exists_isRealizable_mistakes_eq`: if `H` shatters a tree of depth `d`,
  every learner makes exactly `d` mistakes on some sequence realizable by `H`.
* `Set.littlestoneDim_le_mistakeBound`: every learner has mistake bound at least the Littlestone
  dimension.
* `Set.mistakes_standardOptimalLearner_add_littlestoneDim_versionSpace_le`: on a realizable
  sequence, the mistakes of the standard optimal learner plus the Littlestone dimension of the
  version space are at most the Littlestone dimension of `H`.
* `Set.mistakeBound_standardOptimalLearner`: the standard optimal learner has mistake bound equal
  to the Littlestone dimension.
* `Set.isLeast_mistakeBound`: **Littlestone's theorem**, the Littlestone dimension is the least
  mistake bound of a learner.
* `Set.exists_mistakeBound_lt_top_iff`: some learner has a finite mistake bound exactly when the
  Littlestone dimension is finite.

## References

* N. Littlestone, *Learning quickly when irrelevant attributes abound: a new linear-threshold
  algorithm*, Machine Learning 2 (1988), 285–318.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Definition 21.1, Lemmas 21.6 and 21.7,
  Corollary 21.8.
-/

public section

namespace Set

open TauCeti

variable {X : Type*} {H : Set (X → Bool)}

/-- The adversary of a shattered tree, continuing a history: if the version space of `H` after
`s₀` shatters `t` at depth `d`, then some continuation `s` of `s₀` is realizable by `H` and costs
the learner `d` more mistakes. -/
private theorem exists_isRealizable_append_mistakes_eq (A : Learner X) (H : Set (X → Bool)) :
    ∀ (d : ℕ) (s₀ : List (X × Bool)) (t : List Bool → X),
      (versionSpace H s₀).IsShatteredTree d t →
        ∃ s, H.IsRealizable (s₀ ++ s) ∧ mistakes A (s₀ ++ s) = mistakes A s₀ + d
  | 0, s₀, _, ht => ⟨[], by
      simpa only [List.append_nil, isRealizable_iff_versionSpace_nonempty] using
        isShatteredTree_zero_iff.1 ht, by simp⟩
  | d + 1, s₀, t, ht => by
    -- Present the root instance, labelled against the prediction, and descend to that child.
    have hb := isShatteredTree_succ.1 ht (!A s₀ (t []))
    rw [← versionSpace_append_singleton] at hb
    obtain ⟨s, hs, hm⟩ := exists_isRealizable_append_mistakes_eq A H d _ _ hb
    refine ⟨(t [], !A s₀ (t [])) :: s, by simpa using hs, ?_⟩
    rw [← List.singleton_append, ← List.append_assoc, hm, mistakes_append_singleton]
    simp only [Bool.eq_not_self, ↓reduceIte]
    omega

/-- If `H` shatters a tree of depth `d`, then every learner makes exactly `d` mistakes on some
sequence realizable by `H`. -/
theorem IsShatteredTree.exists_isRealizable_mistakes_eq {d : ℕ} {t : List Bool → X}
    (ht : H.IsShatteredTree d t) (A : Learner X) :
    ∃ s, H.IsRealizable s ∧ mistakes A s = d := by
  simpa using exists_isRealizable_append_mistakes_eq A H d [] t (by simpa using ht)

/-- Every learner has mistake bound at least the Littlestone dimension of the class. -/
theorem littlestoneDim_le_mistakeBound (H : Set (X → Bool)) (A : Learner X) :
    H.littlestoneDim ≤ mistakeBound A H :=
  littlestoneDim_le_iff.2 fun _ _ ht ↦
    let ⟨_, hs, hm⟩ := ht.exists_isRealizable_mistakes_eq A
    hm ▸ mistakes_le_mistakeBound A hs

open Classical in
/-- The standard optimal learner of the class `H`. At the instance `x`, with `V` the version
space of `H` after the history, it predicts `true` exactly when the members of `V` that are `true`
at `x` shatter a tree of every depth at which the members of `V` that are `false` at `x` shatter
one. So it predicts the label whose part of `V` shatters the deeper trees, with ties to `true`; an
empty part shatters no tree, not even one of depth `0`. -/
noncomputable def standardOptimalLearner (H : Set (X → Bool)) : Learner X := fun s x ↦
  decide (∀ d, (∃ t, {h ∈ versionSpace H s | h x = false}.IsShatteredTree d t) →
    ∃ t, {h ∈ versionSpace H s | h x = true}.IsShatteredTree d t)

/-- The standard optimal learner predicts `true` at `x` exactly when the members of the version
space that are `true` at `x` shatter a tree of every depth at which those that are `false` at `x`
shatter one. -/
@[simp]
theorem standardOptimalLearner_eq_true_iff {s : List (X × Bool)} {x : X} :
    standardOptimalLearner H s x = true ↔
      ∀ d, (∃ t, {h ∈ versionSpace H s | h x = false}.IsShatteredTree d t) →
        ∃ t, {h ∈ versionSpace H s | h x = true}.IsShatteredTree d t := by
  simp [standardOptimalLearner]

/-- On a sequence realizable by `H`, the number of mistakes of the standard optimal learner plus
the Littlestone dimension of the version space is at most the Littlestone dimension of `H`. -/
theorem mistakes_standardOptimalLearner_add_littlestoneDim_versionSpace_le
    {s : List (X × Bool)} (hs : H.IsRealizable s) :
    (mistakes (standardOptimalLearner H) s : ℕ∞) + (versionSpace H s).littlestoneDim ≤
      H.littlestoneDim := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s p ih =>
    obtain ⟨x, y⟩ := p
    have hne := isRealizable_iff_versionSpace_nonempty.1 hs
    specialize ih (isRealizable_iff_versionSpace_nonempty.2
      (hne.mono (versionSpace_append_subset H s _)))
    rw [versionSpace_append_singleton] at hne ⊢
    rw [mistakes_append_singleton]
    by_cases hp : standardOptimalLearner H s x = y
    · simp only [hp, ↓reduceIte, add_zero]
      refine le_trans ?_ ih
      gcongr
      exact sep_subset _ _
    · -- At a mistake, the part of the version space that keeps the true label shatters no
      -- deeper trees than the other part, so its dimension plus one is at most that of the
      -- version space.
      have hdrop : {h ∈ versionSpace H s | h x = y}.littlestoneDim + 1 ≤
          (versionSpace H s).littlestoneDim := by
        refine littlestoneDim_sep_add_one_le hne fun d hd ↦ ?_
        cases y with
        | false =>
          rw [Bool.not_eq_false, standardOptimalLearner_eq_true_iff] at hp
          exact hp d hd
        | true =>
          rw [standardOptimalLearner_eq_true_iff] at hp
          simp only [not_forall, not_exists] at hp
          obtain ⟨e, ⟨t', ht'⟩, he⟩ := hp
          obtain ⟨t, ht⟩ := hd
          exact ⟨t', ht'.of_le (le_of_not_ge fun hed ↦ he t (ht.of_le hed))⟩
      simp only [hp, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [add_right_comm, add_assoc]
      exact le_trans (by gcongr) ih

/-- The standard optimal learner has mistake bound equal to the Littlestone dimension of the
class. -/
theorem mistakeBound_standardOptimalLearner (H : Set (X → Bool)) :
    mistakeBound (standardOptimalLearner H) H = H.littlestoneDim :=
  le_antisymm
    (mistakeBound_le_iff.2 fun _ hs ↦
      le_self_add.trans (mistakes_standardOptimalLearner_add_littlestoneDim_versionSpace_le hs))
    (H.littlestoneDim_le_mistakeBound _)

/-- **Littlestone's theorem.** The Littlestone dimension of a class is the least mistake bound of
a deterministic online learner on it: every learner has mistake bound at least the dimension, and
the standard optimal learner attains it. -/
theorem isLeast_mistakeBound (H : Set (X → Bool)) :
    IsLeast (range fun A : Learner X ↦ mistakeBound A H) H.littlestoneDim :=
  ⟨⟨_, H.mistakeBound_standardOptimalLearner⟩, by
    rintro _ ⟨A, rfl⟩
    exact H.littlestoneDim_le_mistakeBound A⟩

/-- Online learnability: some learner has a finite mistake bound on the class exactly when its
Littlestone dimension is finite. -/
theorem exists_mistakeBound_lt_top_iff :
    (∃ A : Learner X, mistakeBound A H < ⊤) ↔ H.littlestoneDim < ⊤ :=
  ⟨fun ⟨A, hA⟩ ↦ (H.littlestoneDim_le_mistakeBound A).trans_lt hA,
    fun h ↦ ⟨_, H.mistakeBound_standardOptimalLearner.trans_lt h⟩⟩

end Set
