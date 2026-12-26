/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice

/-!
# Online learners and mistake bounds

In online classification a learner sees labelled examples one at a time. In each round it
predicts the label of the next instance from the examples it has already seen, and then it sees
the true label. A class `H : Set (X → Bool)` of classifiers realizes a sequence of examples when
one of its members gives every example its label. The version space of `H` after a sequence is
the set of the members of `H` that give every example of the sequence its label. The mistake
bound of a learner on `H` is the supremum in `ℕ∞` of its numbers of mistakes on the sequences
that `H` realizes. It is `⊤` when these numbers are unbounded, and `0` when `H` realizes no
sequence, that is, when `H` is empty.

The learner is deterministic, so an adversary that adapts to its predictions produces nothing
that a fixed sequence does not; the mistake bound is a supremum over fixed finite sequences.

## Main definitions

* `TauCeti.Learner X`: a deterministic online learner, a function from the history of labelled
  examples and the next instance to a predicted label.
* `TauCeti.mistakes A s`: the number of rounds `i` of `s` at which the prediction of `A` from the
  first `i` examples differs from the label of example `i`.
* `Set.IsRealizable H s`: some member of `H` gives every example of `s` its label.
* `Set.versionSpace H s`: the members of `H` consistent with every example of `s`.
* `TauCeti.mistakeBound A H`: the supremum in `ℕ∞` of `mistakes A s` over the sequences `s`
  that `H` realizes.

## Main results

* `TauCeti.mistakes_append_singleton`: one more round adds one mistake exactly when the
  prediction from the earlier examples is wrong.
* `TauCeti.mistakes_le_length`: a learner makes at most one mistake in each round.
* `TauCeti.exists_length_eq_and_mistakes_eq`, `TauCeti.iSup_mistakes_eq_top`: on a nonempty
  instance type every learner errs in every round of some sequence of each length, so over all
  sequences, realizable or not, its numbers of mistakes are unbounded.
* `Set.versionSpace_append`: the version space after `s ++ t` is the intersection of the version
  spaces after `s` and after `t`.
* `Set.isRealizable_append_iff`: `s ++ t` is realizable by `H` exactly when `t` is realizable by
  the version space of `H` after `s`.
* `TauCeti.mistakeBound_le_iff`: a bound on `mistakeBound A H` is a bound on the number of
  mistakes on each realizable sequence.
* `TauCeti.mistakeBound_empty`: on the empty class no sequence is realizable, and every learner
  has mistake bound `0`.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Definition 21.1.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
  MIT Press (2018), equations (8.2) and (8.3).
-/

public section

namespace TauCeti

variable {X : Type*}

/-- A deterministic online learner on the instance type `X`: from the history of labelled
examples and the next instance, a predicted label. In round `i` of a sequence `s` it predicts
`A (s.take i) s[i].1`. -/
abbrev Learner (X : Type*) := List (X × Bool) → X → Bool

/-- The number of mistakes of the learner `A` on the sequence `s`: the number of rounds `i` at
which the prediction from the first `i` examples differs from the label of example `i`. -/
def mistakes (A : Learner X) (s : List (X × Bool)) : ℕ :=
  (List.finRange s.length).countP fun i : Fin s.length ↦ decide (A (s.take i) s[i].1 ≠ s[i].2)

/-- A learner makes no mistake on the empty sequence. -/
@[simp]
theorem mistakes_nil (A : Learner X) : mistakes A [] = 0 := by
  simp [mistakes]

/-- A learner makes at most one mistake in each round. -/
theorem mistakes_le_length (A : Learner X) (s : List (X × Bool)) : mistakes A s ≤ s.length := by
  rw [mistakes]
  exact List.countP_le_length.trans_eq (List.length_finRange ..)

/-- One more round adds one mistake exactly when the prediction from the earlier examples is
wrong. -/
@[simp]
theorem mistakes_append_singleton (A : Learner X) (s : List (X × Bool)) (p : X × Bool) :
    mistakes A (s ++ [p]) = mistakes A s + if A s p.1 = p.2 then 0 else 1 := by
  -- Reindex the rounds of `s ++ [p]` by `Fin (s.length + 1)`, then split off the last round.
  have reindex : ∀ (m : ℕ) (hm : m = s.length + 1) (q : Fin m → Bool),
      (List.finRange m).countP q =
        (List.finRange (s.length + 1)).countP (q ∘ Fin.cast hm.symm) := by
    rintro m rfl q
    simp
  -- On the rounds of `s`, the first `i` examples of `s ++ [p]` are the first `i` examples of `s`,
  -- so these rounds count the mistakes on `s`.
  have htake : ∀ i : Fin s.length, (s ++ [p]).take i = s.take i := fun i ↦
    List.take_append_of_le_length i.isLt.le
  have hprefix : ((List.finRange s.length).countP fun i : Fin s.length ↦
      decide (A ((s ++ [p]).take i) (s ++ [p])[i].1 ≠ (s ++ [p])[i].2)) = mistakes A s := by
    rw [mistakes]
    exact List.countP_congr fun i _ ↦ by simp [htake]
  rw [mistakes, reindex _ (by simp), List.finRange_succ_last]
  simp only [List.countP_append, List.countP_map, List.countP_singleton]
  by_cases h : A s p.1 = p.2 <;> simp [← hprefix, h, Function.comp_def]

/-- On a nonempty instance type, every learner errs in every round of some sequence of each
length: repeat one instance, each time with the label opposite to the prediction. -/
theorem exists_length_eq_and_mistakes_eq [Nonempty X] (A : Learner X) (n : ℕ) :
    ∃ s : List (X × Bool), s.length = n ∧ mistakes A s = n := by
  obtain ⟨x⟩ := ‹Nonempty X›
  induction n with
  | zero => exact ⟨[], rfl, mistakes_nil A⟩
  | succ n ih =>
    obtain ⟨s, hl, hm⟩ := ih
    exact ⟨s ++ [(x, !A s x)], by simp [hl], by simp [hm]⟩

/-- On a nonempty instance type, the numbers of mistakes of a learner over all finite sequences,
realizable or not, are unbounded. So a mistake bound is only informative as a supremum over the
sequences realizable by a class, as in `TauCeti.mistakeBound`. -/
theorem iSup_mistakes_eq_top [Nonempty X] (A : Learner X) :
    ⨆ s : List (X × Bool), (mistakes A s : ℕ∞) = ⊤ :=
  ENat.eq_top_iff_forall_ge.2 fun n ↦
    let ⟨s, _, hs⟩ := exists_length_eq_and_mistakes_eq A n
    hs ▸ le_iSup (fun s ↦ (mistakes A s : ℕ∞)) s

end TauCeti

namespace Set

variable {X : Type*}

/-- A sequence of labelled examples is realizable by the class `H` when one member of `H` gives
every example its label. -/
def IsRealizable (H : Set (X → Bool)) (s : List (X × Bool)) : Prop :=
  ∃ h ∈ H, ∀ p ∈ s, h p.1 = p.2

/-- The defining property of `IsRealizable`. -/
@[simp]
theorem isRealizable_iff {H : Set (X → Bool)} {s : List (X × Bool)} :
    IsRealizable H s ↔ ∃ h ∈ H, ∀ p ∈ s, h p.1 = p.2 :=
  Iff.rfl

/-- A sequence realizable by a class is realizable by every larger class. -/
theorem IsRealizable.mono {H H' : Set (X → Bool)} (hH : H ⊆ H') {s : List (X × Bool)}
    (hs : IsRealizable H s) : IsRealizable H' s :=
  let ⟨h, hh, hs⟩ := isRealizable_iff.mp hs
  isRealizable_iff.mpr ⟨h, hH hh, hs⟩

/-- No sequence, not even the empty one, is realizable by the empty class. -/
theorem not_isRealizable_empty (s : List (X × Bool)) : ¬IsRealizable ∅ s := by
  simp [isRealizable_iff]

/-- The version space of the class `H` after the sequence `s`: the members of `H` that give
every example of `s` its label. -/
def versionSpace (H : Set (X → Bool)) (s : List (X × Bool)) : Set (X → Bool) :=
  {h ∈ H | ∀ p ∈ s, h p.1 = p.2}

/-- The defining property of `versionSpace`. -/
@[simp]
theorem mem_versionSpace {H : Set (X → Bool)} {s : List (X × Bool)} {h : X → Bool} :
    h ∈ versionSpace H s ↔ h ∈ H ∧ ∀ p ∈ s, h p.1 = p.2 :=
  Iff.rfl

/-- The version space is a subset of the class. -/
theorem versionSpace_subset (H : Set (X → Bool)) (s : List (X × Bool)) :
    versionSpace H s ⊆ H :=
  fun _ hh ↦ (mem_versionSpace.mp hh).1

/-- Before any example, the version space is the whole class. -/
@[simp]
theorem versionSpace_nil (H : Set (X → Bool)) : versionSpace H [] = H := by
  ext h
  simp [mem_versionSpace]

/-- The version space after `s ++ t` is the intersection of the version spaces after `s` and
after `t`. -/
theorem versionSpace_append (H : Set (X → Bool)) (s t : List (X × Bool)) :
    versionSpace H (s ++ t) = versionSpace H s ∩ versionSpace H t := by
  ext h
  simp only [mem_versionSpace, Set.mem_inter_iff, List.forall_mem_append]
  exact and_and_left

/-- More examples give a smaller version space. -/
theorem versionSpace_append_subset (H : Set (X → Bool)) (s t : List (X × Bool)) :
    versionSpace H (s ++ t) ⊆ versionSpace H s := by
  rw [versionSpace_append]
  exact Set.inter_subset_left

/-- One more example `(x, y)` keeps the members of the version space that are `y` at `x`. -/
@[simp]
theorem versionSpace_append_singleton (H : Set (X → Bool)) (s : List (X × Bool)) (x : X)
    (y : Bool) : versionSpace H (s ++ [(x, y)]) = {h ∈ versionSpace H s | h x = y} := by
  ext h
  simp only [versionSpace_append, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_versionSpace,
    List.forall_mem_singleton]
  exact and_congr_right fun hs ↦ and_iff_right hs.1

/-- A sequence is realizable by `H` exactly when its version space is nonempty. -/
theorem isRealizable_iff_versionSpace_nonempty {H : Set (X → Bool)} {s : List (X × Bool)} :
    IsRealizable H s ↔ (versionSpace H s).Nonempty := by
  simp [isRealizable_iff, Set.Nonempty]

/-- The sequence `s ++ t` is realizable by `H` exactly when `t` is realizable by the version
space of `H` after `s`. -/
theorem isRealizable_append_iff {H : Set (X → Bool)} {s t : List (X × Bool)} :
    IsRealizable H (s ++ t) ↔ (versionSpace H s).IsRealizable t := by
  simp only [isRealizable_iff, mem_versionSpace, List.forall_mem_append, and_assoc]

end Set

namespace TauCeti

variable {X : Type*}

/-- The mistake bound of the learner `A` on the class `H`: the supremum in `ℕ∞` of its numbers
of mistakes over all finite sequences realizable by `H`. -/
noncomputable def mistakeBound (A : Learner X) (H : Set (X → Bool)) : ℕ∞ :=
  ⨆ (s : List (X × Bool)) (_ : H.IsRealizable s), (mistakes A s : ℕ∞)

/-- On a realizable sequence a learner makes at most its mistake bound of mistakes. -/
theorem mistakes_le_mistakeBound (A : Learner X) {H : Set (X → Bool)} {s : List (X × Bool)}
    (hs : H.IsRealizable s) : (mistakes A s : ℕ∞) ≤ mistakeBound A H := by
  simpa only [mistakeBound] using
    le_iSup₂ (f := fun s (_ : H.IsRealizable s) ↦ (mistakes A s : ℕ∞)) s hs

/-- A bound on `mistakeBound A H` is a bound on the number of mistakes of `A` on each sequence
realizable by `H`. -/
theorem mistakeBound_le_iff {A : Learner X} {H : Set (X → Bool)} {n : ℕ∞} :
    mistakeBound A H ≤ n ↔ ∀ s, H.IsRealizable s → (mistakes A s : ℕ∞) ≤ n := by
  simpa only [mistakeBound] using
    iSup₂_le_iff (f := fun s (_ : H.IsRealizable s) ↦ (mistakes A s : ℕ∞)) (a := n)

/-- The mistake bound of a learner is monotone in the class. -/
theorem mistakeBound_mono (A : Learner X) {H H' : Set (X → Bool)} (hH : H ⊆ H') :
    mistakeBound A H ≤ mistakeBound A H' :=
  mistakeBound_le_iff.2 fun _ hs ↦ mistakes_le_mistakeBound A (hs.mono hH)

/-- On the empty class every learner has mistake bound `0`. -/
@[simp]
theorem mistakeBound_empty (A : Learner X) : mistakeBound A (∅ : Set (X → Bool)) = 0 :=
  nonpos_iff_eq_zero.1 <| mistakeBound_le_iff.2 fun s hs ↦ absurd hs (Set.not_isRealizable_empty s)

end TauCeti
