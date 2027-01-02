/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Multisegment.Basic
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Occurrence labels under right truncation

Right truncation deletes singleton occurrences and shortens every other occurrence exactly once.
The equivalence `TauCeti.Multisegment.truncationOccurrenceEquiv` matches its occurrence labels
with the nonsingleton occurrences of the original multisegment, retaining repeated intervals.
It supplies the labels for embeddings of truncated interval blocks into actual operator images.

The interval convention follows Atobe–Kondo–Yasuda, *Local newforms for the general linear groups
over a non-archimedean local field*, §3.1, pp.14–15.
-/

public section

namespace TauCeti.Multisegment

/-- Extending the surviving shortened intervals recovers exactly the nonsingleton occurrences. -/
theorem map_extendRight_rightTruncate (m : Multisegment) :
    (rightTruncate m).map IntInterval.extendRight = m.filter (fun s ↦ s.fst < s.snd) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons s m ih =>
    rw [rightTruncate_cons, Multiset.filter_cons]
    by_cases h : s.fst < s.snd
    · rw [IntInterval.shorten_of_lt h]
      simp only [Multiset.map_cons, ih, ite_eq_left h]
      congr 2
      apply NonemptyInterval.ext
      apply Prod.ext <;> simp [IntInterval.fst_extendRight, IntInterval.snd_extendRight]
    · have hs : s.fst = s.snd := le_antisymm s.fst_le_snd (le_of_not_gt h)
      rw [(IntInterval.shorten_eq_none_iff s).mpr hs]
      simp [h, ih]

private theorem exists_truncationOccurrenceEquiv (m : Multisegment) :
    ∃ e : Fin (rightTruncate m).card ≃
        {i : Fin m.card // (occurrenceInterval m i).fst < (occurrenceInterval m i).snd},
      ∀ j, occurrenceInterval m (e j).val =
        (occurrenceInterval (rightTruncate m) j).extendRight := by
  classical
  have h : (Finset.univ.val.map fun j : Fin (rightTruncate m).card ↦
      (occurrenceInterval (rightTruncate m) j).extendRight) =
      Finset.univ.val.map (fun i : {i : Fin m.card //
        (occurrenceInterval m i).fst < (occurrenceInterval m i).snd} ↦
          occurrenceInterval m i.val) := by
    have hleft := map_extendRight_rightTruncate m
    rw [← map_univ_occurrenceInterval (rightTruncate m), Multiset.map_map] at hleft
    have hright := Finset.univ_val_map_subtype_restrict (occurrenceInterval m)
      (fun i ↦ (occurrenceInterval m i).fst < (occurrenceInterval m i).snd)
    rw [Finset.filter_val] at hright
    have hfilter := Multiset.filter_map (fun s : IntInterval ↦ s.fst < s.snd)
      (occurrenceInterval m) Finset.univ.val
    rw [map_univ_occurrenceInterval] at hfilter
    exact hleft.trans (hfilter.trans hright.symm)
  obtain ⟨e, he⟩ := Function.exists_equiv_of_occCount_eq
    (u := fun j : Fin (rightTruncate m).card ↦
      (occurrenceInterval (rightTruncate m) j).extendRight)
    (v := fun i : {i : Fin m.card //
      (occurrenceInterval m i).fst < (occurrenceInterval m i).snd} ↦
        occurrenceInterval m i.val) (fun s ↦ by
    rw [Function.occCount_eq_count_map_univ, Function.occCount_eq_count_map_univ, h])
  exact ⟨e, fun j ↦ congrFun he j⟩

/-- Match the occurrences after right truncation with the original nonsingleton occurrences. -/
noncomputable def truncationOccurrenceEquiv (m : Multisegment) :
    Fin (rightTruncate m).card ≃
      {i : Fin m.card // (occurrenceInterval m i).fst < (occurrenceInterval m i).snd} :=
  (exists_truncationOccurrenceEquiv m).choose

/-- The original interval of a matched occurrence is the right extension of its truncation. -/
@[simp]
theorem occurrenceInterval_truncationOccurrenceEquiv (m : Multisegment)
    (j : Fin (rightTruncate m).card) :
    occurrenceInterval m (truncationOccurrenceEquiv m j).val =
      (occurrenceInterval (rightTruncate m) j).extendRight :=
  (exists_truncationOccurrenceEquiv m).choose_spec j

end TauCeti.Multisegment
