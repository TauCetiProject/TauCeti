/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Multisegment.Basic
import TauCeti.Data.Fintype.Fiber
import Mathlib.Logic.Equiv.Sum

/-!
# Occurrence labels of a sum of multisegments

The chosen occurrence enumeration of a sum need not be the concatenation of the chosen
enumerations of its summands. `TauCeti.Multisegment.occurrenceAddEquiv` matches these enumerations
while preserving their interval values. It retains distinct copies of repeated intervals.
`TauCeti.Multisegment.standardIndexAddEquiv` lifts this matching to occurrence–degree labels,
so the standard interval bases can be concatenated without changing any degree.
-/

public section

namespace TauCeti.Multisegment

private theorem exists_occurrenceAddEquiv (m n : Multisegment) :
    ∃ e : Fin m.card ⊕ Fin n.card ≃ Fin (m + n).card,
      occurrenceInterval (m + n) ∘ e = Sum.elim (occurrenceInterval m) (occurrenceInterval n) := by
  apply Function.exists_equiv_of_occCount_eq
  intro s
  rw [Function.occCount_def, Nat.card_congr (Equiv.subtypeSum), Nat.card_sum]
  dsimp only [Sum.elim]
  simp only [← Function.occCount_def, Function.occCount_eq_card_filter,
    card_filter_occurrenceInterval_eq, Multiset.count_add]

/-- A value-preserving matching of the occurrences in two summands with those of their sum. -/
noncomputable def occurrenceAddEquiv (m n : Multisegment) :
    Fin m.card ⊕ Fin n.card ≃ Fin (m + n).card :=
  (exists_occurrenceAddEquiv m n).choose

/-- Matching occurrences of a sum preserves their intervals, including repeated copies. -/
@[simp]
theorem occurrenceInterval_occurrenceAddEquiv (m n : Multisegment)
    (i : Fin m.card ⊕ Fin n.card) :
    occurrenceInterval (m + n) (occurrenceAddEquiv m n i) =
      Sum.elim (occurrenceInterval m) (occurrenceInterval n) i :=
  congrFun (exists_occurrenceAddEquiv m n).choose_spec i

/-- The standard labels of a sum are the disjoint union of the labels of its summands. -/
noncomputable def standardIndexAddEquiv (m n : Multisegment) :
    StandardIndex m ⊕ StandardIndex n ≃ StandardIndex (m + n) :=
  (Equiv.sumSigmaDistrib fun i : Fin m.card ⊕ Fin n.card ↦
    Set.Icc (Sum.elim (occurrenceInterval m) (occurrenceInterval n) i).fst
      (Sum.elim (occurrenceInterval m) (occurrenceInterval n) i).snd).symm.trans
    (Equiv.sigmaCongr (occurrenceAddEquiv m n) fun i ↦
      Equiv.subtypeEquivRight fun a ↦ by rw [occurrenceInterval_occurrenceAddEquiv])

/-- The occurrence of a matched standard label is the matched original occurrence. -/
@[simp]
theorem fst_standardIndexAddEquiv (m n : Multisegment) (x : StandardIndex m ⊕ StandardIndex n) :
    (standardIndexAddEquiv m n x).1 =
      occurrenceAddEquiv m n (Sum.map Sigma.fst Sigma.fst x) := by
  cases x <;> rfl

/-- Matching standard labels leaves their integer degrees unchanged. -/
@[simp]
theorem coe_snd_standardIndexAddEquiv (m n : Multisegment)
    (x : StandardIndex m ⊕ StandardIndex n) :
    ((standardIndexAddEquiv m n x).2 : ℤ) = Sum.elim (fun x ↦ (x.2 : ℤ))
      (fun x ↦ (x.2 : ℤ)) x := by
  cases x <;> rfl

end TauCeti.Multisegment
