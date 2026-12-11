/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms
public import TauCeti.SetTheory.Forcing.Atomless
public import TauCeti.SetTheory.Forcing.RegularCompletion

/-!
# Atoms of the regular-open completion

The atoms of a Boolean algebra `B` into which a preorder `P` of forcing conditions has a completion
map `e` are read off from `P`. A condition `p` has an atom `e p` as image exactly when any two
strengthenings of `p` are compatible, and every atom of `B` is such an image. Consequently:

* `B` has no atoms exactly when `P` is atomless in the forcing sense
  (`TauCeti.Forcing.IsAtomless`): every condition has two incompatible strengthenings.
* `B` is atomic exactly when every condition can be strengthened to one whose strengthenings are
  pairwise compatible.

These characterizations apply in particular to the regular-open completion `RO(P)`.

## Main declarations

* `TauCeti.Forcing.CompletionMap.isAtom_apply_iff`: the image of `p` is an atom exactly when any
  two strengthenings of `p` are compatible.
* `TauCeti.Forcing.CompletionMap.exists_apply_eq_of_isAtom`: every atom is the image of a
  condition.
* `TauCeti.Forcing.CompletionMap.forall_not_isAtom_iff`: `B` has no atoms exactly when every
  condition has two incompatible strengthenings.
* `TauCeti.Forcing.CompletionMap.isAtomic_iff`: `B` is atomic exactly when every condition has a
  strengthening whose strengthenings are pairwise compatible.
* `TauCeti.Forcing.forall_not_isAtom_regularCompletion_iff`: atomless forcing has an atomless
  regular-open completion, and conversely.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
-/

public section

namespace TauCeti.Forcing

variable {P : Type*} [Preorder P]

namespace CompletionMap

variable {B : Type*} [BooleanAlgebra B] (e : CompletionMap P B) {p : P} {b : B}

/-- The image of a condition `p` is an atom exactly when any two strengthenings of `p` are
compatible. -/
theorem isAtom_apply_iff : IsAtom (e p) ↔ ∀ q ≤ p, ∀ r ≤ p, ∃ s, s ≤ q ∧ s ≤ r := by
  refine ⟨fun h q hq r hr ↦ e.inf_ne_bot_iff.1 ?_, fun h ↦ isAtom_iff_le_of_ge.2
    ⟨e.ne_bot p, fun b hb hbp ↦ ?_⟩⟩
  · rw [(h.le_iff_eq (e.ne_bot q)).1 (OrderHomClass.mono e hq),
      (h.le_iff_eq (e.ne_bot r)).1 (OrderHomClass.mono e hr), inf_idem]
    exact e.ne_bot p
  · obtain ⟨q, hqp, hqb⟩ := e.exists_le_apply_le_of_le hb hbp
    exact e.le_of_forall_le_exists_le fun r hrp ↦
      (h r hrp q hqp).imp fun s hs ↦ ⟨hs.1, (OrderHomClass.mono e hs.2).trans hqb⟩

/-- Every atom is the image of a condition. -/
theorem exists_apply_eq_of_isAtom (hb : IsAtom b) : ∃ p, e p = b :=
  (e.exists_le hb.ne_bot).imp fun p ↦ (hb.le_iff_eq (e.ne_bot p)).1

include e in
/-- There is an atom exactly when some condition has pairwise compatible strengthenings. -/
theorem exists_isAtom_iff :
    (∃ b : B, IsAtom b) ↔ ∃ p : P, ∀ q ≤ p, ∀ r ≤ p, ∃ s, s ≤ q ∧ s ≤ r := by
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ⟨e p, e.isAtom_apply_iff.2 hp⟩⟩
  obtain ⟨p, rfl⟩ := e.exists_apply_eq_of_isAtom hb
  exact ⟨p, e.isAtom_apply_iff.1 hb⟩

include e in
/-- There are no atoms exactly when every condition has two incompatible strengthenings: atomless
forcing has an atomless completion, and conversely. -/
theorem forall_not_isAtom_iff : (∀ b : B, ¬IsAtom b) ↔ IsAtomless P := by
  rw [isAtomless_iff]
  refine ⟨fun h p ↦ by_contra fun hp ↦ h (e p) (e.isAtom_apply_iff.2 fun q hq r hr ↦
    by_contra fun hqr ↦ hp ⟨q, hq, r, hr, hqr⟩), fun h b hb ↦ ?_⟩
  obtain ⟨p, hp⟩ := e.exists_isAtom_iff.1 ⟨b, hb⟩
  obtain ⟨q, hq, r, hr, hqr⟩ := h p
  exact hqr (hp q hq r hr)

include e in
/-- The Boolean algebra is atomic exactly when every condition has a strengthening whose
strengthenings are pairwise compatible. -/
theorem isAtomic_iff :
    IsAtomic B ↔ ∀ p : P, ∃ q ≤ p, ∀ r ≤ q, ∀ s ≤ q, ∃ t, t ≤ r ∧ t ≤ s := by
  refine ⟨fun h p ↦ ?_, fun h ↦ ⟨fun b ↦ or_iff_not_imp_left.2 fun hb ↦ ?_⟩⟩
  · obtain ⟨a, ha, hap⟩ := (h.eq_bot_or_exists_atom_le (e p)).resolve_left (e.ne_bot p)
    obtain ⟨q, hqp, hqa⟩ := e.exists_le_apply_le_of_le ha.ne_bot hap
    rw [← (ha.le_iff_eq (e.ne_bot q)).1 hqa] at ha
    exact ⟨q, hqp, e.isAtom_apply_iff.1 ha⟩
  · obtain ⟨p, hpb⟩ := e.exists_le hb
    obtain ⟨q, hqp, hq⟩ := h p
    exact ⟨e q, e.isAtom_apply_iff.2 hq, (OrderHomClass.mono e hqp).trans hpb⟩

end CompletionMap

variable {p : P}

/-- The image of a condition `p` in `RO(P)` is an atom exactly when any two strengthenings of `p`
are compatible. -/
theorem isAtom_regularCondition_iff :
    IsAtom (regularCondition p) ↔ ∀ q ≤ p, ∀ r ≤ p, ∃ s, s ≤ q ∧ s ≤ r := by
  rw [← regularCompletionMap.isAtom_apply_iff, coe_regularCompletionMap]

/-- `RO(P)` has an atom exactly when some condition has pairwise compatible strengthenings. -/
theorem exists_isAtom_regularCompletion_iff :
    (∃ b : RegularCompletion P, IsAtom b) ↔
      ∃ p : P, ∀ q ≤ p, ∀ r ≤ p, ∃ s, s ≤ q ∧ s ≤ r :=
  regularCompletionMap.exists_isAtom_iff

/-- Atomless forcing has an atomless completion: `RO(P)` has no atoms exactly when every condition
has two incompatible strengthenings. -/
theorem forall_not_isAtom_regularCompletion_iff :
    (∀ b : RegularCompletion P, ¬IsAtom b) ↔ IsAtomless P :=
  regularCompletionMap.forall_not_isAtom_iff

/-- `RO(P)` is atomic exactly when every condition has a strengthening whose strengthenings are
pairwise compatible. -/
theorem isAtomic_regularCompletion_iff :
    IsAtomic (RegularCompletion P) ↔ ∀ p : P, ∃ q ≤ p, ∀ r ≤ q, ∀ s ≤ q, ∃ t, t ≤ r ∧ t ≤ s :=
  regularCompletionMap.isAtomic_iff

end TauCeti.Forcing
