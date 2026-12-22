/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.ChainCondition
public import TauCeti.SetTheory.Forcing.Distributive
public import TauCeti.SetTheory.Forcing.RegularCompletion.Atoms
public import TauCeti.SetTheory.Forcing.RegularCompletion.Equivalence

/-!
# Chain conditions, distributivity and atomlessness under forcing equivalence

A preorder `P` of forcing conditions with a completion map `e : P → B` into a Boolean algebra is,
through `e`, a dense map into the nonzero elements of `B`
(`TauCeti.Forcing.CompletionMap.toSubtypeNeBot`). Properties of `P` which are invariant under
dense maps are therefore properties of `B` alone, and hence invariants of forcing equivalence:

* the countable chain condition, the Knaster property, σ-linkedness and σ-centeredness hold for
  `P` exactly when they hold for the nonzero elements of `B`, and so they hold for `P` exactly when
  they hold for any preorder forcing equivalent to `P`;
* atomlessness holds for `P` exactly when `B` has no atoms, so it is an invariant of forcing
  equivalence; in particular adjoining a weakest condition to a nonempty preorder preserves it;
* `<κ`-distributivity passes from `P` to the nonzero elements of `B`, and back when `P` is
  separative. So among separative preorders, `<κ`-distributivity is an invariant of forcing
  equivalence, and a distributive preorder makes every separative preorder forcing equivalent to
  it distributive.

Separativity cannot be dropped in the second item: the tails preorder `ℕᵒᵈ` is forcing
equivalent to the one-condition order (`TauCeti.Forcing.forcingEquivalent_orderDual_nat_punit`),
which is countably closed and hence countably distributive, while `ℕᵒᵈ` is not countably
distributive (`TauCeti.Forcing.not_isCountablyDistributive_orderDual_nat`).

## Main declarations

* `TauCeti.Forcing.CompletionMap.isCCC_subtypeNeBot_iff` and its analogues for the Knaster
  property, σ-linkedness and σ-centeredness: the width properties of `P` are those of the nonzero
  elements of `B`.
* `TauCeti.Forcing.CompletionMap.isLtDistributive_subtypeNeBot`,
  `TauCeti.Forcing.CompletionMap.isLtDistributive_subtypeNeBot_iff`: distributivity of `P` and of
  the nonzero elements of `B`.
* `TauCeti.Forcing.ForcingEquivalent.isCCC_iff` and its analogues: invariance of the width
  properties under forcing equivalence.
* `TauCeti.Forcing.ForcingEquivalent.isAtomless_iff`: invariance of atomlessness under forcing
  equivalence.
* `TauCeti.Forcing.isAtomless_withTop_iff`: adjoining a weakest condition preserves atomlessness
  exactly for nonempty preorders.
* `TauCeti.Forcing.ForcingEquivalent.isLtDistributive`,
  `TauCeti.Forcing.ForcingEquivalent.isLtDistributive_iff`: distributivity under forcing
  equivalence, for separative preorders.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapters 14 and 15.
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII.
-/

public section

universe u v w x

namespace TauCeti.Forcing

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q] {κ : Cardinal.{x}}

namespace CompletionMap

variable {B : Type w} [BooleanAlgebra B]

/-- A preorder of conditions is ccc exactly when the nonzero elements of a Boolean algebra it has
a completion map into are. -/
theorem isCCC_subtypeNeBot_iff (e : CompletionMap P B) : IsCCC {b : B // b ≠ ⊥} ↔ IsCCC P :=
  (isCCC_iff_of_isCoinitial_range e.toSubtypeNeBot.monotone
    (fun _ _ ↦ e.exists_le_le_of_toSubtypeNeBot) e.isCoinitial_range_toSubtypeNeBot).symm

/-- A preorder of conditions has the Knaster property exactly when the nonzero elements of a
Boolean algebra it has a completion map into have it. -/
theorem isKnaster_subtypeNeBot_iff (e : CompletionMap P B) :
    IsKnaster {b : B // b ≠ ⊥} ↔ IsKnaster P :=
  (isKnaster_iff_of_isCoinitial_range e.toSubtypeNeBot.monotone
    (fun _ _ ↦ e.exists_le_le_of_toSubtypeNeBot) e.isCoinitial_range_toSubtypeNeBot).symm

/-- A preorder of conditions is σ-linked exactly when the nonzero elements of a Boolean algebra it
has a completion map into are. -/
theorem isSigmaLinked_subtypeNeBot_iff (e : CompletionMap P B) :
    IsSigmaLinked {b : B // b ≠ ⊥} ↔ IsSigmaLinked P :=
  (isSigmaLinked_iff_of_isCoinitial_range e.toSubtypeNeBot.monotone
    (fun _ _ ↦ e.exists_le_le_of_toSubtypeNeBot) e.isCoinitial_range_toSubtypeNeBot).symm

/-- A preorder of conditions is σ-centered exactly when the nonzero elements of a Boolean algebra
it has a completion map into are. -/
theorem isSigmaCentered_subtypeNeBot_iff (e : CompletionMap P B) :
    IsSigmaCentered {b : B // b ≠ ⊥} ↔ IsSigmaCentered P :=
  (isSigmaCentered_iff_of_isCoinitial_range e.toSubtypeNeBot.monotone
    (fun _ _ ↦ e.exists_le_le_of_toSubtypeNeBot) e.isCoinitial_range_toSubtypeNeBot).symm

/-- If a preorder of conditions is `<κ`-distributive, so are the nonzero elements of every Boolean
algebra it has a completion map into. No separativity is needed. -/
theorem isLtDistributive_subtypeNeBot (e : CompletionMap P B) (h : IsLtDistributive κ P) :
    IsLtDistributive κ {b : B // b ≠ ⊥} :=
  h.of_isCoinitial_range ⟨e.toSubtypeNeBot.monotone, e.exists_le_toSubtypeNeBot_le⟩
    e.isCoinitial_range_toSubtypeNeBot

/-- A separative preorder of conditions is `<κ`-distributive exactly when the nonzero elements of a
Boolean algebra it has a completion map into are. -/
theorem isLtDistributive_subtypeNeBot_iff (e : CompletionMap P B)
    (hsep : ∀ p q : P, (∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q) → p ≤ q) :
    IsLtDistributive κ {b : B // b ≠ ⊥} ↔ IsLtDistributive κ P :=
  (isLtDistributive_iff_of_isCoinitial_range e.toSubtypeNeBot.monotone
    (fun _ _ h ↦ (e.apply_le_apply_iff_of_separative hsep).1
      (e.toSubtypeNeBot_le_toSubtypeNeBot_iff.1 h))
    e.isCoinitial_range_toSubtypeNeBot).symm

end CompletionMap

namespace ForcingEquivalent

/-- The countable chain condition is invariant under forcing equivalence. -/
protected theorem isCCC_iff (h : ForcingEquivalent P Q) : IsCCC P ↔ IsCCC Q := by
  obtain ⟨e⟩ := forcingEquivalent_iff_nonempty_completionMap.1 h
  rw [← e.isCCC_subtypeNeBot_iff, regularCompletionMap.isCCC_subtypeNeBot_iff]

/-- The Knaster property is invariant under forcing equivalence. -/
protected theorem isKnaster_iff (h : ForcingEquivalent P Q) : IsKnaster P ↔ IsKnaster Q := by
  obtain ⟨e⟩ := forcingEquivalent_iff_nonempty_completionMap.1 h
  rw [← e.isKnaster_subtypeNeBot_iff, regularCompletionMap.isKnaster_subtypeNeBot_iff]

/-- σ-linkedness is invariant under forcing equivalence. -/
protected theorem isSigmaLinked_iff (h : ForcingEquivalent P Q) :
    IsSigmaLinked P ↔ IsSigmaLinked Q := by
  obtain ⟨e⟩ := forcingEquivalent_iff_nonempty_completionMap.1 h
  rw [← e.isSigmaLinked_subtypeNeBot_iff, regularCompletionMap.isSigmaLinked_subtypeNeBot_iff]

/-- σ-centeredness is invariant under forcing equivalence. -/
protected theorem isSigmaCentered_iff (h : ForcingEquivalent P Q) :
    IsSigmaCentered P ↔ IsSigmaCentered Q := by
  obtain ⟨e⟩ := forcingEquivalent_iff_nonempty_completionMap.1 h
  rw [← e.isSigmaCentered_subtypeNeBot_iff,
    regularCompletionMap.isSigmaCentered_subtypeNeBot_iff]

/-- Atomlessness is invariant under forcing equivalence: it says that the completion has no
atoms. -/
protected theorem isAtomless_iff (h : ForcingEquivalent P Q) : IsAtomless P ↔ IsAtomless Q := by
  obtain ⟨e⟩ := forcingEquivalent_iff_nonempty_completionMap.1 h
  rw [← e.forall_not_isAtom_iff, regularCompletionMap.forall_not_isAtom_iff]

/-- A separative preorder forcing equivalent to a `<κ`-distributive preorder is `<κ`-distributive.
The tails preorder `ℕᵒᵈ` shows that separativity cannot be dropped
(`TauCeti.Forcing.forcingEquivalent_orderDual_nat_punit`). -/
theorem isLtDistributive (h : ForcingEquivalent P Q)
    (hsep : ∀ p q : Q, (∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q) → p ≤ q) (hP : IsLtDistributive κ P) :
    IsLtDistributive κ Q := by
  obtain ⟨e⟩ := forcingEquivalent_iff_nonempty_completionMap.1 h
  exact (regularCompletionMap.isLtDistributive_subtypeNeBot_iff hsep).1
    (e.isLtDistributive_subtypeNeBot hP)

/-- Among separative preorders, `<κ`-distributivity is invariant under forcing equivalence. -/
protected theorem isLtDistributive_iff (h : ForcingEquivalent P Q)
    (hsepP : ∀ p q : P, (∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q) → p ≤ q)
    (hsepQ : ∀ p q : Q, (∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q) → p ≤ q) :
    IsLtDistributive κ P ↔ IsLtDistributive κ Q :=
  ⟨h.isLtDistributive hsepQ, h.symm.isLtDistributive hsepP⟩

end ForcingEquivalent

/-- Adjoining a weakest condition to a preorder gives an atomless preorder exactly when the
preorder is nonempty and atomless. For empty `P`, the only condition of `WithTop P` is `⊤`. -/
theorem isAtomless_withTop_iff : IsAtomless (WithTop P) ↔ Nonempty P ∧ IsAtomless P := by
  refine ⟨fun h ↦ ?_, fun ⟨hne, hP⟩ ↦ (forcingEquivalent_withTop_iff.2 hne).isAtomless_iff.1 hP⟩
  -- Two incompatible conditions of `WithTop P` cannot both be `⊤`.
  have hne : Nonempty P := by
    obtain ⟨q, -, r, -, hqr⟩ := isAtomless_iff.1 h ⊤
    induction q using WithTop.recTopCoe with
    | top =>
      induction r using WithTop.recTopCoe with
      | top => exact (hqr ⟨⊤, le_rfl, le_rfl⟩).elim
      | coe r => exact ⟨r⟩
    | coe q => exact ⟨q⟩
  exact ⟨hne, (forcingEquivalent_withTop_iff.2 hne).isAtomless_iff.2 h⟩

/-- The tails preorder `ℕᵒᵈ`, with larger numbers stronger, is forcing equivalent to the
one-condition order: any two of its conditions are compatible. The one-condition order is
countably distributive while `ℕᵒᵈ` is not
(`TauCeti.Forcing.not_isCountablyDistributive_orderDual_nat`), so distributivity is not an
invariant of forcing equivalence for non-separative preorders. -/
theorem forcingEquivalent_orderDual_nat_punit : ForcingEquivalent ℕᵒᵈ PUnit.{w + 1} :=
  forcingEquivalent_punit_iff.2 ⟨inferInstance, fun p q ↦ ⟨min p q, min_le_left p q,
    min_le_right p q⟩⟩

end TauCeti.Forcing
