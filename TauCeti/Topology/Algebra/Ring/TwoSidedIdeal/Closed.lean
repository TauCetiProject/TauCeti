/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal.Basic

/-!
# The lattice of closed two-sided ideals

The closed two-sided ideals of a semitopological nonunital ring form a complete lattice.
Infima are intersections and suprema are closures of suprema of ideals. In a C⋆-algebra the
supremum of two closed ideals is their sum (`TauCeti.ClosedIdeal.val_sup`).

## Main declarations

* `TauCeti.ClosedIdeal`: the closed two-sided ideals, with their complete lattice structure.
-/

public section

namespace TauCeti

variable (A : Type*) [NonUnitalNonAssocRing A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [SeparatelyContinuousMul A]

/-- The closed two-sided ideals of a semitopological nonunital ring. -/
abbrev ClosedIdeal : Type _ := {I : TwoSidedIdeal A // IsClosed (I : Set A)}

namespace ClosedIdeal

variable {A}

instance instIsClosed (I : ClosedIdeal A) : IsClosed (I.val : Set A) := I.property

instance instCompleteLattice : CompleteLattice (ClosedIdeal A) :=
  (ClosureOperator.ofPred TwoSidedIdeal.topologicalClosure
    (fun I : TwoSidedIdeal A ↦ IsClosed (I : Set A)) TwoSidedIdeal.le_topologicalClosure
    TwoSidedIdeal.isClosed_topologicalClosure
    (fun {_ _} h hJ ↦ (TwoSidedIdeal.topologicalClosure_le_iff _ _ hJ).mpr h)).gi
      |>.liftCompleteLattice

@[simp]
theorem val_sInf (s : Set (ClosedIdeal A)) : (sInf s).val = sInf (Subtype.val '' s) := (rfl)

@[simp]
theorem val_inf (I J : ClosedIdeal A) : (I ⊓ J).val = I.val ⊓ J.val := (rfl)

@[simp]
theorem val_top : (⊤ : ClosedIdeal A).val = ⊤ := (rfl)

/-- The bottom closed ideal is the closure of the zero ideal. -/
theorem val_bot_eq_topologicalClosure :
    (⊥ : ClosedIdeal A).val = (⊥ : TwoSidedIdeal A).topologicalClosure :=
  (rfl)

@[simp]
theorem val_bot [T1Space A] : (⊥ : ClosedIdeal A).val = ⊥ := by
  rw [val_bot_eq_topologicalClosure, TwoSidedIdeal.topologicalClosure_eq_self]

/-- The supremum of two closed ideals is the closure of their supremum as ideals. -/
theorem val_sup_eq_topologicalClosure (I J : ClosedIdeal A) :
    (I ⊔ J).val = (I.val ⊔ J.val).topologicalClosure :=
  (rfl)

/-- The supremum of closed ideals is the closure of their supremum as ideals. -/
@[simp]
theorem val_sSup (s : Set (ClosedIdeal A)) :
    (sSup s).val = (sSup (Subtype.val '' s)).topologicalClosure :=
  (rfl)

end ClosedIdeal

end TauCeti
