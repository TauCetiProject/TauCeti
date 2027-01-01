/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Opposite
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic

/-!
# Opposite special biserial presentations

Reversing every arrow of a special biserial presentation `(Q, I)` yields a special biserial
presentation `(Qᵒᵖ, I.oppositeIdeal)`. Its bound quiver algebra is `(kQ ⧸ I)ᵐᵒᵖ` by
`Ideal.oppositeQuotientAlgEquiv`. Incoming and outgoing arrows are exchanged, as are unique
surviving successors and predecessors.
-/

public section

namespace TauCeti.PathAlgebra

open TauCeti.Quiver

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q]

/-- Reversing arrows swaps incoming and outgoing branch bounds. -/
theorem HasTwoBranches.opposite (h : HasTwoBranches Q) : HasTwoBranches Qᵒᵖ where
  outgoing i := (ENat.card_congr (outgoingOpEquiv i)).trans_le (h.incoming i.unop)
  incoming i := (ENat.card_congr (incomingOpEquiv i)).trans_le (h.outgoing i.unop)

variable [CommSemiring k] [Finite Q] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- Unique surviving successors become unique surviving predecessors in the opposite quiver. -/
theorem HasUniqueSuccessor.opposite (h : HasUniqueSuccessor I) :
    HasUniquePredecessor I.oppositeIdeal := fun {i _} a ↦
  ((incomingOpEquiv i).subtypeEquiv fun b ↦ by
    simpa using (I.ofArrow_mul_ofArrow_mem_oppositeIdeal_iff b.2 a).not).subsingleton_congr.mpr
      (h a.unop)

/-- Unique surviving predecessors become unique surviving successors in the opposite quiver. -/
theorem HasUniquePredecessor.opposite (h : HasUniquePredecessor I) :
    HasUniqueSuccessor I.oppositeIdeal := fun {_ j} a ↦
  ((outgoingOpEquiv j).subtypeEquiv fun b ↦ by
    simpa using (I.ofArrow_mul_ofArrow_mem_oppositeIdeal_iff a b.2).not).subsingleton_congr.mpr
      (h a.unop)

/-- Unique continuation passes to the opposite quiver. -/
theorem HasUniqueContinuation.opposite (h : HasUniqueContinuation I) :
    HasUniqueContinuation I.oppositeIdeal :=
  ⟨HasUniquePredecessor.opposite h.predecessor, HasUniqueSuccessor.opposite h.successor⟩

/-- Special biseriality of a presentation passes to the opposite quiver. -/
theorem IsSpecialBiserialPresentation.opposite (h : IsSpecialBiserialPresentation I) :
    IsSpecialBiserialPresentation I.oppositeIdeal :=
  ⟨h.isAdmissibleIdeal.opposite, h.hasTwoBranches.opposite, h.hasUniqueContinuation.opposite⟩

end TauCeti.PathAlgebra
