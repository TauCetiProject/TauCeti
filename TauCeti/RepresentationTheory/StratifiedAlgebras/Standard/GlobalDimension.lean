/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.GlobalDimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.SimpleDimension

/-!
# Global dimension from projective dimensions of standards

When the standards have division endomorphism rings, their common projective
dimension bound gives a global dimension bound after adding the Krull dimension
of the label order.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [PartialOrder I]
  {D : LabelledCovers.{u, v} R I} [IsSemiprimaryRing R] [EnoughInjectives (ModuleCat.{v} R)]

namespace HasDivisionStandardEnds

variable {d : WithBot ℕ∞}

/-- A uniform bound for standards gives a global bound after adding the maximal
number of strict steps in the order. -/
theorem globalDimension_le_krullDim_add (h : HasDivisionStandardEnds D)
    (hd : ∀ i, projectiveDimension (standardQuotient D.P i) ≤ d) :
    globalDimension.{v} R ≤ Order.krullDim I + d := by
  rw [D.globalDimension_eq_iSup_simple]
  exact iSup_le fun i ↦ (h.projectiveDimension_simple_le i (fun j _ ↦ hd j)).trans
    (add_le_add (Order.height_le_krullDim i) le_rfl)

end HasDivisionStandardEnds

end TauCeti.StratifiedAlgebras
