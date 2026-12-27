/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Biserial
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.ArrowIdeal

/-!
# Special biserial presentations give biserial algebras

At a vertex, the outgoing arrows generate the radical of the left vertex projective.
Unique continuation makes each arrow ideal uniserial and forces distinct branches to
intersect in zero or a simple module. There are at most two branches. The incoming arrows
give the corresponding decomposition on the right.

See S. Schroll, *Brauer graph algebras*, Definitions 1.2 and 1.4 and Theorem 1.5.
We work directly with the given presentation over an arbitrary field.
-/

public section

namespace TauCeti.PathAlgebra

universe u v w

variable {k : Type w} [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- A special biserial presentation makes the quotient biserial on both sides. -/
theorem IsSpecialBiserialPresentation.isBiserial (h : IsSpecialBiserialPresentation I) :
    IsBiserial (pathAlgebra k Q ⧸ I) := by
  have hr {i j : Q} (a : i ⟶ j) :
      Ideal.Quotient.mk I (ofArrow a) ∈ Ring.jacobson (pathAlgebra k Q ⧸ I) :=
    h.isAdmissibleIdeal.map_arrowIdeal_le_jacobson
      (Ideal.mem_map_of_mem _ (ofArrow_mem_arrowIdeal a))
  have hu := h.hasUniqueContinuation
  apply h.isAdmissibleIdeal.isBiserial_iff_iSup_span_ofArrow.mpr
  constructor
  · intro i
    refine Submodule.isBiserial_iSup_of_card_le_two (h.hasTwoBranches.outgoing i)
      (fun a ↦ submodule_le_total_span_ofArrow hu.successor hr a.2) ?_
    intro a b hab
    exact hu.inf_span_ofArrow_eq_bot_or_isAtom (a := ⟨i, a⟩) (b := ⟨i, b⟩)
      (sigma_mk_injective.ne hab)
  · intro i
    refine Submodule.isBiserial_iSup_of_card_le_two (h.hasTwoBranches.incoming i)
      (fun a ↦ submodule_le_total_span_ofArrow_op hu.predecessor hr a.2) ?_
    rintro ⟨j, a⟩ ⟨l, b⟩ hab
    apply hu.inf_span_ofArrow_eq_bot_or_isAtom_op (a := ⟨j, i, a⟩) (b := ⟨l, i, b⟩)
    exact fun he ↦ hab (by cases he; rfl)

end TauCeti.PathAlgebra
