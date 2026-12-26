/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Deletion
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic

/-!
# Admissible string presentations after deletion

If a monomial ideal kills all sufficiently long paths, its restriction to the
surviving quiver is admissible. Neither the number of incident arrows nor the
number of nonzero continuations can increase under this operation.
-/

public section

namespace TauCeti.PathAlgebra.SurvivingQuiver

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- Deletion preserves both incidence bounds, counting parallel arrows separately. -/
theorem hasTwoBranches [Semiring k] (I : Ideal (pathAlgebra k Q)) (h : HasTwoBranches Q) :
    HasTwoBranches (SurvivingQuiver I) where
  outgoing i :=
    (ENat.card_le_card_of_injective (inclusion_star_injective I i)).trans
      (h.outgoing (Subtype.val i))
  incoming i :=
    (ENat.card_le_card_of_injective (inclusion_costar_injective I i)).trans
      (h.incoming (Subtype.val i))

variable [CommRing k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- If the original ideal has unique continuation, so does the induced ideal. -/
theorem hasUniqueContinuation_ideal (h : HasUniqueContinuation I) :
    HasUniqueContinuation (ideal I) where
  successor := by
    intro i j a
    refine ⟨fun b c => Subtype.ext (inclusion_star_injective I j ?_)⟩
    exact congrArg Subtype.val ((h.successor (Subtype.val a)).allEq
      ⟨(inclusion I).star j b.val, fun hb =>
        b.property ((ofArrow_mul_ofArrow_mem_ideal a b.val.2).mpr hb)⟩
      ⟨(inclusion I).star j c.val, fun hc =>
        c.property ((ofArrow_mul_ofArrow_mem_ideal a c.val.2).mpr hc)⟩)
  predecessor := by
    intro i j a
    refine ⟨fun b c => Subtype.ext (inclusion_costar_injective I i ?_)⟩
    exact congrArg Subtype.val ((h.predecessor (Subtype.val a)).allEq
      ⟨(inclusion I).costar i b.val, fun hb =>
        b.property ((ofArrow_mul_ofArrow_mem_ideal b.val.2 a).mpr hb)⟩
      ⟨(inclusion I).costar i c.val, fun hc =>
        c.property ((ofArrow_mul_ofArrow_mem_ideal c.val.2 a).mpr hc)⟩)

/-- A bounded monomial presentation with the two special biserial bounds becomes
a string presentation after removal of all zero vertices and arrows. -/
theorem isStringPresentation_ideal (h : IsMonomialIdeal I) (hn : ∃ n : ℕ, arrowIdeal k Q ^ n ≤ I)
    (hb : HasTwoBranches Q) (hc : HasUniqueContinuation I) :
    IsStringPresentation (ideal I) :=
  ⟨⟨isAdmissibleIdeal_ideal h hn, hasTwoBranches I hb, hasUniqueContinuation_ideal hc⟩,
    isMonomialIdeal_ideal h⟩

end TauCeti.PathAlgebra.SurvivingQuiver
