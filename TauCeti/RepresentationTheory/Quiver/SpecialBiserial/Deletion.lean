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
    (ENat.card_le_card_of_injective ((inclusion I).star_injective i)).trans
      (h.outgoing ((inclusion I).obj i))
  incoming i :=
    (ENat.card_le_card_of_injective ((inclusion I).costar_injective i)).trans
      (h.incoming ((inclusion I).obj i))

variable [CommRing k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- If the original ideal has unique continuation, so does the induced ideal. -/
theorem hasUniqueContinuation_ideal (h : HasUniqueContinuation I) :
    HasUniqueContinuation (ideal I) where
  successor := by
    intro i j a
    refine @Function.Injective.subsingleton _ _ _
      (Subtype.map_injective ?_ ((inclusion I).star_injective j))
      (h.successor ((inclusion I).map a))
    exact fun b hb h' => hb ((ofArrow_mul_ofArrow_mem_ideal a b.2).mpr h')
  predecessor := by
    intro i j a
    refine @Function.Injective.subsingleton _ _ _
      (Subtype.map_injective ?_ ((inclusion I).costar_injective i))
      (h.predecessor ((inclusion I).map a))
    exact fun b hb h' => hb ((ofArrow_mul_ofArrow_mem_ideal b.2 a).mpr h')

/-- A bounded monomial presentation with the two special biserial bounds becomes
a string presentation after removal of all zero vertices and arrows. -/
theorem isStringPresentation_ideal (h : IsMonomialIdeal I) (hn : ∃ n : ℕ, arrowIdeal k Q ^ n ≤ I)
    (hb : HasTwoBranches Q) (hc : HasUniqueContinuation I) :
    IsStringPresentation (ideal I) :=
  ⟨⟨isAdmissibleIdeal_ideal h hn, hasTwoBranches I hb, hasUniqueContinuation_ideal hc⟩,
    isMonomialIdeal_ideal h⟩

end TauCeti.PathAlgebra.SurvivingQuiver
