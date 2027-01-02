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

variable [CommRing k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- If the original ideal has unique continuation, so does the induced ideal. -/
theorem hasUniqueContinuation_ideal (h : HasUniqueContinuation I) :
    HasUniqueContinuation (ideal I) where
  successor := by
    intro i j a
    refine @Function.Injective.subsingleton _ _ _
      (Subtype.map_injective ?_ ((inclusion I).star_injective j))
      (h.successor ((inclusion I).map a))
    rintro ⟨l, b⟩ hb h'
    rw [Prefunctor.star_apply] at h'
    exact hb ((ofArrow_mul_ofArrow_mem_ideal a b).mpr h')
  predecessor := by
    intro i j a
    refine @Function.Injective.subsingleton _ _ _
      (Subtype.map_injective ?_ ((inclusion I).costar_injective i))
      (h.predecessor ((inclusion I).map a))
    rintro ⟨l, b⟩ hb h'
    rw [Prefunctor.costar_apply] at h'
    exact hb ((ofArrow_mul_ofArrow_mem_ideal b a).mpr h')

/-- A bounded monomial presentation with the two special biserial bounds becomes
a string presentation after removal of all zero vertices and arrows. -/
theorem isStringPresentation_ideal (h : IsMonomialIdeal I) (hn : ∃ n : ℕ, arrowIdeal k Q ^ n ≤ I)
    (hb : HasTwoBranches Q) (hc : HasUniqueContinuation I) :
    IsStringPresentation (ideal I) :=
  ⟨⟨isAdmissibleIdeal_ideal h hn, hb.of_quiverEmbedding (inclusion I),
      hasUniqueContinuation_ideal hc⟩,
    isMonomialIdeal_ideal h⟩

end TauCeti.PathAlgebra.SurvivingQuiver
