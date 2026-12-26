/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Deletion
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.PathClassQuotient

/-!
# Quotients of string algebras by paths

Adding zero relations to a string presentation preserves monomiality and can only
remove continuations. It may kill vertices and arrows. Deleting these restores
admissibility and presents the quotient by the classes of the prescribed paths.
The algebra equivalence is `TauCeti.PathAlgebra.SurvivingQuiver.quotQuotEquiv`.
-/

public section

namespace TauCeti.PathAlgebra

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

variable [CommRing k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (S : Set (Quiver.TotalPath Q))

/-- Quotienting a string algebra by any set of path classes gives a string algebra.
The equivalence `SurvivingQuiver.quotQuotEquiv` identifies the algebras. -/
theorem IsStringPresentation.pathQuotient (h : IsStringPresentation I) :
    IsStringPresentation
      (SurvivingQuiver.ideal ((pathClassIdeal I S).comap (Ideal.Quotient.mk I))) := by
  have hb := h.isSpecialBiserialPresentation
  obtain ⟨n, hn⟩ := hb.isAdmissibleIdeal.exists_arrowIdeal_pow_le
  have hle : I ≤ (pathClassIdeal I S).comap (Ideal.Quotient.mk I) :=
    Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap _)
  refine SurvivingQuiver.isStringPresentation_ideal ?_ ⟨n, hn.trans hle⟩ hb.hasTwoBranches
    (hb.hasUniqueContinuation.mono hle)
  rw [comap_pathClassIdeal]
  exact h.isMonomialIdeal.sup (isMonomialIdeal_span S)

end TauCeti.PathAlgebra
