/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Coordinates
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Basic

/-!
# The basis of a monomial path algebra quotient

The classes of paths outside a monomial ideal form a basis of the quotient. The quotient
coordinates of a representative are its original path coordinates restricted to these paths.
-/

public section

namespace TauCeti.PathAlgebra

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- A path that survives in the quotient by the ideal `I`. -/
abbrev SurvivingPath [Semiring k] (I : Ideal (pathAlgebra k Q)) :=
  {p : Quiver.TotalPath Q // (ofPath p : pathAlgebra k Q) ∉ I}

variable [Ring k] {I : Ideal (pathAlgebra k Q)}

/-- The quotient by a monomial ideal has the surviving paths as a basis. -/
noncomputable def IsMonomialIdeal.quotientBasis (h : IsMonomialIdeal I) :
    Module.Basis (SurvivingPath I) k (pathAlgebra k Q ⧸ I) :=
  pathQuotientBasis (s := {p : Quiver.TotalPath Q | ofPath p ∉ I}) (by
    ext x
    rw [mem_ker_pathCoords_iff, Submodule.restrictScalars_mem, h.mem_iff]
    simp only [Set.mem_ofPred_eq, not_not])

/-- The surviving-path basis reads the original coordinate of a quotient representative. -/
@[simp]
theorem IsMonomialIdeal.quotientBasis_repr_mk (h : IsMonomialIdeal I)
    (x : pathAlgebra k Q) (p : SurvivingPath I) :
    h.quotientBasis.repr (Submodule.Quotient.mk x) p = (pathAlgebraBasis k Q).repr x p.val := by
  rw [IsMonomialIdeal.quotientBasis, pathQuotientBasis_repr_mk, pathCoords_apply,
    Finsupp.subtypeDomain_apply]

/-- For a two-sided ideal, `Ideal.Quotient.mk_eq_mk` makes the ring quotient map the
simp normal form of the representative. Its coordinates are the same path coefficients. -/
@[simp]
theorem IsMonomialIdeal.quotientBasis_repr_ideal_mk [I.IsTwoSided] (h : IsMonomialIdeal I)
    (x : pathAlgebra k Q) (p : SurvivingPath I) :
    h.quotientBasis.repr (Ideal.Quotient.mk I x) p = (pathAlgebraBasis k Q).repr x p.val := by
  rw [IsMonomialIdeal.quotientBasis, pathQuotientBasis_repr_ideal_mk, pathCoords_apply,
    Finsupp.subtypeDomain_apply]

/-- A surviving path represents its corresponding basis vector in the quotient. -/
@[simp]
theorem IsMonomialIdeal.quotientBasis_apply (h : IsMonomialIdeal I) (p : SurvivingPath I) :
    h.quotientBasis p = Submodule.Quotient.mk (ofPath p.val) := by
  rw [IsMonomialIdeal.quotientBasis, pathQuotientBasis_apply]

/-- The finite rank of the monomial quotient is the number of surviving paths. If there are
infinitely many surviving paths, both sides are zero. -/
theorem IsMonomialIdeal.finrank_quotient [StrongRankCondition k] (h : IsMonomialIdeal I) :
    Module.finrank k (pathAlgebra k Q ⧸ I) = Nat.card (SurvivingPath I) :=
  Module.finrank_eq_nat_card_basis h.quotientBasis

end TauCeti.PathAlgebra
