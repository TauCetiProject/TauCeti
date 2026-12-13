/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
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

section Coordinates

variable [Semiring k] {I : Ideal (pathAlgebra k Q)}

private noncomputable def survivingPathCoords (I : Ideal (pathAlgebra k Q)) :
    pathAlgebra k Q →ₗ[k] SurvivingPath I →₀ k :=
  (Finsupp.lcomapDomain Subtype.val Subtype.val_injective).comp
    (pathAlgebraBasis k Q).repr.toLinearMap

private theorem ker_survivingPathCoords (h : IsMonomialIdeal I) :
    LinearMap.ker (survivingPathCoords I) = I.restrictScalars k := by
  ext x
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, h.mem_iff]
  constructor
  · intro hx p hp
    by_contra hI
    exact hp (Finsupp.ext_iff.mp hx ⟨p, hI⟩)
  · intro hx
    ext p
    by_contra hp
    exact p.property (hx p.val hp)

end Coordinates

variable [Ring k] {I : Ideal (pathAlgebra k Q)}

/-- The quotient by a monomial ideal has the surviving paths as a basis. -/
noncomputable def IsMonomialIdeal.quotientBasis (h : IsMonomialIdeal I) :
    Module.Basis (SurvivingPath I) k (pathAlgebra k Q ⧸ I) :=
  Module.Basis.ofRepr <|
    (Submodule.Quotient.restrictScalarsEquiv k I).symm.trans <|
      (Submodule.quotEquivOfEq _ _ (ker_survivingPathCoords h).symm).trans <|
        (survivingPathCoords I).quotKerEquivOfSurjective <|
          (Finsupp.comapDomain_surjective Subtype.val_injective).comp
            (pathAlgebraBasis k Q).repr.surjective

section TwoSided

variable [I.IsTwoSided]

/-- The surviving-path basis reads the original coordinate of a quotient representative. -/
@[simp]
theorem IsMonomialIdeal.quotientBasis_repr_mk (h : IsMonomialIdeal I)
    (x : pathAlgebra k Q) (p : SurvivingPath I) :
    h.quotientBasis.repr (Ideal.Quotient.mk I x) p = (pathAlgebraBasis k Q).repr x p.val := by
  rfl

/-- A surviving path represents its corresponding basis vector in the quotient. -/
@[simp]
theorem IsMonomialIdeal.quotientBasis_apply (h : IsMonomialIdeal I) (p : SurvivingPath I) :
    h.quotientBasis p = Ideal.Quotient.mk I (ofPath p.val) := by
  apply h.quotientBasis.repr.injective
  ext q
  rw [Module.Basis.repr_self, h.quotientBasis_repr_mk, ofPath_eq_single,
    pathAlgebraBasis_repr_single]
  exact (Finsupp.single_apply_left Subtype.val_injective p q (1 : k)).symm

end TwoSided

/-- The finite rank of the monomial quotient is the number of surviving paths. If there are
infinitely many surviving paths, both sides are zero. -/
theorem IsMonomialIdeal.finrank_quotient [StrongRankCondition k] (h : IsMonomialIdeal I) :
    Module.finrank k (pathAlgebra k Q ⧸ I) = Nat.card (SurvivingPath I) :=
  Module.finrank_eq_nat_card_basis h.quotientBasis

end TauCeti.PathAlgebra
