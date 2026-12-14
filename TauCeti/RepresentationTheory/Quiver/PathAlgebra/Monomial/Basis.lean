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

private theorem survivingPathCoords_apply (x : pathAlgebra k Q) (p : SurvivingPath I) :
    survivingPathCoords I x p = (pathAlgebraBasis k Q).repr x p.val := by
  simp only [survivingPathCoords, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]

private theorem survivingPathCoords_surjective (I : Ideal (pathAlgebra k Q)) :
    Function.Surjective (survivingPathCoords I) := by
  intro y
  obtain ⟨z, hz⟩ := Finsupp.comapDomain_surjective Subtype.val_injective y
  refine ⟨(pathAlgebraBasis k Q).repr.symm z, ?_⟩
  rw [survivingPathCoords, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, Finsupp.lcomapDomain_apply]
  exact hz

private theorem ker_survivingPathCoords (h : IsMonomialIdeal I) :
    LinearMap.ker (survivingPathCoords I) = I.restrictScalars k := by
  ext x
  rw [LinearMap.mem_ker, Finsupp.ext_iff, Submodule.restrictScalars_mem, h.mem_iff]
  simp only [survivingPathCoords_apply, Finsupp.zero_apply]
  constructor
  · intro hx p hp
    by_contra hI
    exact hp (hx ⟨p, hI⟩)
  · intro hx p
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
        (survivingPathCoords I).quotKerEquivOfSurjective (survivingPathCoords_surjective I)

/-- The surviving-path basis reads the original coordinate of a quotient representative. -/
@[simp]
theorem IsMonomialIdeal.quotientBasis_repr_mk (h : IsMonomialIdeal I)
    (x : pathAlgebra k Q) (p : SurvivingPath I) :
    h.quotientBasis.repr (Submodule.Quotient.mk x) p = (pathAlgebraBasis k Q).repr x p.val := by
  simp only [IsMonomialIdeal.quotientBasis, LinearEquiv.trans_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, survivingPathCoords_apply]

/-- For a two-sided ideal, `Ideal.Quotient.mk_eq_mk` makes the ring quotient map the
simp normal form of the representative. Its coordinates are the same path coefficients. -/
@[simp]
theorem IsMonomialIdeal.quotientBasis_repr_ideal_mk [I.IsTwoSided] (h : IsMonomialIdeal I)
    (x : pathAlgebra k Q) (p : SurvivingPath I) :
    h.quotientBasis.repr (Ideal.Quotient.mk I x) p = (pathAlgebraBasis k Q).repr x p.val := by
  rw [← Ideal.Quotient.mk_eq_mk, h.quotientBasis_repr_mk]

/-- A surviving path represents its corresponding basis vector in the quotient. -/
@[simp]
theorem IsMonomialIdeal.quotientBasis_apply (h : IsMonomialIdeal I) (p : SurvivingPath I) :
    h.quotientBasis p = Submodule.Quotient.mk (ofPath p.val) := by
  apply h.quotientBasis.repr.injective
  ext q
  rw [Module.Basis.repr_self, h.quotientBasis_repr_mk, ofPath_eq_single,
    pathAlgebraBasis_repr_single]
  exact (Finsupp.single_apply_left Subtype.val_injective p q (1 : k)).symm

/-- The finite rank of the monomial quotient is the number of surviving paths. If there are
infinitely many surviving paths, both sides are zero. -/
theorem IsMonomialIdeal.finrank_quotient [StrongRankCondition k] (h : IsMonomialIdeal I) :
    Module.finrank k (pathAlgebra k Q ⧸ I) = Nat.card (SurvivingPath I) :=
  Module.finrank_eq_nat_card_basis h.quotientBasis

end TauCeti.PathAlgebra
