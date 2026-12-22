/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
import TauCeti.LinearAlgebra.Basis.QuotientSpan

/-!
# Restricting path coordinates

Keeping only the coefficients of paths in a set `s` gives a surjection onto the finitely
supported functions on `s`. If its kernel is an ideal, the classes of the selected paths form
a basis of the quotient. The set can consist of all paths below a length bound or of all
paths surviving a collection of monomial relations.
-/

public section

namespace TauCeti

open PathAlgebra

universe u v w

variable {Q : Type u} [Quiver.{v} Q]

section Coordinates

variable (k : Type w) [Semiring k] (s : Set (Quiver.TotalPath Q))

/-- The path-basis coordinates restricted to a set of paths. -/
noncomputable def pathCoords : pathAlgebra k Q →ₗ[k] s →₀ k :=
  (Finsupp.lsubtypeDomain s).comp (pathAlgebraBasis k Q).repr.toLinearMap

/-- Applying the coordinate map restricts the path-basis representation. Evaluating at a
selected path then simplifies by `Finsupp.subtypeDomain_apply`. -/
@[simp]
theorem pathCoords_apply (x : pathAlgebra k Q) :
    pathCoords k s x = Finsupp.subtypeDomain (fun p => p ∈ s) ((pathAlgebraBasis k Q).repr x) := by
  rw [pathCoords, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lsubtypeDomain_apply]

/-- Extending the coefficients by zero gives a preimage under restriction. -/
theorem pathCoords_surjective : Function.Surjective (pathCoords k s) := by
  classical
  intro y
  refine ⟨(pathAlgebraBasis k Q).repr.symm y.extendDomain, ?_⟩
  rw [pathCoords_apply, LinearEquiv.apply_symm_apply, Finsupp.subtypeDomain_extendDomain]

/-- An element is in the kernel exactly when its support avoids the selected paths. -/
theorem mem_ker_pathCoords_iff {x : pathAlgebra k Q} :
    x ∈ LinearMap.ker (pathCoords k s) ↔
      ∀ p : Quiver.TotalPath Q, (pathAlgebraBasis k Q).repr x p ≠ 0 → p ∉ s := by
  rw [LinearMap.mem_ker, pathCoords_apply, Finsupp.subtypeDomain_eq_zero_iff']
  exact forall_congr' fun _ => not_imp_not.symm

end Coordinates

variable {k : Type w} [Ring k] [Finite Q] {I : Ideal (pathAlgebra k Q)}
  {s : Set (Quiver.TotalPath Q)} (h : LinearMap.ker (pathCoords k s) = I.restrictScalars k)

include h in
private theorem span_image_compl_eq :
    Submodule.span k (pathAlgebraBasis k Q '' sᶜ) = I.restrictScalars k := by
  rw [← h]
  ext x
  rw [Module.Basis.mem_span_image, mem_ker_pathCoords_iff]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff]

/-- The selected paths give a basis of the quotient by the kernel of coordinate restriction. -/
noncomputable def pathQuotientBasis : Module.Basis s k (pathAlgebra k Q ⧸ I) :=
  (((pathAlgebraBasis k Q).quotientSpanImage sᶜ).reindex (Set.equivOfEq (compl_compl s))).map
    (Submodule.quotEquivOfEq _ _ (span_image_compl_eq h) ≪≫ₗ
      Submodule.Quotient.restrictScalarsEquiv k I)

/-- The coordinates of a quotient representative are its restricted path coordinates. -/
@[simp]
theorem pathQuotientBasis_repr_mk (x : pathAlgebra k Q) :
    (pathQuotientBasis h).repr (Submodule.Quotient.mk x) = pathCoords k s x := by
  have hx : (Submodule.quotEquivOfEq _ _ (span_image_compl_eq h) ≪≫ₗ
      Submodule.Quotient.restrictScalarsEquiv k I).symm (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      Submodule.Quotient.restrictScalarsEquiv_mk]
  ext p
  rw [pathQuotientBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, hx,
    Module.Basis.repr_reindex_apply, Module.Basis.quotientSpanImage_repr_mk, pathCoords_apply,
    Finsupp.subtypeDomain_apply, Set.equivOfEq_symm_apply]

/-- The same coordinates are obtained using the ring quotient map for a two-sided ideal. -/
@[simp]
theorem pathQuotientBasis_repr_ideal_mk [I.IsTwoSided] (x : pathAlgebra k Q) :
    (pathQuotientBasis h).repr (Ideal.Quotient.mk I x) = pathCoords k s x := by
  rw [← Ideal.Quotient.mk_eq_mk, pathQuotientBasis_repr_mk]

/-- Each selected path represents its own basis vector. -/
@[simp]
theorem pathQuotientBasis_apply (p : s) :
    pathQuotientBasis h p = Submodule.Quotient.mk (ofPath p.val) := by
  apply (pathQuotientBasis h).repr.injective
  ext q
  rw [Module.Basis.repr_self, pathQuotientBasis_repr_mk, pathCoords_apply,
    Finsupp.subtypeDomain_apply, ofPath_eq_single, pathAlgebraBasis_repr_single]
  exact (Finsupp.single_apply_left Subtype.val_injective p q (1 : k)).symm

end TauCeti
