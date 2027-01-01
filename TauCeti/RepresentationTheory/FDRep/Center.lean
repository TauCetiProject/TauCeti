/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Pivotal
public import TauCeti.CategoryTheory.Monoidal.Center.Preadditive
public import TauCeti.RepresentationTheory.FDRep.Pivotal

/-!
# Dimensions in the Drinfeld centre of a category of representations

Let `k` be a field and `G` a group. The Drinfeld centre of `FDRep k G` carries the pivotal structure
induced from `FDRep k G`, which on underlying vector spaces is the evaluation map into the double
dual. For this structure the left and the right trace of an endomorphism are both the linear trace
of the underlying linear map, and the left and the right dimension of an object are both the
dimension of the underlying vector space.

If `G` is finite, objects of this centre are the finite-dimensional Yetter–Drinfeld modules over
`G`. Neither this description nor finiteness of `G` is used here.

## Main results

* `CategoryTheory.Center.fdRep_pivotalIsoApp_hom_f_hom_hom_hom`: the pivotal isomorphism is
  evaluation.
* `CategoryTheory.Center.fdRep_leftTrace_eq_smul`,
  `CategoryTheory.Center.fdRep_rightTrace_eq_smul`: both traces are the linear trace.
* `CategoryTheory.Center.fdRep_leftDim_eq_smul`, `CategoryTheory.Center.fdRep_rightDim_eq_smul`:
  both dimensions are the dimension of the underlying vector space.
* `CategoryTheory.Center.fdRep_finrank_pos`: a nonzero object has positive dimension. Here `G` may
  be a monoid.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§4.7, 7.13
-/

public section

open CategoryTheory MonoidalCategory Module TauCeti

namespace CategoryTheory.Center

universe u v

/-- A nonzero object of the Drinfeld centre of the representations of a monoid has positive
dimension. -/
theorem fdRep_finrank_pos {k : Type u} {G : Type v} [Field k] [Monoid G]
    (X : Center (FDRep k G)) (hX : ¬ Limits.IsZero X) : 0 < finrank k X.1 := by
  refine Nat.pos_of_ne_zero fun h ↦ hX ((Limits.IsZero.iff_id_eq_zero X).2 (Center.Hom.ext ?_))
  have := finrank_zero_iff.1 h
  ext x
  exact Subsingleton.elim (α := X.1) _ _

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- The pivotal isomorphism of an object of the Drinfeld centre of `FDRep k G` is, on underlying
vector spaces, the evaluation map into the double dual. -/
theorem fdRep_pivotalIsoApp_hom_f_hom_hom_hom (Z : Center (FDRep k G)) :
    (pivotalIsoApp Z).hom.f.hom.hom.hom = Dual.eval k Z.1 := by
  rw [Center.pivotalIsoApp_hom_f, pivotalIsoApp_eq_drinfeldIso]
  exact FDRep.drinfeldIso_hom_hom_hom_hom Z.1

/-- **The left trace in the Drinfeld centre** of `FDRep k G` is the linear trace. -/
@[simp]
theorem fdRep_leftTrace_eq_smul {Z : Center (FDRep k G)} (f : Z ⟶ Z) :
    leftTrace f = LinearMap.trace k Z.1 f.f.hom.hom.hom • 𝟙 (𝟙_ (Center (FDRep k G))) := by
  ext : 1
  rw [Center.leftTrace_f, ← trace_eq_leftTrace, FDRep.trace_eq_smul, Center.smul_f, Center.id_f]
  -- By definition, the underlying object of the unit of the centre is the unit.
  rfl

/-- **The right trace in the Drinfeld centre** of `FDRep k G` is the linear trace. -/
@[simp]
theorem fdRep_rightTrace_eq_smul {Z : Center (FDRep k G)} (f : Z ⟶ Z) :
    rightTrace f = LinearMap.trace k Z.1 f.f.hom.hom.hom • 𝟙 (𝟙_ (Center (FDRep k G))) := by
  rw [← SphericalCategory.leftTrace_eq_rightTrace, fdRep_leftTrace_eq_smul]

/-- **The left dimension in the Drinfeld centre** of `FDRep k G` is the dimension of the underlying
vector space. -/
@[simp]
theorem fdRep_leftDim_eq_smul (Z : Center (FDRep k G)) :
    leftDim Z = (finrank k Z.1 : k) • 𝟙 (𝟙_ (Center (FDRep k G))) := by
  rw [← leftTrace_id, fdRep_leftTrace_eq_smul, Center.id_f, Action.id_hom, FGModuleCat.hom_hom_id,
    LinearMap.trace_id]

/-- **The right dimension in the Drinfeld centre** of `FDRep k G` is the dimension of the underlying
vector space. -/
@[simp]
theorem fdRep_rightDim_eq_smul (Z : Center (FDRep k G)) :
    rightDim Z = (finrank k Z.1 : k) • 𝟙 (𝟙_ (Center (FDRep k G))) := by
  rw [← leftDim_eq_rightDim, fdRep_leftDim_eq_smul]

end CategoryTheory.Center
