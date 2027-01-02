/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Single
public import TauCeti.RepresentationTheory.Smooth.Invariants.Representable

/-!
# The complex of invariants as the Hom complex out of `A[G ⧸ U]`

Let `U` be an open subgroup of a topological group `G`. The Hom complex from `A[G ⧸ U]`, placed in
degree zero, to a cochain complex `X` of smooth representations is the complex `X^U` of
`U`-invariants. There is no condition on `X`, on the order of `U` or on its compactness.

## Main definitions and results

* `TauCeti.SmoothRep.linearHomComplexOfMulActionQuotientIso`: the natural isomorphism
  `Hom^•(A[G ⧸ U][0], X) ≅ X^U`.
* `TauCeti.SmoothRep.linearHomComplexOfMulActionQuotientIso_hom_app_f_apply`: its value on a
  cochain.
* `TauCeti.SmoothRep.linearHomComplexOfMulActionQuotientIso_inv_app_f_apply`: the cochain
  associated to an invariant vector.
* `TauCeti.SmoothRep.linearHomComplexOfMulActionQuotientIso_hom_naturality_cosetProjection`: for
  `U' ≤ U`, the projection `A[G ⧸ U'] ⟶ A[G ⧸ U]` induces the inclusion `X^U ⟶ X^U'`.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.5, Proposition
  (Frobenius reciprocity).
* [Stacks Project, Tag 0A8H](https://stacks.math.columbia.edu/tag/0A8H), for the Hom complex.
-/

public section

open CategoryTheory CochainComplex.HomComplex Opposite Representation

universe u v

namespace TauCeti.SmoothRep

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] (U : OpenSubgroup G)

/-- **The Hom complex out of `A[G ⧸ U]` is the complex of `U`-invariants**, naturally in the
cochain complex of smooth representations. -/
noncomputable def linearHomComplexOfMulActionQuotientIso :
    (linearHomComplexFunctor A).obj (op ((CochainComplex.singleFunctor _ 0).obj
      (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G)))))) ≅
      (invariantsFunctor A (U : Subgroup G)).mapHomologicalComplex (ComplexShape.up ℤ) :=
  TauCeti.linearHomComplexSingleSourceIso A _ ≪≫
    NatIso.mapHomologicalComplex (linearCoyonedaObjIsoInvariantsFunctor A U) _

/-- In degree `n`, the isomorphism `Hom^•(A[G ⧸ U][0], X) ≅ X^U` sends a cochain to the invariant
vector that represents the morphism `A[G ⧸ U] ⟶ X.X n` of which it consists. By
`coe_linearCoyonedaObjIsoInvariantsFunctor_hom_app_apply` this is the value at the coset `U`. -/
@[simp]
theorem linearHomComplexOfMulActionQuotientIso_hom_app_f_apply
    (X : CochainComplex (SmoothRep.{max u v} A G) ℤ) (n : ℤ)
    (α : Cochain ((CochainComplex.singleFunctor _ 0).obj
      (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))))) X n) :
    (dsimp% (((linearHomComplexOfMulActionQuotientIso A U).hom.app X).f n).hom α) =
      ((linearCoyonedaObjIsoInvariantsFunctor A U).hom.app (X.X n)).hom
        (Cochain.fromSingleEquiv (zero_add n) α) :=
  congrArg ((linearCoyonedaObjIsoInvariantsFunctor A U).hom.app (X.X n)).hom
    (TauCeti.linearHomComplexSingleSourceIso_hom_app_f_apply _ X n α)

/-- The inverse sends an invariant vector to the cochain given by its representing morphism. -/
@[simp]
theorem linearHomComplexOfMulActionQuotientIso_inv_app_f_apply
    (X : CochainComplex (SmoothRep.{max u v} A G) ℤ) (n : ℤ)
    (x : (invariantsFunctor A (U : Subgroup G)).obj (X.X n)) :
    (dsimp% (((linearHomComplexOfMulActionQuotientIso A U).inv.app X).f n).hom x) =
      Cochain.fromSingleMk
        (((linearCoyonedaObjIsoInvariantsFunctor A U).inv.app (X.X n)).hom x) (zero_add n) :=
  TauCeti.linearHomComplexSingleSourceIso_inv_app_f_apply _ X n _

variable {U} in
/-- For `U' ≤ U`, precomposition with the projection `A[G ⧸ U'] ⟶ A[G ⧸ U]` corresponds to the
inclusion `X^U ⟶ X^U'` of invariants in every degree. -/
@[reassoc]
theorem linearHomComplexOfMulActionQuotientIso_hom_naturality_cosetProjection
    {U' : OpenSubgroup G} (h : (U' : Subgroup G) ≤ U) :
    (linearHomComplexFunctor A).map ((CochainComplex.singleFunctor (SmoothRep.{max u v} A G) 0).map
        (ObjectProperty.homMk (Rep.ofHom (cosetProjection A h)) :
          SmoothRep.of.{max u v} (ofMulAction A G (G ⧸ (U' : Subgroup G))) ⟶
            SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))))).op ≫
      (linearHomComplexOfMulActionQuotientIso A U').hom =
    (linearHomComplexOfMulActionQuotientIso A U).hom ≫
      NatTrans.mapHomologicalComplex (invariantsInclusion A h) (ComplexShape.up ℤ) := by
  rw [linearHomComplexOfMulActionQuotientIso, linearHomComplexOfMulActionQuotientIso,
    Iso.trans_hom, Iso.trans_hom, Category.assoc,
    linearHomComplexSingleSourceIso_hom_naturality_left_assoc]
  congr 1
  ext X n : 3
  simpa using NatTrans.congr_app
    (linearCoyoneda_map_cosetProjection_comp_linearCoyonedaObjIsoInvariantsFunctor_hom h) (X.X n)

end TauCeti.SmoothRep
