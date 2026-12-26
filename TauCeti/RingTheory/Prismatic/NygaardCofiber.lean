/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology
public import TauCeti.RingTheory.Prismatic.Nygaard

/-!
# The Nygaard cofiber for discrete models

For a ring with an endomorphism `φ` and an ideal `J`, place each Nygaard ideal in cohomological
degree zero. The mapping cone of the inclusion of two successive terms maps by a canonical
quasi-isomorphism to the ordinary graded module in degree zero. In particular the inclusion
and quotient maps are the first two maps of a distinguished triangle in the derived category.

For `J = (d)` with `d` regular, divided Frobenius further identifies this cofiber with its image
in `B / (d)`, where scalars act through `φ`. This comparison applies to the discrete models
of Bhatt and Scholze, *Prisms and prismatic cohomology*, §12. It leaves the identification
of the image with a geometric conjugate filtration to the calculation of the model.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex CochainComplex DerivedCategory

universe u w

namespace TauCeti.Prismatic.Nygaard

variable {B : Type u} [CommRing B] (φ : B →+* B) (J : Ideal B)
  {d : B} (hd : IsRegular d) (i : ℕ)

/-- The inclusion of successive Nygaard ideals and the projection to the graded piece. -/
abbrev filShortComplex : ShortComplex (ModuleCat.{u} B) :=
  ModuleCat.shortComplexOfCompEqZero
    (Submodule.inclusion (fil_antitone (φ := φ) (J := J) i.le_succ))
    (Submodule.comap (fil φ J i).subtype (fil φ J (i + 1))).mkQ (by
      apply LinearMap.ext
      intro x
      exact (Submodule.Quotient.mk_eq_zero _).mpr x.property)

/-- The short exact sequence `0 → Fil^(i+1) → Fil^i → gr^i → 0`. -/
theorem filShortComplex_shortExact : (filShortComplex φ J i).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · apply LinearMap.exact_iff.mpr
    change (Submodule.comap (fil φ J i).subtype (fil φ J (i + 1))).mkQ.ker =
      (Submodule.inclusion (fil_antitone (φ := φ) (J := J) i.le_succ)).range
    rw [Submodule.ker_mkQ, Submodule.range_inclusion]
  · exact Submodule.inclusion_injective (fil_antitone (φ := φ) (J := J) i.le_succ)
  · exact Submodule.mkQ_surjective _

local notation "S" => HomologicalComplex.single (ModuleCat B) (ComplexShape.up ℤ) 0

/-- The cofiber of the inclusion of consecutive Nygaard ideals placed in degree zero,
represented by a mapping cone in cohomological degrees `-1` and `0`. -/
noncomputable abbrev grCofiber : CochainComplex (ModuleCat.{u} B) ℤ :=
  mappingCone ((S).map (filShortComplex φ J i).f)

/-- The canonical comparison from the mapping cone to the graded module in degree zero. -/
noncomputable def grCofiberπ :
    grCofiber φ J i ⟶ (S).obj (ModuleCat.of B (gr φ J i)) :=
  mappingCone.descShortComplex ((filShortComplex φ J i).map S)

instance : QuasiIso (grCofiberπ φ J i) :=
  mappingCone.quasiIso_descShortComplex ((filShortComplex_shortExact φ J i).map_of_exact S)

/-- The cofiber comparison induces the given quotient map on the unshifted summand. -/
@[reassoc (attr := simp)]
theorem inr_grCofiberπ :
    mappingCone.inr ((S).map (filShortComplex φ J i).f) ≫ grCofiberπ φ J i =
      (S).map (filShortComplex φ J i).g :=
  mappingCone.inr_descShortComplex ((filShortComplex φ J i).map S)

/-- Zeroth cohomology of the Nygaard cofiber is the ordinary graded piece. -/
noncomputable def grCofiberHomologyZeroIso :
    (grCofiber φ J i).homology 0 ≅ ModuleCat.of B (gr φ J i) :=
  asIso (homologyMap (grCofiberπ φ J i) 0) ≪≫ singleObjHomologySelfIso _ _ _

/-- The Nygaard cofiber has no other cohomology. -/
theorem isZero_grCofiber_homology {n : ℤ} (hn : n ≠ 0) :
    IsZero ((grCofiber φ J i).homology n) :=
  (isZero_single_obj_homology (.up ℤ) 0 (ModuleCat.of B (gr φ J i)) n hn).of_iso
    (asIso (homologyMap (grCofiberπ φ J i) n))

/-- Under the degree-zero identifications, passage to the cofiber is the ordinary quotient. -/
@[reassoc (attr := simp)]
theorem homologyMap_inr_grCofiberHomologyZeroIso_hom :
    homologyMap (mappingCone.inr ((S).map (filShortComplex φ J i).f)) 0 ≫
        (grCofiberHomologyZeroIso φ J i).hom =
      (singleObjHomologySelfIso (.up ℤ) 0 _).hom ≫ (filShortComplex φ J i).g := by
  rw [grCofiberHomologyZeroIso, Iso.trans_hom, asIso_hom, ← Category.assoc,
    ← homologyMap_comp, inr_grCofiberπ, singleObjHomologySelfIso_hom_naturality]

open Ideal

/-- Divided Frobenius as a linear map to the reduction with scalars restricted along `φ`. -/
noncomputable def grDividedFrobeniusHom :
    ModuleCat.of B (gr φ (span {d}) i) ⟶
      (ModuleCat.restrictScalars φ).obj (ModuleCat.of B (B ⧸ span {d})) :=
  ModuleCat.semilinearMapAddEquiv φ _ _ (grDividedFrobenius φ hd i)

@[simp]
theorem grDividedFrobeniusHom_apply (x : gr φ (span {d}) i) :
    grDividedFrobeniusHom φ hd i x = grDividedFrobenius φ hd i x :=
  (rfl)

/-- The linear image with its twisted scalar action has the expected underlying set. -/
theorem mem_range_grDividedFrobeniusHom_iff (y : B ⧸ span {d}) :
    y ∈ (grDividedFrobeniusHom φ hd i).hom.range ↔
      y ∈ Set.range (grDividedFrobenius φ hd i) :=
  Iff.rfl

section Derived

variable [HasDerivedCategory.{w} (ModuleCat.{u} B)]

local notation "D" => DerivedCategory.singleFunctor (ModuleCat B) 0

/-- The derived cofiber is canonically isomorphic to the graded module placed in degree zero. -/
noncomputable def grCofiberIso :
    Q.obj (grCofiber φ J i) ≅ (D).obj (ModuleCat.of B (gr φ J i)) :=
  asIso (Q.map (grCofiberπ φ J i))

/-- The derived cofiber isomorphism carries the map from the filtration step to the
quotient projection. -/
@[reassoc (attr := simp)]
theorem inr_grCofiberIso_hom :
    Q.map (mappingCone.inr ((S).map (filShortComplex φ J i).f)) ≫ (grCofiberIso φ J i).hom =
      (D).map (filShortComplex φ J i).g := by
  rw [grCofiberIso, asIso_hom, ← Q.map_comp, inr_grCofiberπ, Q_map_single_map]

/-- Inclusion and projection form a distinguished triangle with the ordinary graded piece
in degree zero. -/
theorem filTriangle_distinguished :
    Triangle.mk ((D).map (filShortComplex φ J i).f) ((D).map (filShortComplex φ J i).g)
      (filShortComplex_shortExact φ J i).singleδ ∈ distTriang (DerivedCategory (ModuleCat.{u} B)) :=
  (filShortComplex_shortExact φ J i).singleTriangle_distinguished

/-- For an oriented regular divisor, the cofiber is the image of divided Frobenius
in degree zero, with scalar action through `φ`. No surjectivity of `φ` is needed. -/
noncomputable def grCofiberImageIso :
    Q.obj (grCofiber φ (span {d}) i) ≅
      (D).obj (ModuleCat.of B (grDividedFrobeniusHom φ hd i).hom.range) :=
  grCofiberIso φ (span {d}) i ≪≫ (D).mapIso
    (LinearEquiv.ofInjective (grDividedFrobeniusHom φ hd i).hom
      (grDividedFrobenius_injective φ hd i)).toModuleIso

/-- Composing the cofiber comparison with the inclusion of the image gives the original
divided Frobenius on the graded module. -/
@[reassoc]
theorem grCofiberImageIso_hom_subtype :
    (grCofiberImageIso φ hd i).hom ≫
        (D).map (ModuleCat.ofHom (grDividedFrobeniusHom φ hd i).hom.range.subtype) =
      (grCofiberIso φ (span {d}) i).hom ≫ (D).map (grDividedFrobeniusHom φ hd i) := by
  rw [grCofiberImageIso, Iso.trans_hom, Category.assoc, Functor.mapIso_hom,
    ← Functor.map_comp]
  rfl

/-- On the filtration step, the derived comparison with the reduction is induced by
`φ / d^i` followed by reduction modulo `d`. -/
@[reassoc]
theorem inr_grCofiberImageIso_hom_subtype :
    Q.map (mappingCone.inr ((S).map (filShortComplex φ (span {d}) i).f)) ≫
        (grCofiberImageIso φ hd i).hom ≫
        (D).map (ModuleCat.ofHom (grDividedFrobeniusHom φ hd i).hom.range.subtype) =
      (D).map (ModuleCat.semilinearMapAddEquiv φ
        (ModuleCat.of B (fil φ (span {d}) i)) (ModuleCat.of B (B ⧸ span {d}))
        ((span {d}).mkQ.comp (dividedFrobenius φ hd i))) := by
  rw [grCofiberImageIso_hom_subtype, ← Category.assoc, inr_grCofiberIso_hom,
    ← Functor.map_comp]
  apply congrArg (D).map
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact grDividedFrobenius_mk φ hd x

end Derived

end TauCeti.Prismatic.Nygaard
