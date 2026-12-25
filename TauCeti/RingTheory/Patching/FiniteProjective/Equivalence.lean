/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import TauCeti.RingTheory.Patching.FiniteProjective.Basic

/-!
# Patching of finite projective modules over an exact square

Let `R → R₁, R₂ → L` be an exact square of commutative rings (`TauCeti.ExactSquare`). Assume that
the first comparison map of each finite projective patching datum is surjective
(`TauCeti.UniversalPatching`), and that each maximal ideal of `R` comes from a prime of `R₁` or of
`R₂`. Then finite projective `R`-modules are the same as finite projective patching data over the
square: the canonical datum `Can` is an equivalence, and its quasi-inverse takes the sections.
This makes it possible to construct a finite projective `R`-module, and maps between such modules,
from the two pieces and their identification over `L`.

## Main definitions

* `TauCeti.PatchingData.finiteProjective`: the patching data whose two pieces are finite
  projective. It is stable under retracts, and so closed under isomorphisms.
* `TauCeti.PatchingData.finiteProjectiveCanFunctor`,
  `TauCeti.ExactSquare.finiteProjectiveSectionsFunctor`: the canonical datum and the sections as
  functors between finite projective modules and finite projective patching data.
* `TauCeti.ExactSquare.finiteProjectiveCanAdjunction`: the adjunction between these two functors.
* `TauCeti.ExactSquare.finiteProjectivePatchingEquiv`: the equivalence between finite projective
  `R`-modules and finite projective patching data.

## Main results

* `TauCeti.ExactSquare.isIso_compareHom`: the canonical datum of the sections of a finite
  projective patching datum is that datum.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 1.3.9, <https://arxiv.org/abs/1301.0792>.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

variable {R R₁ R₂ L : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]

namespace PatchingData

variable (R R₁ R₂ L) in
/-- The patching data whose pieces over `R₁` and over `R₂` are finite projective modules. -/
def finiteProjective : ObjectProperty (PatchingData R R₁ R₂ L) :=
  fun D ↦ (Module.Finite R₁ D.left ∧ Module.Projective R₁ D.left) ∧
    Module.Finite R₂ D.right ∧ Module.Projective R₂ D.right

/-- A patching datum is finite projective exactly when both of its pieces are. -/
@[simp]
theorem finiteProjective_iff {D : PatchingData R R₁ R₂ L} :
    finiteProjective R R₁ R₂ L D ↔
      (Module.Finite R₁ D.left ∧ Module.Projective R₁ D.left) ∧
        Module.Finite R₂ D.right ∧ Module.Projective R₂ D.right :=
  (Iff.rfl)

section

variable (D : (finiteProjective R R₁ R₂ L).FullSubcategory)

instance : Module.Finite R₁ D.obj.left := (finiteProjective_iff.mp D.property).1.1

instance : Module.Projective R₁ D.obj.left := (finiteProjective_iff.mp D.property).1.2

instance : Module.Finite R₂ D.obj.right := (finiteProjective_iff.mp D.property).2.1

instance : Module.Projective R₂ D.obj.right := (finiteProjective_iff.mp D.property).2.2

end

variable (R R₁ R₂ L) in
/-- A retract of a finite projective patching datum is finite projective. In particular the finite
projective patching data are closed under isomorphisms. -/
instance : (finiteProjective R R₁ R₂ L).IsStableUnderRetracts where
  of_retract {D E} r hE := by
    obtain ⟨⟨_, _⟩, _, _⟩ := finiteProjective_iff.mp hE
    have hl : Retract (ModuleCat.of R₁ D.left) (ModuleCat.of R₁ E.left) :=
      ⟨ModuleCat.ofHom (Hom.left r.i), ModuleCat.ofHom (Hom.left r.r), by
        rw [← ModuleCat.ofHom_comp, ← comp_left, r.retract, id_left, ModuleCat.ofHom_id]⟩
    have hr : Retract (ModuleCat.of R₂ D.right) (ModuleCat.of R₂ E.right) :=
      ⟨ModuleCat.ofHom (Hom.right r.i), ModuleCat.ofHom (Hom.right r.r), by
        rw [← ModuleCat.ofHom_comp, ← comp_right, r.retract, id_right, ModuleCat.ofHom_id]⟩
    exact finiteProjective_iff.mpr
      ⟨⟨hl.moduleFinite, hl.moduleProjective⟩, hr.moduleFinite, hr.moduleProjective⟩

/-- The canonical patching datum of a finite projective module is finite projective. -/
theorem finiteProjective_can [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N] :
    finiteProjective R R₁ R₂ L (can R R₁ R₂ L N) :=
  finiteProjective_iff.mpr
    ⟨⟨inferInstanceAs (Module.Finite R₁ (R₁ ⊗[R] N)),
        inferInstanceAs (Module.Projective R₁ (R₁ ⊗[R] N))⟩,
      inferInstanceAs (Module.Finite R₂ (R₂ ⊗[R] N)),
      inferInstanceAs (Module.Projective R₂ (R₂ ⊗[R] N))⟩

variable (R R₁ R₂ L) in
/-- The functor from finite projective `R`-modules to finite projective patching data that sends a
module to its canonical datum. -/
-- Exposed: the statements about the restricted adjunction type-check only if this functor unfolds.
@[expose, simps! obj_obj map_hom]
def finiteProjectiveCanFunctor [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L] :
    (finiteProjectiveModules R).FullSubcategory ⥤ (finiteProjective R R₁ R₂ L).FullSubcategory :=
  (finiteProjective R R₁ R₂ L).lift ((finiteProjectiveModules R).ι ⋙ canFunctor R R₁ R₂ L)
    fun M ↦ by
      obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp M.property
      exact finiteProjective_can (R := R) (R₁ := R₁) (R₂ := R₂) (L := L) M.obj

end PatchingData

namespace ExactSquare

open PatchingData

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]
  (h : ExactSquare R R₁ R₂ L)
include h

/-- Over an exact square with surjective first comparison maps, a finite projective patching datum
is the canonical datum of its sections. -/
theorem isIso_compareHom (hs : UniversalPatching R R₁ R₂ L) (D : PatchingData R R₁ R₂ L)
    [Module.Finite R₁ D.left] [Module.Projective R₁ D.left]
    [Module.Finite R₂ D.right] [Module.Projective R₂ D.right] : IsIso D.compareHom :=
  isIso_of_bijective _ (by simpa using h.bijective_compareLeft (D := D) hs)
    (by simpa using h.bijective_compareRight (D := D) hs)

variable (hs : UniversalPatching R R₁ R₂ L) (hcover : CoversMaximal R R₁ R₂)

/-- The functor from finite projective patching data to finite projective `R`-modules that sends a
patching datum to its module of sections. -/
-- Exposed: the statements about the restricted adjunction type-check only if this functor unfolds.
@[expose, simps! obj_obj map_hom]
def finiteProjectiveSectionsFunctor :
    (finiteProjective R R₁ R₂ L).FullSubcategory ⥤ (finiteProjectiveModules R).FullSubcategory :=
  (finiteProjectiveModules R).lift ((finiteProjective R R₁ R₂ L).ι ⋙ sectionsFunctor R R₁ R₂ L)
    fun D ↦ finiteProjectiveModules_iff.mpr
      ⟨h.finite_sections (D := D.obj) hs, h.projective_sections hs hcover D.obj⟩

/-- The adjunction between the canonical datum and the sections, restricted to finite projective
modules and finite projective patching data. -/
noncomputable def finiteProjectiveCanAdjunction :
    finiteProjectiveCanFunctor R R₁ R₂ L ⊣ h.finiteProjectiveSectionsFunctor hs hcover :=
  (canAdjunction R R₁ R₂ L).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (Iso.refl _) (Iso.refl _)

/-- The unit of the restricted adjunction is `m ↦ (1 ⊗ m, 1 ⊗ m)`. -/
@[simp]
theorem finiteProjectiveCanAdjunction_unit_app_hom
    (M : (finiteProjectiveModules R).FullSubcategory) :
    ((h.finiteProjectiveCanAdjunction hs hcover).unit.app M).hom =
      ModuleCat.ofHom (canUnit R R₁ R₂ L M.obj) := by
  refine ((canAdjunction R R₁ R₂ L).map_restrictFullyFaithful_unit_app
    (finiteProjectiveModules R).fullyFaithfulι (finiteProjective R R₁ R₂ L).fullyFaithfulι
    (L := finiteProjectiveCanFunctor R R₁ R₂ L) (R := h.finiteProjectiveSectionsFunctor hs hcover)
    (Iso.refl _) (Iso.refl _) M).trans ?_
  simp only [Iso.refl_hom, NatTrans.id_app]
  -- `erw`: the identity is typed through the restricted functors, which `rw` does not unfold.
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact canAdjunction_unit_app _

/-- The counit of the restricted adjunction is the comparison morphism of a patching datum. -/
@[simp]
theorem finiteProjectiveCanAdjunction_counit_app_hom
    (D : (finiteProjective R R₁ R₂ L).FullSubcategory) :
    ((h.finiteProjectiveCanAdjunction hs hcover).counit.app D).hom = D.obj.compareHom := by
  refine ((canAdjunction R R₁ R₂ L).map_restrictFullyFaithful_counit_app
    (finiteProjectiveModules R).fullyFaithfulι (finiteProjective R R₁ R₂ L).fullyFaithfulι
    (L := finiteProjectiveCanFunctor R R₁ R₂ L) (R := h.finiteProjectiveSectionsFunctor hs hcover)
    (Iso.refl _) (Iso.refl _) D).trans ?_
  simp only [Iso.refl_inv, NatTrans.id_app]
  -- `erw`: the identity is typed through the restricted functors, which `rw` does not unfold.
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact canAdjunction_counit_app _

/-- **Kedlaya–Liu, Lemma 1.3.9**: over an exact square with surjective first comparison maps and
maximal-ideal covering, the canonical datum is an equivalence from finite projective `R`-modules to
finite projective patching data, with quasi-inverse the module of sections. -/
-- Exposed: the statements about the unit and counit type-check only if the functors unfold.
@[expose]
noncomputable def finiteProjectivePatchingEquiv :
    (finiteProjectiveModules R).FullSubcategory ≌
      (finiteProjective R R₁ R₂ L).FullSubcategory :=
  haveI (M : (finiteProjectiveModules R).FullSubcategory) :
      IsIso ((h.finiteProjectiveCanAdjunction hs hcover).unit.app M) := by
    obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp M.property
    rw [← isIso_iff_of_reflects_iso _ (finiteProjectiveModules R).ι, ObjectProperty.ι_map,
      finiteProjectiveCanAdjunction_unit_app_hom]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (h.bijective_canUnit M.obj (h.injective_patchingDiagonal (M := M.obj)))
  haveI (D : (finiteProjective R R₁ R₂ L).FullSubcategory) :
      IsIso ((h.finiteProjectiveCanAdjunction hs hcover).counit.app D) := by
    rw [← isIso_iff_of_reflects_iso _ (finiteProjective R R₁ R₂ L).ι, ObjectProperty.ι_map,
      finiteProjectiveCanAdjunction_counit_app_hom]
    exact h.isIso_compareHom hs D.obj
  (h.finiteProjectiveCanAdjunction hs hcover).toEquivalence

/-- The equivalence sends a module to its canonical patching datum. -/
@[simp]
theorem finiteProjectivePatchingEquiv_functor_obj_obj
    (M : (finiteProjectiveModules R).FullSubcategory) :
    ((h.finiteProjectivePatchingEquiv hs hcover).functor.obj M).obj = can R R₁ R₂ L M.obj :=
  (rfl)

/-- The equivalence sends a linear map to the morphism of canonical data that it induces. -/
@[simp]
theorem finiteProjectivePatchingEquiv_functor_map_hom
    {M N : (finiteProjectiveModules R).FullSubcategory} (f : M ⟶ N) :
    ((h.finiteProjectivePatchingEquiv hs hcover).functor.map f).hom =
      canMap R₁ R₂ L f.hom.hom :=
  (rfl)

/-- The quasi-inverse sends a patching datum to its module of sections. -/
@[simp]
theorem finiteProjectivePatchingEquiv_inverse_obj_obj
    (D : (finiteProjective R R₁ R₂ L).FullSubcategory) :
    ((h.finiteProjectivePatchingEquiv hs hcover).inverse.obj D).obj =
      ModuleCat.of R D.obj.sections :=
  (rfl)

/-- The quasi-inverse sends a morphism of patching data to the induced map of sections. -/
@[simp]
theorem finiteProjectivePatchingEquiv_inverse_map_hom
    {D E : (finiteProjective R R₁ R₂ L).FullSubcategory} (f : D ⟶ E) :
    ((h.finiteProjectivePatchingEquiv hs hcover).inverse.map f).hom =
      ModuleCat.ofHom (sectionsMap f.hom) :=
  (rfl)

/-- The unit of the equivalence is `m ↦ (1 ⊗ m, 1 ⊗ m)`. -/
@[simp]
theorem finiteProjectivePatchingEquiv_unitIso_hom_app_hom
    (M : (finiteProjectiveModules R).FullSubcategory) :
    ((h.finiteProjectivePatchingEquiv hs hcover).unitIso.hom.app M).hom =
      ModuleCat.ofHom (canUnit R R₁ R₂ L M.obj) :=
  h.finiteProjectiveCanAdjunction_unit_app_hom hs hcover M

/-- The counit of the equivalence is the comparison morphism of a patching datum. -/
@[simp]
theorem finiteProjectivePatchingEquiv_counitIso_hom_app_hom
    (D : (finiteProjective R R₁ R₂ L).FullSubcategory) :
    ((h.finiteProjectivePatchingEquiv hs hcover).counitIso.hom.app D).hom = D.obj.compareHom :=
  h.finiteProjectiveCanAdjunction_counit_app_hom hs hcover D

end ExactSquare

end TauCeti
