/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Map.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.ModuleCat
public import TauCeti.RingTheory.Almost.Algebra
import Mathlib.CategoryTheory.Adjunction.Unique
import TauCeti.CategoryTheory.Monoidal.Mod.Comap

/-!
# Modules over almost algebras

Let `S = (V, m)` be a basic setup. A module over an almost `V`-algebra `A` is a module object over
`A` in the monoidal category `TauCeti.Almost.Module S` of almost `V`-modules. This file shows that
these modules are almost modules for another basic setup, so that the theory of almost modules
applies to them.

* For a commutative `V`-algebra `R`, modules over `R^a` are the same as almost modules over the base
  changed setup `(R, mR)` (`TauCeti.Almost.Algebra.baseChangeEquiv`).
* For an almost algebra `A` with algebra of almost elements `A_* = Hom(V^a, A)`, modules over `A`
  are the same as almost modules over `(A_*, m A_*)` (`TauCeti.Almost.Algebra.moduleEquiv`).

The almost elements `Hom(V^a, M)` of an `A`-module `M` form an `A_*`-module, on which `a : V^a ⟶ A`
acts by `V^a ≅ V^a ⊗ V^a ⟶ A ⊗ M ⟶ M`. This is the module of almost elements of the almost
`A_*`-module that corresponds to `M`.

## Main declarations

* `TauCeti.Almost.Algebra.toAlmostMod`: almostification `M ↦ M^a` from `R`-modules to modules over
  the almost algebra `R^a`.
* `TauCeti.Almost.Algebra.adjElementsMod`: it is left adjoint to the functor `N ↦ N_*` of almost
  elements, `TauCeti.Almost.Algebra.elementsMod`.
* `TauCeti.Almost.Algebra.isLocalization_toAlmostMod`: it is the localization of `R`-modules at
  the almost isomorphisms of the setup `S.baseChange R`.
* `TauCeti.Almost.Algebra.baseChangeEquiv`: the equivalence
  `Module (S.baseChange R) ≌ Mod (Module S) R^a`, compatible with almostification.
* `TauCeti.Almost.Algebra.moduleElements`: the functor `M ↦ M_*` from modules over an almost algebra
  `A` to `A_*`-modules.
* `TauCeti.Almost.Algebra.moduleEquiv`: the equivalence
  `Mod (Module S) A ≌ Module (S.baseChange A_*)`.
* `TauCeti.Almost.Algebra.moduleEquivElementsIso`: under this equivalence, almost elements over the
  setup `S.baseChange A_*` correspond to `moduleElements`.
* `TauCeti.Almost.Algebra.moduleEquiv_elements_action`: the resulting formula for the action of
  `A_*`.
* `TauCeti.Almost.Algebra.moduleEquivForgetIso`: the underlying almost `V`-module of `M` is
  recovered from the almost elements of `moduleEquiv.functor.obj M`.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, Lecture Notes in Mathematics 1800, §2.2, in
  particular (2.2.8), Remark 2.2.12 and Proposition 2.2.13.
-/

public section

universe u

open CategoryTheory MonoidalCategory TensorProduct
open scoped MonObj Obj

namespace TauCeti.Almost

variable {V : Type u} [CommRing V] (S : BasicSetup V)

namespace Algebra

/-! ### Modules over `R^a` and base change of the setup -/

section BaseChange

variable (R : CommAlgCat.{u} V)

-- The body is exposed so that types such as the carrier `Hom(V^a, N)` below can be stated.
/-- **Almostification of modules over an algebra**: an `R`-module `M` gives a module `M^a` over the
almost algebra `R^a`. The underlying almost module is the almostification of the `V`-module `M`. -/
@[expose]
noncomputable def toAlmostMod : ModuleCat.{u} R ⥤ Mod (Module S) ((toAlmost S).obj R).X :=
  letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of V R)
  ModuleCat.toMod (AlgCat.of V R) ⋙ (Module.toAlmost S).mapMod (ModuleCat.of V R)

/-- The underlying almost module of `M^a` is the almostification of the restriction of scalars of
`M` to `V`. -/
@[simp]
theorem toAlmostMod_obj_X (M : ModuleCat.{u} R) :
    ((toAlmostMod S R).obj M).X =
      (Module.toAlmost S).obj ((ModuleCat.restrictScalars (algebraMap V R)).obj M) :=
  (rfl)

/-- The underlying morphism of almost modules of `f^a` is the almostification of `f`. -/
@[simp]
theorem toAlmostMod_map_hom {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    ((toAlmostMod S R).map f).hom =
      (Module.toAlmost S).map ((ModuleCat.restrictScalars (algebraMap V R)).map f) :=
  (rfl)

/-- The almost algebra `R^a` acts on `M^a` by the tensorator of almostification followed by the
almostification of the action `r ⊗ₜ m ↦ r • m` of `R` on `M`
(`ModuleCat.toMod_obj_smul_hom_tmul`). -/
@[simp]
theorem toAlmostMod_obj_smul (M : ModuleCat.{u} R) :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of V R)
    γ[((toAlmost S).obj R).X, ((toAlmostMod S R).obj M).X] =
      Functor.LaxMonoidal.μ (Module.toAlmost S) (ModuleCat.of V R)
          ((ModuleCat.restrictScalars (algebraMap V R)).obj M) ≫
        (Module.toAlmost S).map
          γ[ModuleCat.of V R, ((ModuleCat.toMod (AlgCat.of V R)).obj M).X] :=
  letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of V R)
  (Module.toAlmost S).mapMod_obj_smul (ModuleCat.of V R) ((ModuleCat.toMod (AlgCat.of V R)).obj M)

-- The body is exposed so that types such as the carrier `Hom(V^a, N)` below can be stated.
/-- The functor of almost elements `N ↦ N_* = Hom(V^a, N)` from modules over the almost algebra
`R^a` to `R`-modules. The action of `R` is described by `elementsMod_obj_smul`. -/
@[expose]
noncomputable def elementsMod : Mod (Module S) ((toAlmost S).obj R).X ⥤ ModuleCat.{u} R :=
  letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of V R)
  ((Module.elements S).mapMod ((Module.toAlmost S).obj (ModuleCat.of V R)) ⋙
    Mod.comap (A := ModuleCat.of V R)
      (B := (Module.elements S).obj ((Module.toAlmost S).obj (ModuleCat.of V R)))
      ((Module.adjElements S).unit.app (ModuleCat.of V R))) ⋙
      ModuleCat.ofMod (AlgCat.of V R)

/-- The underlying type of the `R`-module `N_*` is `Hom(V^a, N)`. -/
theorem elementsMod_obj_carrier (N : Mod (Module S) ((toAlmost S).obj R).X) :
    ((elementsMod S R).obj N : Type u) = ((Module.toAlmost S).obj (ModuleCat.of V V) ⟶ N.X) :=
  (rfl)

/-- A morphism of modules over `R^a` acts on almost elements by composition. -/
@[simp]
theorem elementsMod_map_hom_apply {N N' : Mod (Module S) ((toAlmost S).obj R).X} (f : N ⟶ N')
    (x : (elementsMod S R).obj N) :
    ((elementsMod S R).map f).hom x =
      (x : (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ N.X) ≫ f.hom :=
  (rfl)

/-- An element `r` of `R` acts on an almost element `x : V^a ⟶ N` of a module over `R^a` by the
composite `V^a ≅ V^a ⊗ V^a ⟶ R^a ⊗ N ⟶ N` of `r ⊗ x` with the action. Here `r` stands for the
almostification of `V → R`, `1 ↦ r`. -/
theorem elementsMod_obj_smul (N : Mod (Module S) ((toAlmost S).obj R).X) (r : R)
    (x : (elementsMod S R).obj N) :
    ((r • x : (elementsMod S R).obj N) : (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ N.X) =
      (λ_ ((Module.toAlmost S).obj (𝟙_ (ModuleCat.{u} V)))).inv ≫
        Functor.LaxMonoidal.ε (Module.toAlmost S) ▷ _ ≫
          ((Module.toAlmost S).map (ModuleCat.ofHom (LinearMap.toSpanSingleton V R r)) ⊗ₘ
            (x : (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ N.X)) ≫
              γ[((toAlmost S).obj R).X, N.X] := by
  let := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of V R)
  let P := ((Module.elements S).mapMod ((Module.toAlmost S).obj (ModuleCat.of V R))).obj N
  let u := (Module.adjElements S).unit.app (ModuleCat.of V R)
  -- The module object `(Mod.comap u).obj P` carries `Mod.scalarRestriction u P.X` by definition.
  have h : γ[ModuleCat.of V R, ((Mod.comap (A := ModuleCat.of V R)
      (B := (Module.elements S).obj ((Module.toAlmost S).obj (ModuleCat.of V R))) u).obj P).X] =
      u ▷ (Module.elements S).obj N.X ≫ Functor.LaxMonoidal.μ (Module.elements S) _ N.X ≫
        (Module.elements S).map γ[((toAlmost S).obj R).X, N.X] :=
    (Mod.scalarRestriction_smul (A := ModuleCat.of V R)
      (B := (Module.elements S).obj ((Module.toAlmost S).obj (ModuleCat.of V R))) u P.X).trans
      (congrArg (u ▷ (Module.elements S).obj N.X ≫ ·) (Functor.mapMod_obj_smul _ _ N))
  have hr : u.hom r = (Module.toAlmost S).map
      (ModuleCat.ofHom (LinearMap.toSpanSingleton V R r)) :=
    Module.adjElements_unit_app_hom_apply S (ModuleCat.of V R) r
  have hμ := Module.elements_μ_hom_tmul S _ N.X (u.hom r) x
  refine (ModuleCat.ofMod_obj_smul (AlgCat.of V R) _ r x).trans ?_
  refine (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) (r ⊗ₜ[V] x)).trans ?_
  rw [← hr]
  -- By definition of the composition and of `u ▷ _` in `ModuleCat V`, the right side of `h` sends
  -- `r ⊗ₜ x` to `μ (u r ⊗ₜ x) ≫ γ` (`Module.elements_map_hom_apply`). The lemmas for these steps do
  -- not rewrite here, because the carrier of `N_*` is a type of morphisms only up to unfolding.
  refine (congrArg (· ≫ γ[((toAlmost S).obj R).X, N.X]) hμ).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- The underlying `V`-module of the `R`-module `N_*` is the module of almost elements of the
underlying almost module of `N`. -/
noncomputable def elementsModCompRestrictScalarsIso :
    elementsMod S R ⋙ ModuleCat.restrictScalars (algebraMap V R) ≅
      Mod.forget ((toAlmost S).obj R).X ⋙ Module.elements S :=
  letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of V R)
  Functor.isoWhiskerLeft
    ((Module.elements S).mapMod ((Module.toAlmost S).obj (ModuleCat.of V R)) ⋙
      Mod.comap (A := ModuleCat.of V R)
        (B := (Module.elements S).obj ((Module.toAlmost S).obj (ModuleCat.of V R)))
        ((Module.adjElements S).unit.app (ModuleCat.of V R)))
    (ModuleCat.ofModCompRestrictScalarsIso (AlgCat.of V R))

/-- On underlying types, `elementsModCompRestrictScalarsIso` is the identity. -/
@[simp]
theorem elementsModCompRestrictScalarsIso_hom_app_hom_apply
    (N : Mod (Module S) ((toAlmost S).obj R).X) (x : (elementsMod S R).obj N) :
    dsimp% only [Functor.comp_obj]
      ((elementsModCompRestrictScalarsIso S R).hom.app N).hom x = x :=
  (rfl)

/-- **Almostification of modules over `R` is left adjoint to almost elements.** -/
noncomputable def adjElementsMod : toAlmostMod S R ⊣ elementsMod S R :=
  letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of V R)
  (ModuleCat.modEquivalence (AlgCat.of V R)).toAdjunction.comp
    ((Module.adjElements S).mapMod (ModuleCat.of V R))

/-- The unit `M → (M^a)_*` of `adjElementsMod` sends `x` to the almostification of the map `V → M`,
`1 ↦ x`. -/
@[simp]
theorem adjElementsMod_unit_app_hom_apply (M : ModuleCat.{u} R) (x : M) :
    dsimp% only [Functor.comp_obj, Functor.id_obj]
      ((adjElementsMod S R).unit.app M).hom x =
        (Module.toAlmost S).map (ModuleCat.ofHom (LinearMap.toSpanSingleton V
          ((ModuleCat.restrictScalars (algebraMap V R)).obj M) x)) := by
  let := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of V R)
  have h := (Module.adjElements S).mapMod_unit_app_hom (ModuleCat.of V R)
    ((ModuleCat.toMod (AlgCat.of V R)).obj M)
  refine (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (Adjunction.comp_unit_app
    (ModuleCat.modEquivalence (AlgCat.of V R)).toAdjunction
    ((Module.adjElements S).mapMod (ModuleCat.of V R)) M)) x).trans ?_
  -- The unit of `ModuleCat.modEquivalence` and the functor `ModuleCat.ofMod` do not change elements
  -- (`ModuleCat.modEquivalence_unitIso_hom_app_hom_apply`, `ModuleCat.ofMod_map_hom_apply`).
  refine (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) x).trans ?_
  exact Module.adjElements_unit_app_hom_apply S
    ((ModuleCat.restrictScalars (algebraMap V R)).obj M) x

/-- The underlying morphism of the counit `(N_*)^a ⟶ N` of `adjElementsMod` is the counit of the
adjunction of almost modules, after the identification `elementsModCompRestrictScalarsIso` of the
`V`-module underlying `N_*` with the almost elements of `N.X`. -/
@[simp]
theorem adjElementsMod_counit_app_hom (N : Mod (Module S) ((toAlmost S).obj R).X) :
    dsimp% only [Functor.comp_obj, Functor.id_obj]
      ((adjElementsMod S R).counit.app N).hom =
        (Module.toAlmost S).map ((elementsModCompRestrictScalarsIso S R).hom.app N) ≫
          (Module.adjElements S).counit.app N.X := by
  let := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of V R)
  refine (congrArg Mod.Hom.hom (Adjunction.comp_counit_app
    (ModuleCat.modEquivalence (AlgCat.of V R)).toAdjunction
    ((Module.adjElements S).mapMod (ModuleCat.of V R)) N)).trans ?_
  -- By definition, the underlying morphism of a composite in `Mod` is the composite of the
  -- underlying morphisms, and that of the counit of `ModuleCat.modEquivalence` is a component of
  -- `ModuleCat.ofModCompRestrictScalarsIso`, of which `elementsModCompRestrictScalarsIso` is a
  -- whiskering.
  exact (Module.toAlmost S).map ((elementsModCompRestrictScalarsIso S R).hom.app N) ≫=
    (Module.adjElements S).mapMod_counit_app_hom (ModuleCat.of V R) N

/-- The functor `N ↦ N_*` from modules over `R^a` to `R`-modules is fully faithful. -/
noncomputable def fullyFaithfulElementsMod : (elementsMod S R).FullyFaithful :=
  letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of V R)
  ((Module.adjElements S).mapMod (ModuleCat.of V R)).fullyFaithfulROfIsIsoCounit.comp
    (ModuleCat.modEquivalence (AlgCat.of V R)).fullyFaithfulInverse

/-- The functor `N ↦ N_*` from modules over `R^a` to `R`-modules is full. -/
instance : (elementsMod S R).Full :=
  (fullyFaithfulElementsMod S R).full

/-- The functor `N ↦ N_*` from modules over `R^a` to `R`-modules is faithful. -/
instance : (elementsMod S R).Faithful :=
  (fullyFaithfulElementsMod S R).faithful

/-- `f^a` is an isomorphism of modules over `R^a` iff `f` is an almost isomorphism of `R`-modules
for the setup `S.baseChange R`. -/
@[simp]
theorem isIso_toAlmostMod_map_iff {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    IsIso ((toAlmostMod S R).map f) ↔ (S.baseChange R).IsAlmostIso f.hom := by
  let : _root_.Module V M := _root_.Module.compHom M (algebraMap V R)
  let : _root_.Module V N := _root_.Module.compHom N (algebraMap V R)
  have : IsScalarTower V R M := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower V R N := .of_algebraMap_smul fun _ _ ↦ rfl
  rw [BasicSetup.isAlmostIso_baseChange_iff, ← isIso_iff_of_reflects_iso _ (Mod.forget _),
    Mod.forget_map, toAlmostMod_map_hom]
  -- The linear map of `(ModuleCat.restrictScalars (algebraMap V R)).map f` is
  -- `f.hom.restrictScalars V` by definition.
  exact Module.isIso_toAlmost_map_iff S ((ModuleCat.restrictScalars (algebraMap V R)).map f)

/-- **Modules over `R^a` are the localization of `R`-modules at the almost isomorphisms** of the
setup `S.baseChange R`. -/
instance isLocalization_toAlmostMod : (toAlmostMod S R).IsLocalization
    ((S.baseChange R).almostZero : ObjectProperty (ModuleCat.{u} R)).isoModSerre := by
  have h : ((S.baseChange R).almostZero : ObjectProperty (ModuleCat.{u} R)).isoModSerre =
      (MorphismProperty.isomorphisms _).inverseImage (toAlmostMod S R) := by
    ext M N f
    rw [← BasicSetup.isAlmostIso_iff_isoModSerre, MorphismProperty.inverseImage_iff,
      MorphismProperty.isomorphisms.iff, isIso_toAlmostMod_map_iff]
  rw [h]
  exact (adjElementsMod S R).isLocalization

/-- **Change of basic setup** (Gabber–Ramero, Remark 2.2.12): for a commutative `V`-algebra `R`,
almost `R`-modules for the setup `S.baseChange R` are the same as modules over the almost
`V`-algebra `R^a`. The equivalence is compatible with almostification
(`toAlmostCompBaseChangeEquivIso`) and with almost elements
(`baseChangeEquivInverseCompElementsIso`). -/
noncomputable def baseChangeEquiv :
    Module (S.baseChange R) ≌ Mod (Module S) ((toAlmost S).obj R).X :=
  Localization.uniq (Module.toAlmost (S.baseChange R)) (toAlmostMod S R)
    ((S.baseChange R).almostZero : ObjectProperty (ModuleCat.{u} R)).isoModSerre

/-- Under `baseChangeEquiv`, the almost module `M^a` for the setup `S.baseChange R` corresponds to
the module `M^a` over `R^a`. -/
noncomputable def toAlmostCompBaseChangeEquivIso :
    Module.toAlmost (S.baseChange R) ⋙ (baseChangeEquiv S R).functor ≅ toAlmostMod S R :=
  Localization.compUniqFunctor _ _ _

/-- Under `baseChangeEquiv`, almost elements for the setup `S.baseChange R` correspond to almost
elements of modules over `R^a`. -/
noncomputable def baseChangeEquivInverseCompElementsIso :
    (baseChangeEquiv S R).inverse ⋙ Module.elements (S.baseChange R) ≅ elementsMod S R :=
  (((Module.adjElements (S.baseChange R)).comp (baseChangeEquiv S R).toAdjunction).ofNatIsoLeft
    (toAlmostCompBaseChangeEquivIso S R)).rightAdjointUniq (adjElementsMod S R)

end BaseChange

/-! ### Modules over an almost algebra -/

section ModuleEquiv

variable (A : Algebra S)

-- `moduleElements` below is by definition restriction of scalars along `(counitIsoX S A).hom`,
-- followed by `elementsMod` (`counitIsoX_hom`). The isomorphisms
-- `moduleElementsCompRestrictScalarsIso` and `moduleEquivElementsIso` are whiskerings with this
-- restriction and rely on it.
/-- The isomorphism `(A_*)^a ≅ A` of monoid objects in almost modules. -/
private noncomputable def counitIsoX : ((toAlmost S).obj ((elements S).obj A)).X ≅ A.X :=
  (CommMon.forget (Module S)).mapIso (asIso ((adj S).counit.app A))

/-- The morphism of `counitIsoX` is the counit of `adj S` on underlying monoid objects. -/
private theorem counitIsoX_hom : (counitIsoX S A).hom = ((adj S).counit.app A).hom.hom :=
  (rfl)

private instance : IsMonHom (counitIsoX S A).hom :=
  ((adj S).counit.app A).hom.isMonHom_hom

-- The body is exposed so that types such as the carrier `Hom(V^a, N)` below can be stated.
/-- The functor of **almost elements** `M ↦ M_* = Hom(V^a, M)` from modules over an almost algebra
`A` to modules over its algebra `A_*` of almost elements. The action of `A_*` is described by
`moduleElements_obj_smul` (Gabber–Ramero, (2.2.8)). -/
@[expose]
noncomputable def moduleElements : Mod (Module S) A.X ⥤ ModuleCat.{u} ((elements S).obj A) :=
  haveI : IsMonHom (M := ((toAlmost S).obj ((elements S).obj A)).X) (N := A.X)
      ((adj S).counit.app A).hom.hom := ((adj S).counit.app A).hom.isMonHom_hom
  Mod.comap (A := ((toAlmost S).obj ((elements S).obj A)).X) (B := A.X)
    ((adj S).counit.app A).hom.hom ⋙ elementsMod S ((elements S).obj A)

/-- The underlying type of the `A_*`-module `M_*` is `Hom(V^a, M)`. -/
theorem moduleElements_obj_carrier (M : Mod (Module S) A.X) :
    ((moduleElements S A).obj M : Type u) =
      ((Module.toAlmost S).obj (ModuleCat.of V V) ⟶ M.X) :=
  (rfl)

/-- A morphism of `A`-modules acts on almost elements by composition. -/
@[simp]
theorem moduleElements_map_hom_apply {M N : Mod (Module S) A.X} (f : M ⟶ N)
    (x : (moduleElements S A).obj M) :
    ((moduleElements S A).map f).hom x =
      (x : (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ M.X) ≫ f.hom :=
  (rfl)

/-- An almost element `a : V^a ⟶ A` acts on an almost element `x : V^a ⟶ M` of an `A`-module `M` by
the composite `V^a ≅ V^a ⊗ V^a ⟶ A ⊗ M ⟶ M` of `a ⊗ x` with the action (Gabber–Ramero,
(2.2.8)). -/
theorem moduleElements_obj_smul (M : Mod (Module S) A.X) (a : (elements S).obj A)
    (x : (moduleElements S A).obj M) :
    ((a • x : (moduleElements S A).obj M) :
        (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ M.X) =
      (λ_ ((Module.toAlmost S).obj (𝟙_ (ModuleCat.{u} V)))).inv ≫
        Functor.LaxMonoidal.ε (Module.toAlmost S) ▷ _ ≫
          ((a : (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ A.X) ⊗ₘ
            (x : (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ M.X)) ≫ γ[A.X, M.X] := by
  have ha : (Module.toAlmost S).map (ModuleCat.ofHom (LinearMap.toSpanSingleton V _ a)) ≫
      (counitIsoX S A).hom = a :=
    (congrArg (_ ≫ ·) ((counitIsoX_hom S A).trans (adj_counit_app_hom_hom S A))).trans
      (Module.toAlmost_map_toSpanSingleton_comp_adjElements_counit_app S A.X a)
  -- The module object `(Mod.comap f).obj M` carries `Mod.scalarRestriction f M.X` by definition.
  have hγ : γ[((toAlmost S).obj ((elements S).obj A)).X,
      ((Mod.comap (counitIsoX S A).hom).obj M).X] = (counitIsoX S A).hom ▷ M.X ≫ γ[A.X, M.X] :=
    Mod.scalarRestriction_smul (counitIsoX S A).hom M.X
  refine (elementsMod_obj_smul S _ ((Mod.comap (counitIsoX S A).hom).obj M) a x).trans ?_
  refine congrArg (_ ≫ _ ≫ ·) ((congrArg (_ ≫ ·) hγ).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ γ[A.X, M.X]) ((tensorHom_comp_whiskerRight _ _ _).trans (congrArg (· ⊗ₘ _) ha)))

/-- The underlying `V`-module of the `A_*`-module `M_*` is the module of almost elements of the
underlying almost module of `M`. -/
noncomputable def moduleElementsCompRestrictScalarsIso :
    moduleElements S A ⋙ ModuleCat.restrictScalars (algebraMap V ((elements S).obj A)) ≅
      Mod.forget A.X ⋙ Module.elements S :=
  Functor.isoWhiskerLeft (Mod.comap (counitIsoX S A).hom)
    (elementsModCompRestrictScalarsIso S ((elements S).obj A))

/-- On underlying types, `moduleElementsCompRestrictScalarsIso` is the identity. -/
@[simp]
theorem moduleElementsCompRestrictScalarsIso_hom_app_hom_apply (M : Mod (Module S) A.X)
    (x : (moduleElements S A).obj M) :
    dsimp% only [Functor.comp_obj]
      ((moduleElementsCompRestrictScalarsIso S A).hom.app M).hom x = x :=
  (rfl)

/-- **Modules over an almost algebra** (Gabber–Ramero, Remark 2.2.12): for an almost `V`-algebra
`A`, modules over `A` are the same as almost modules over the algebra `A_*` of almost elements, for
the setup `S.baseChange A_*` whose ideal is generated by `m`. -/
noncomputable def moduleEquiv :
    Mod (Module S) A.X ≌ Module (S.baseChange ((elements S).obj A)) :=
  (Mod.comapEquivalence (counitIsoX S A)).trans (baseChangeEquiv S ((elements S).obj A)).symm

/-- The almost elements of the almost `A_*`-module that corresponds to an `A`-module `M` are the
`A_*`-module `M_* = Hom(V^a, M)`, naturally in `M`. -/
noncomputable def moduleEquivElementsIso :
    (moduleEquiv S A).functor ⋙ Module.elements (S.baseChange ((elements S).obj A)) ≅
      moduleElements S A :=
  Functor.isoWhiskerLeft (Mod.comap (counitIsoX S A).hom)
    (baseChangeEquivInverseCompElementsIso S ((elements S).obj A))

/-- Under `moduleEquivElementsIso`, an element `a : V^a ⟶ A` of `A_*` acts on the almost elements of
the almost `A_*`-module corresponding to an `A`-module `M` through the action of `A` on `M`. -/
theorem moduleEquiv_elements_action (M : Mod (Module S) A.X) (a : (elements S).obj A)
    (m : (Module.elements (S.baseChange ((elements S).obj A))).obj
      ((moduleEquiv S A).functor.obj M)) :
    (((moduleEquivElementsIso S A).hom.app M).hom (a • m) :
        (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ M.X) =
      (λ_ ((Module.toAlmost S).obj (𝟙_ (ModuleCat.{u} V)))).inv ≫
        Functor.LaxMonoidal.ε (Module.toAlmost S) ▷ _ ≫
          ((a : (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ A.X) ⊗ₘ
            (((moduleEquivElementsIso S A).hom.app M).hom m :
              (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ M.X)) ≫ γ[A.X, M.X] :=
  (map_smul ((moduleEquivElementsIso S A).hom.app M).hom a m).trans
    (moduleElements_obj_smul S A M a _)

/-- The underlying almost `V`-module of an `A`-module `M` is recovered from the corresponding almost
`A_*`-module: take its almost elements, restrict scalars along `V → A_*` and almostify
(Gabber–Ramero, Remark 2.2.12). -/
noncomputable def moduleEquivForgetIso :
    (moduleEquiv S A).functor ⋙ Module.elements (S.baseChange ((elements S).obj A)) ⋙
        ModuleCat.restrictScalars (algebraMap V ((elements S).obj A)) ⋙ Module.toAlmost S ≅
      Mod.forget A.X :=
  Functor.isoWhiskerRight (moduleEquivElementsIso S A)
      (ModuleCat.restrictScalars (algebraMap V ((elements S).obj A)) ⋙ Module.toAlmost S) ≪≫
    Functor.isoWhiskerRight (moduleElementsCompRestrictScalarsIso S A) (Module.toAlmost S) ≪≫
      Functor.isoWhiskerLeft (Mod.forget A.X) (asIso (Module.adjElements S).counit)

/-- At an `A`-module `M`, the isomorphism `moduleEquivForgetIso` is the almostification of the
identification `moduleEquivElementsIso` of the almost elements with `M_*`, followed by the counit
`(M_*)^a ⟶ M` of the adjunction between almostification and almost elements. -/
theorem moduleEquivForgetIso_hom_app (M : Mod (Module S) A.X) :
    dsimp% only [Functor.comp_obj, Functor.id_obj]
      (moduleEquivForgetIso S A).hom.app M =
        (Module.toAlmost S).map
            ((ModuleCat.restrictScalars (algebraMap V ((elements S).obj A))).map
              ((moduleEquivElementsIso S A).hom.app M)) ≫
          (Module.toAlmost S).map ((moduleElementsCompRestrictScalarsIso S A).hom.app M) ≫
            (Module.adjElements S).counit.app M.X :=
  (rfl)

end ModuleEquiv

end Algebra

end TauCeti.Almost
