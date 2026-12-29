/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Sheaves.LocallySurjective
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.LocallyBijective
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic
import TauCeti.CategoryTheory.Sites.LocallyConstant.Module

/-!
# The constant sheaf of a ring is the sheaf of locally constant functions

Let `X` be a topological space and `R` a ring. Mathlib's constant sheaf of abelian groups with
value `R` on `X` (`CategoryTheory.constantSheaf`) is the sheafification of the constant presheaf,
which is the form in which sheaf cohomology `CategoryTheory.Sheaf.H` and the Čech complexes of a
cover with constant coefficients are written. The sheaf `TopCat.locallyConstantAddCommGrpSheaf X R`
of locally constant `R`-valued functions, `U ↦ LocallyConstant U R`, is the concrete model of the
same sheaf: for `R = ℤ` it is the sheaf `ℤ_X`, the kernel of the exponential map of smooth
functions with values in a circle, into whose cohomology the connecting maps of the exponential
sequence send the classes of circle-valued transition functions. This file identifies the two.

The comparison is induced by the map from the constant presheaf sending `r` to the constant
function `r` (`TopCat.constToLocallyConstant`), which is locally bijective:

* it is locally injective, since two constants that agree at one point are equal, and an open
  set without points is covered by the empty family;
* it is locally surjective, since a locally constant function is constant on each of its fibres,
  and these fibres are open and cover its domain.

So it induces an isomorphism from the sheafification (`TopCat.constantSheafIsoLocallyConstant`,
through `CategoryTheory.isIso_homMk_sheafifyLift`), which sends the class of `r` over an
open `U` to the constant function `r` on `U`
(`TopCat.constantSheafIsoLocallyConstant_hom_hom_app_toSheafify_app`), in particular
the image of `r` under the unit of `CategoryTheory.constantSheafAdj` to the constant function on
`X`.

## Main definitions

* `TopCat.constToLocallyConstant X R`: the map from the constant presheaf with
  value `R` to the locally constant functions, sending `r` to the constant function `r`.
* `TopCat.constantSheafToLocallyConstant X R`: the induced map of sheaves.
* `TopCat.constantSheafIsoLocallyConstant X R`: the constant sheaf of abelian
  groups with value `R` is the sheaf of locally constant `R`-valued functions.

## Main results

* `TopCat.toSheafify_comp_constantSheafToLocallyConstant_hom`: the comparison
  sends the class of `r` to the constant function `r`.
* `TopCat.constantSheafIsoLocallyConstant_hom_hom_app_constantSheafAdj_unit_app`:
  on global sections, the comparison sends the image of `r` under the unit of the constant sheaf
  adjunction to the constant function `r` on `X`.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  Chapter II, §1 and Exercise 1.1 (the constant sheaf as the sheafification of the constant
  presheaf, and as the sheaf of locally constant functions).

For sheaves of modules, a morphism of constant sheaves whose source has a finitely generated
value is near each point the constant morphism given by a homomorphism of modules
(`TopCat.Sheaf.exists_constantSheaf_map_app_eq`).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TopCat

variable (X : TopCat.{u}) (R : Type u) [Ring R]

/-- The map from the constant presheaf with value `R` to the sheaf of locally constant `R`-valued
functions, sending `r` to the constant function `r` on every open set. -/
def constToLocallyConstant :
    (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of R) ⟶
      (locallyConstantAddCommGrpSheaf X R).obj where
  app U := AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom (X := U.unop))
  naturality _ _ _ := by
    ext
    rfl

variable {X R} in
/-- The component of `constToLocallyConstant` over `U` sends `r` to the constant
function `r` on `U`. This and the other elementwise lemmas taking an element of the constant
presheaf are not `simp` lemmas: `simp` rewrites the type of that element by
`CategoryTheory.Functor.const_obj_obj`, so their left-hand sides are not in simp normal form. The
morphism-level forms, such as `TopCat.toSheafify_comp_constantSheafIsoLocallyConstant_hom_hom`,
are `simp` lemmas. -/
theorem constToLocallyConstant_app_apply (U : (Opens X)ᵒᵖ) (r : R) :
    (constToLocallyConstant X R).app U r = LocallyConstant.const U.unop r :=
  (rfl)

/-- Constant sections that agree are locally equal: two constants that agree at a point of `U`
are equal, and every point of `U` gives such a point. -/
instance : CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
    (constToLocallyConstant X R) where
  equalizerSieve_mem {U} r s h x hx := by
    -- By definition, the component over `U` is `LocallyConstant.const`.
    have h' : LocallyConstant.const U.unop r = LocallyConstant.const U.unop s := h
    obtain rfl : r = s := by simpa using congr($h' ⟨x, hx⟩)
    exact ⟨U.unop, 𝟙 _, by simp [CategoryTheory.Presheaf.equalizerSieve_self_eq_top], hx⟩

/-- Every locally constant function is locally a constant: it is constant on each of its fibres,
and these are open and cover its domain. -/
instance : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
    (constToLocallyConstant X R) := by
  -- By definition, the sections of `locallyConstantAddCommGrpSheaf X R` over `U` are
  -- `LocallyConstant U R`.
  refine (Presheaf.isLocallySurjective_iff _).2 fun U (f : LocallyConstant U R) x hx ↦ ?_
  -- On the fibre of `f` through `x`, an open subset of `U`, `f` is the constant `f ⟨x, hx⟩`.
  refine ⟨f.fiberOpen (f ⟨x, hx⟩), f.fiberOpen_le _,
    ⟨f ⟨x, hx⟩, LocallyConstant.ext fun y ↦ ?_⟩, f.mem_fiberOpen hx⟩
  rw [constToLocallyConstant_app_apply, LocallyConstant.coe_const, Function.const_apply]
  -- The restriction of `f` to the fibre is `f` composed with the inclusion.
  refine Eq.trans ?_ (LocallyConstant.congr_fun (locallyConstantAddCommGrpSheaf_obj_map_apply
    (homOfLE (f.fiberOpen_le (f ⟨x, hx⟩))).op f).symm y)
  rw [LocallyConstant.coe_comap_apply]
  exact (f.apply_eq_of_mem_fiberOpen y.property _).symm

/-- The map from the constant sheaf with value `R`, written as the sheafification of the constant
presheaf, to the sheaf of locally constant `R`-valued functions, induced by
`constToLocallyConstant`. -/
def constantSheafToLocallyConstant :
    (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        ((Functor.const _).obj (AddCommGrpCat.of R)) ⟶
      locallyConstantAddCommGrpSheaf X R :=
  ⟨sheafifyLift _ (constToLocallyConstant X R)
    (locallyConstantAddCommGrpSheaf X R).property⟩

/-- The class in the constant sheaf of an element `r` is sent to the constant function `r`. -/
@[reassoc (attr := simp)]
theorem toSheafify_comp_constantSheafToLocallyConstant_hom :
    toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj (AddCommGrpCat.of R)) ≫
        (constantSheafToLocallyConstant X R).hom =
      constToLocallyConstant X R :=
  toSheafify_sheafifyLift _ _ _

instance : IsIso (constantSheafToLocallyConstant X R) :=
  isIso_homMk_sheafifyLift _ (constToLocallyConstant X R)

/-- **The constant sheaf is the sheaf of locally constant functions.** For a ring `R`, the
constant sheaf of abelian groups with value `R` on `X` is the sheaf `U ↦ LocallyConstant U R` of
locally constant `R`-valued functions; for `R = ℤ` it is the sheaf `ℤ_X`. -/
def constantSheafIsoLocallyConstant :
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (AddCommGrpCat.of R) ≅
      locallyConstantAddCommGrpSheaf X R :=
  -- `constantSheaf` is by definition the sheafification of the constant presheaf; elaborating
  -- `asIso` without the expected type lets the `IsIso` instance be found in that form.
  (asIso (constantSheafToLocallyConstant X R) :)

/-- The comparison isomorphism is the comparison map. This is not a `simp` lemma: its right-hand
side has source the sheafification of the constant presheaf rather than `constantSheaf`. -/
theorem constantSheafIsoLocallyConstant_hom :
    (constantSheafIsoLocallyConstant X R).hom =
      constantSheafToLocallyConstant X R :=
  (rfl)

/-- The comparison isomorphism sends the class of a constant to that constant function. -/
@[reassoc (attr := simp)]
theorem toSheafify_comp_constantSheafIsoLocallyConstant_hom_hom :
    toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj (AddCommGrpCat.of R)) ≫
        (constantSheafIsoLocallyConstant X R).hom.hom =
      constToLocallyConstant X R :=
  toSheafify_comp_constantSheafToLocallyConstant_hom X R

/-- The inverse comparison isomorphism sends a constant function back to the class of the
constant. -/
@[reassoc (attr := simp)]
theorem constToLocallyConstant_comp_constantSheafIsoLocallyConstant_inv_hom :
    constToLocallyConstant X R ≫
        (constantSheafIsoLocallyConstant X R).inv.hom =
      toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj (AddCommGrpCat.of R)) := by
  rw [← toSheafify_comp_constantSheafIsoLocallyConstant_hom_hom, Category.assoc,
    ObjectProperty.isoHom_inv_id_hom]
  exact Category.comp_id _

variable {X R}

/-- Over an open `U`, the comparison isomorphism sends the class of `r` to the constant function
`r` on `U`. -/
theorem constantSheafIsoLocallyConstant_hom_hom_app_toSheafify_app
    (U : (Opens X)ᵒᵖ) (r : R) :
    (constantSheafIsoLocallyConstant X R).hom.hom.app U
        ((toSheafify (Opens.grothendieckTopology X)
          ((Functor.const _).obj (AddCommGrpCat.of R))).app U r) =
      LocallyConstant.const U.unop r := by
  rw [← constToLocallyConstant_app_apply, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, toSheafify_comp_constantSheafIsoLocallyConstant_hom_hom]

/-- Over an open `U`, the inverse comparison isomorphism sends the constant function `r` on `U` to
the class of `r`. -/
@[simp]
theorem constantSheafIsoLocallyConstant_inv_hom_app_const
    (U : (Opens X)ᵒᵖ) (r : R) :
    (constantSheafIsoLocallyConstant X R).inv.hom.app U
        (LocallyConstant.const U.unop r) =
      (toSheafify (Opens.grothendieckTopology X)
        ((Functor.const _).obj (AddCommGrpCat.of R))).app U r := by
  rw [← constToLocallyConstant_app_apply, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app,
    constToLocallyConstant_comp_constantSheafIsoLocallyConstant_inv_hom]

/-- On global sections, the comparison isomorphism sends the image of `r` under the unit of the
adjunction between the constant sheaf and global sections to the constant function `r` on `X`. -/
theorem constantSheafIsoLocallyConstant_hom_hom_app_constantSheafAdj_unit_app
    (r : R) :
    (constantSheafIsoLocallyConstant X R).hom.hom.app (op ⊤)
        ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
          isTerminalTop).unit.app (AddCommGrpCat.of R) r) =
      LocallyConstant.const (⊤ : Opens X) r := by
  rw [constantSheafAdj_unit_app, constantSheafIsoLocallyConstant_hom_hom_app_toSheafify_app]

end TopCat

namespace TopCat.Sheaf

/-- A morphism of constant sheaves of modules with finitely generated source is, near each point,
the constant morphism given by a homomorphism of modules. -/
theorem exists_constantSheaf_map_app_eq {Λ : Type u} [Ring Λ] {X : TopCat.{u}}
    {M N : ModuleCat.{u} Λ} [Module.Finite Λ M]
    (f : (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj M ⟶
      (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj N) (x : X) :
    ∃ (φ : M ⟶ N) (W : Opens X), x ∈ W ∧ ∀ V ≤ W, f.hom.app (op V) =
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).map φ).hom.app (op V) := by
  let J := Opens.grothendieckTopology X
  -- the values of a constant sheaf are by definition those of the sheafified constant presheaf
  let p (K : ModuleCat.{u} Λ) : (Functor.const (Opens X)ᵒᵖ).obj K ⟶
      ((constantSheaf J (ModuleCat.{u} Λ)).obj K).obj :=
    CategoryTheory.toSheafify J ((Functor.const (Opens X)ᵒᵖ).obj K)
  have (K : ModuleCat.{u} Λ) : CategoryTheory.Presheaf.IsLocallySurjective J (p K) :=
    inferInstanceAs (CategoryTheory.Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J _))
  have (K : ModuleCat.{u} Λ) : CategoryTheory.Presheaf.IsLocallyInjective J (p K) :=
    inferInstanceAs (CategoryTheory.Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J _))
  obtain ⟨R, hR, h⟩ := CategoryTheory.Presheaf.exists_mem_comp_app_eq (J := J) (p M) (p N) f.hom ⊤
  obtain ⟨W, i, hi, hxW⟩ := hR x (Opens.mem_top x)
  obtain ⟨φ, hφ⟩ := h i hi
  refine ⟨φ, W, hxW, fun V hV ↦ CategoryTheory.Sheaf.hom_app_eq_of_comp_app_eq (p M)
    (hφ.trans ?_) (homOfLE hV)⟩
  exact NatTrans.congr_app
    (CategoryTheory.toSheafify_naturality J ((Functor.const (Opens X)ᵒᵖ).map φ)) (op W)

end TopCat.Sheaf
