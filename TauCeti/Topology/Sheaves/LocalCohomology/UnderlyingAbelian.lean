/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.LocalCohomology.Basic
public import TauCeti.Topology.Sheaves.LocalCohomology.Edge
public import TauCeti.Topology.Sheaves.LocalCohomology.Module
public import TauCeti.Topology.Sheaves.SupportedCohomology.UnderlyingAbelian
import TauCeti.Topology.Sheaves.Stalks

/-!
# Local cohomology sheaves of modules and of the underlying abelian sheaf

Let `F` be a sheaf of `R`-modules on a topological space `X` and `S` a closed subset. The
cohomology `H_Sⁿ(W, F)` with supports in `S`, computed with module coefficients, agrees with the
cohomology with supports of the underlying abelian sheaf of `F`, compatibly with restriction
(`CategoryTheory.Sheaf.supportedModuleHPresheafForgetIso`).

Sheafification commutes with forgetting module structures, by Mathlib's
`CategoryTheory.sheafComposeNatIso`. Thus the presheaf comparison induces an isomorphism
`CategoryTheory.Sheaf.supportedModuleHSheafForgetIso` between the underlying abelian sheaf of
`𝓗_Sⁿ(F)` and the local cohomology sheaf of the underlying abelian sheaf of `F`.
The comparison is characterized on supported cohomology classes by its compatibility with
the sheafification unit. It commutes with Yoneda postcomposition, hence with morphisms of
coefficients and connecting morphisms, and agrees in degree zero with the identity on
supported sections.

As a consequence, `𝓗_Sⁿ(F)` vanishes if and only if its abelian-coefficient counterpart does
(`CategoryTheory.Sheaf.isZero_supportedHSheaf_iff_isZero_supportedModuleHSheaf`). This lets
vanishing hypotheses pass between module coefficients and the abelian-group API of
`TauCeti.Topology.Sheaves.LocalCohomology.Basic`.

## References

* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
* M. Kashiwara and P. Schapira, *Sheaves on Manifolds*, §2.6.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Functor

universe u

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R]
  (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) (S : Closeds X)

noncomputable section

/-- Forgetting the scalar structure on local cohomology gives the local cohomology
of the underlying abelian sheaf, in every degree. -/
def supportedModuleHSheafForgetIso (n : ℕ) :
    (sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj
        (F.supportedModuleHSheaf S n) ≅
      ((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).supportedHSheaf
        S n := by
  -- Select the general preservation instance explicitly to keep typeclass search small.
  letI := GrothendieckTopology.instPreservesSheafification (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  exact ((sheafComposeNatIso (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
    (sheafificationAdjunction _ _) (sheafificationAdjunction _ _)).app
      (F.supportedModuleHPresheaf S n)).symm ≪≫
    (presheafToSheaf _ _).mapIso (F.supportedModuleHPresheafForgetIso S n)

/-- The comparison on local cohomology is induced by the comparison on supported
cohomology classes through the canonical sheafification maps. -/
@[reassoc (attr := simp)]
lemma toSheafify_supportedModuleHSheafForgetIso_hom (n : ℕ) :
    whiskerRight (toSheafify (Opens.grothendieckTopology X)
        (F.supportedModuleHPresheaf S n)) (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) ≫
        (F.supportedModuleHSheafForgetIso S n).hom.hom =
      (F.supportedModuleHPresheafForgetIso S n).hom ≫
        toSheafify (Opens.grothendieckTopology X)
          (((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).supportedHPresheaf
            S n) := by
  let := GrothendieckTopology.instPreservesSheafification (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  simp only [supportedModuleHSheafForgetIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, ObjectProperty.FullSubcategory.comp_hom]
  have h := sheafComposeIso_inv_fac (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) (F.supportedModuleHPresheaf S n)
  rw [← Category.assoc]
  exact (congrArg (· ≫ _) h).trans (toSheafify_naturality _ _).symm

/-- The local coefficient comparison commutes with the maps induced by all Yoneda
classes, including morphisms of coefficients and connecting morphisms. -/
@[reassoc]
lemma supportedModuleHSheafForgetIso_hom_postcomp
    {G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)}
    {m n k : ℕ} (α : Abelian.Ext F G n) (h : m + n = k) :
    (sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).map
        ((presheafToSheaf _ _).map (supportedModuleHPresheafPostcomp S α h)) ≫
        (G.supportedModuleHSheafForgetIso S k).hom =
      (F.supportedModuleHSheafForgetIso S m).hom ≫
        (presheafToSheaf _ _).map (supportedHPresheafPostcomp S
          (α.mapExactFunctor
            (sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))) h) := by
  let := GrothendieckTopology.instPreservesSheafification (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  let c := sheafComposeNatIso (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
    (sheafificationAdjunction _ _) (sheafificationAdjunction _ _)
  have hc := c.inv.naturality (supportedModuleHPresheafPostcomp S α h)
  dsimp only [c, Functor.comp_map, whiskeringRight_obj_map] at hc
  simp only [supportedModuleHSheafForgetIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Iso.app_inv]
  rw [← Category.assoc, hc, Category.assoc, ← Functor.map_comp,
    supportedModuleHPresheafForgetIso_hom_postcomp, Functor.map_comp, Category.assoc]

/-- The local coefficient comparison is natural in morphisms of coefficient sheaves. -/
@[reassoc]
lemma supportedModuleHSheafForgetIso_hom_naturality
    {G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} (f : F ⟶ G) (n : ℕ) :
    (sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).map
        ((supportedModuleHSheafFunctor S n).map f) ≫
        (G.supportedModuleHSheafForgetIso S n).hom =
      (F.supportedModuleHSheafForgetIso S n).hom ≫
        (presheafToSheaf _ _).map (supportedHPresheafPostcomp S
          (Abelian.Ext.mk₀ ((sheafCompose _
            (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).map f)) (add_zero n)) := by
  -- Unbundle the composite functor map to rewrite it as Yoneda postcomposition.
  change (sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).map
      ((presheafToSheaf _ _).map ((supportedModuleHPresheafFunctor S n).map f)) ≫ _ = _
  rw [← supportedModuleHPresheafPostcomp_mk₀]
  simpa only [Abelian.Ext.mapExactFunctor_mk₀] using!
    F.supportedModuleHSheafForgetIso_hom_postcomp S (Abelian.Ext.mk₀ f) (add_zero n)

/-- In degree zero the coefficient comparison is the identity on supported sections,
through the canonical degree-zero identifications. -/
@[reassoc (attr := simp)]
lemma supportedModuleHSheafForgetIso_hom_zero :
    (F.supportedModuleHSheafForgetIso S 0).hom ≫
        (supportedHSheafZeroIso
          ((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F) S).hom =
      (sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).map
          (F.supportedModuleHSheafZeroIso S).hom ≫
        (F.supportedSubmoduleSheafForgetIso S).hom := by
  let := GrothendieckTopology.instPreservesSheafification (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  let c := (sheafComposeNatIso (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
    (sheafificationAdjunction _ _) (sheafificationAdjunction _ _)).app
      (F.supportedModuleHPresheaf S 0)
  apply (cancel_epi c.hom).1
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _
    (supportedSectionsSheaf
      ((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F) S).property
  -- Normalize the underlying presheaf map so the sheafification-unit lemma matches.
  change toSheafify _ _ ≫ (sheafifyComposeIso _ _ _).hom ≫ _ =
    toSheafify _ _ ≫ (sheafifyComposeIso _ _ _).hom ≫ _
  rw [← Category.assoc, ← Category.assoc, sheafComposeIso_hom_fac]
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    toSheafify_supportedModuleHSheafForgetIso_hom_assoc,
    toSheafify_supportedHSheafZeroIso_hom]
  -- Unbundle the forgetful sheaf map as whiskering to apply the unit computation.
  change (F.supportedModuleHPresheafForgetIso S 0).hom ≫
      (supportedHPresheafZeroIso
        ((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F) S).hom =
    whiskerRight (toSheafify _ (F.supportedModuleHPresheaf S 0) ≫
      (F.supportedModuleHSheafZeroIso S).hom.hom)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) ≫
      (F.supportedSubmoduleSheafForgetIso S).hom.hom
  rw [toSheafify_supportedModuleHSheafZeroIso_hom]
  ext W x
  apply Subtype.ext
  simp only [NatTrans.comp_app, AddCommGrpCat.comp_apply]
  erw [coe_supportedHPresheafZeroIso_hom_app_apply,
    supportedModuleHPresheafForgetIso_hom_app_apply,
    coe_supportedSubmoduleSheafForgetIso_hom_app_apply]
  -- Unbundle the whiskered map to apply the module-valued degree-zero computation.
  change _ = Subtype.val ((F.supportedModuleHPresheafZeroIso S).hom.app W x)
  erw [coe_supportedModuleHPresheafZeroIso_hom_app_apply]
  exact F.coe_supportedHZeroEquiv_supportedModuleHForgetAddEquiv S W.unop x

/-- The local cohomology sheaf `𝓗_Sⁿ` of the underlying abelian sheaf of `F` vanishes if and only
if the local cohomology sheaf `𝓗_Sⁿ(F)` of `R`-modules does. -/
theorem isZero_supportedHSheaf_iff_isZero_supportedModuleHSheaf {n : ℕ} :
    IsZero (((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).supportedHSheaf
      S n) ↔ IsZero (F.supportedModuleHSheaf S n) := by
  let U := sheafCompose (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  constructor
  · intro h
    have hz := h.of_iso (F.supportedModuleHSheafForgetIso S n)
    apply (IsZero.iff_id_eq_zero _).2
    apply U.map_injective
    simpa only [Functor.map_id, Functor.map_zero] using hz.eq_zero_of_src (𝟙 _)
  · intro h
    exact (U.map_isZero h).of_iso (F.supportedModuleHSheafForgetIso S n).symm

end

section underlyingAbelianEdge

variable {X : TopCat.{u}} {R : Type u} [CommRing R]
  (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) (S : Closeds X) {n : ℕ}

/-- The sheafification-unit square for forgetting scalars, evaluated on a supported class. -/
lemma supportedModuleHSheafForgetIso_hom_app_toSheafify_apply
    (n : ℕ) (W : Opens X) (x : F.supportedModuleH S W n) :
    (F.supportedModuleHSheafForgetIso S n).hom.hom.app (op W)
        ((toSheafify (Opens.grothendieckTopology X) (F.supportedModuleHPresheaf S n)).app
          (op W) x) =
      (toSheafify (Opens.grothendieckTopology X)
        (((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).supportedHPresheaf
          S n)).app (op W) (F.supportedModuleHForgetAddEquiv S W n x) := by
  -- The presheaf objects are bundled modules or groups. Their carriers are the Ext types
  -- used here, and the forgetful image of a map acts on the same elements.
  have unitSquareAtOpen := congrArg (fun f => f.app (op W))
    (F.toSheafify_supportedModuleHSheafForgetIso_hom S n)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at unitSquareAtOpen
  have unitSquareAtClass := congrArg
    (fun f => f (show (F.supportedModuleHPresheaf S n).obj (op W) from x)) unitSquareAtOpen
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply] at unitSquareAtClass
  refine unitSquareAtClass.trans ?_
  exact congrArg (fun y => (toSheafify (Opens.grothendieckTopology X)
    (((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).supportedHPresheaf
      S n)).app (op W) y) (F.supportedModuleHPresheafForgetIso_hom_app_apply S n (op W) x)

/-- The edge comparison commutes with forgetting scalars, both on cohomology classes and on
the sections of the local cohomology sheaf. -/
lemma supportedModuleHSheafForgetIso_hom_app_supportedModuleHSectionsEquiv
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q))
    (W : Opens X) (x : F.supportedModuleH S W n) :
    (F.supportedModuleHSheafForgetIso S n).hom.hom.app (op W)
        (F.supportedModuleHSectionsEquiv S h W x) =
      ((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).supportedHSectionsEquiv
        S (fun q hq ↦ (F.isZero_supportedHSheaf_iff_isZero_supportedModuleHSheaf S).2 (h q hq))
        W (F.supportedModuleHForgetAddEquiv S W n x) := by
  rw [supportedModuleHSectionsEquiv_apply, supportedHSectionsEquiv_apply]
  exact F.supportedModuleHSheafForgetIso_hom_app_toSheafify_apply S n W x

end underlyingAbelianEdge

end CategoryTheory.Sheaf
