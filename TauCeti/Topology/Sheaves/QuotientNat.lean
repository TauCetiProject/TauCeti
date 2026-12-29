/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.RingTheory.Ideal.Maps

import TauCeti.Topology.Sheaves.Stalks

/-!
# The quotient of a presheaf of commutative rings by a natural number

Given a presheaf `F` of commutative rings on a topological space `X` and a natural number `m`, the
rings `F(U) ⧸ (m)` form a presheaf `TopCat.Presheaf.quotientNatPresheaf F m`. Its sheafification is
the quotient sheaf `TopCat.Presheaf.quotientNatSheaf F m`.

Because stalks are filtered colimits and sheafification preserves stalks, the stalk of `F ⧸ m` at
`x` is canonically isomorphic to `F_x ⧸ (m)` (`TopCat.Presheaf.quotientNatPresheafStalkEquiv`). A
morphism `φ : F ⟶ f_* G` along a continuous map `f : X ⟶ Y` induces a morphism of quotient
presheaves and sheaves; when `f` is a homeomorphism and the induced maps
`F_{f(x)} ⧸ (m) → G_x ⧸ (m)` are bijective for every `x`, the sheaf morphism is an isomorphism
(`TopCat.Presheaf.isIso_quotientNatSheafMap_of_isHomeomorph`).

## Main definitions

* `TopCat.Presheaf.quotientNatPresheaf`: the presheaf `U ↦ F(U) ⧸ (m)`.
* `TopCat.Presheaf.toQuotientNatPresheaf`: the projection `F ⟶ quotientNatPresheaf F m`.
* `TopCat.Presheaf.quotientNatPresheafStalkEquiv`: `F_x ⧸ (m) ≃+* (quotientNatPresheaf F m)_x`.
* `TopCat.Presheaf.quotientNatSheaf`: the sheafification of `quotientNatPresheaf F m`.
* `TopCat.Presheaf.toQuotientNatSheaf`: the projection `F ⟶ (quotientNatSheaf F m).obj`.
* `TopCat.Presheaf.quotientNatPresheafMap` and `TopCat.Presheaf.quotientNatSheafMap`: functoriality
  along `φ : F ⟶ f_* G`.

## Main results

* `TopCat.Presheaf.stalkFunctor_map_toQuotientNatPresheaf_surjective`: the projection is surjective
  on stalks.
* `TopCat.Presheaf.ker_stalkFunctor_map_toQuotientNatPresheaf`: its kernel on the stalk at `x` is
  `(m)`.
* `TopCat.Presheaf.isIso_quotientNatSheafMap_of_isHomeomorph`: stalkwise isomorphism criterion for
  `quotientNatSheafMap` along a homeomorphism.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TopCat.Presheaf

variable {X Y : TopCat.{u}}

/-- The presheaf of quotient rings `U ↦ F(U) ⧸ (m)`. Exposed so consumers can work directly with
the quotient ring carrier, matching `SheafOfModules.Submodule.quotientPresheaf`. -/
@[expose] noncomputable def quotientNatPresheaf (F : X.Presheaf CommRingCat.{u}) (m : ℕ) :
    X.Presheaf CommRingCat.{u} where
  obj U := CommRingCat.of (F.obj U ⧸ Ideal.span {(m : F.obj U)})
  map i := CommRingCat.ofHom
    (Ideal.quotientMap (Ideal.span {(m : F.obj _)}) (F.map i).hom Ideal.span_natCast_le_comap)
  map_id U := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    -- `map_id` produces the `ofHom` evaluation of `quotientMap`; unfold it to `mk (F.map (𝟙 U) x)`.
    exact congrArg (Ideal.Quotient.mk _) (by simp)
  map_comp i j := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    -- `map_comp` produces the `ofHom` evaluation of `quotientMap`; unfold it to `mk (F.map _ x)`.
    exact congrArg (Ideal.Quotient.mk _) (by simp)

/-- The projection `F ⟶ quotientNatPresheaf F m`, given sectionwise by the quotient map. -/
noncomputable def toQuotientNatPresheaf (F : X.Presheaf CommRingCat.{u}) (m : ℕ) :
    F ⟶ quotientNatPresheaf F m where
  app U := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(m : F.obj U)}))
  naturality _ _ _ := by
    ext x
    rfl

/-- On each open, `toQuotientNatPresheaf` is the quotient map modulo `(m)`. -/
@[simp]
theorem toQuotientNatPresheaf_app_apply (F : X.Presheaf CommRingCat.{u}) (m : ℕ)
    (U : (Opens X)ᵒᵖ) (s : F.obj U) :
    (toQuotientNatPresheaf F m).app U s = Ideal.Quotient.mk (Ideal.span {(m : F.obj U)}) s :=
  (rfl)

/-- The projection `F ⟶ quotientNatPresheaf F m` is surjective on every stalk. -/
theorem stalkFunctor_map_toQuotientNatPresheaf_surjective
    (F : X.Presheaf CommRingCat.{u}) (m : ℕ) (x : X) :
    Function.Surjective ((stalkFunctor CommRingCat.{u} x).map (toQuotientNatPresheaf F m)) := by
  intro t
  obtain ⟨U, hx, q, rfl⟩ := (quotientNatPresheaf F m).exists_germ_eq t
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨F.germ U x hx s, ?_⟩
  exact stalkFunctor_map_germ_apply U x hx (toQuotientNatPresheaf F m) s

/-- The kernel on the stalk at `x` of `F ⟶ quotientNatPresheaf F m` is the principal ideal `(m)`. -/
theorem ker_stalkFunctor_map_toQuotientNatPresheaf
    (F : X.Presheaf CommRingCat.{u}) (m : ℕ) (x : X) :
    RingHom.ker ((stalkFunctor CommRingCat.{u} x).map (toQuotientNatPresheaf F m)).hom =
      Ideal.span {(m : F.stalk x)} := by
  refine le_antisymm (fun t ht ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · obtain ⟨U, hx, s, rfl⟩ := F.exists_germ_eq t
    have h0 : (quotientNatPresheaf F m).germ U x hx ((toQuotientNatPresheaf F m).app (op U) s) =
        (quotientNatPresheaf F m).germ U x hx 0 := by
      rw [map_zero, ← stalkFunctor_map_germ_apply U x hx (toQuotientNatPresheaf F m) s]
      exact ht
    obtain ⟨V, hxV, iU, iV, hEq⟩ := (quotientNatPresheaf F m).germ_eq x hx hx _ 0 h0
    rw [Subsingleton.elim iV iU, map_zero] at hEq
    have hmem : F.map iU.op s ∈ Ideal.span {(m : F.obj (op V))} := by
      have h' : (toQuotientNatPresheaf F m).app (op V) (F.map iU.op s) = 0 := by
        simpa only [NatTrans.naturality_apply] using hEq
      exact Ideal.Quotient.eq_zero_iff_mem.mp h'
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    refine Ideal.mem_span_singleton'.mpr ⟨F.germ V x hxV r, ?_⟩
    calc
      F.germ V x hxV r * (m : F.stalk x)
          = F.germ V x hxV (r * (m : F.obj (op V))) := by rw [map_mul, map_natCast]
      _ = F.germ V x hxV (F.map iU.op s) := by rw [hr]
      _ = F.germ U x hx s := F.germ_res_apply iU x hxV s
  · rw [SetLike.mem_coe, RingHom.mem_ker, ← map_natCast (F.germ ⊤ x (Opens.mem_top x)).hom]
    have h := stalkFunctor_map_germ_apply ⊤ x (Opens.mem_top x) (toQuotientNatPresheaf F m)
      (m : F.obj (op ⊤))
    -- Match the `RingHom` coercion in `h` with the `CommRingCat` stalk map application.
    change ((stalkFunctor CommRingCat.{u} x).map (toQuotientNatPresheaf F m))
        (F.germ ⊤ x (Opens.mem_top x) (m : F.obj (op ⊤))) = 0
    rw [h, toQuotientNatPresheaf_app_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
    exact map_zero _

/-- The canonical isomorphism `F_x ⧸ (m) ≃+* (quotientNatPresheaf F m)_x` on stalks. -/
noncomputable def quotientNatPresheafStalkEquiv
    (F : X.Presheaf CommRingCat.{u}) (m : ℕ) (x : X) :
    F.stalk x ⧸ Ideal.span {(m : F.stalk x)} ≃+* (quotientNatPresheaf F m).stalk x :=
  (Ideal.quotEquivOfEq (ker_stalkFunctor_map_toQuotientNatPresheaf F m x).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (stalkFunctor_map_toQuotientNatPresheaf_surjective F m x))

/-- `quotientNatPresheafStalkEquiv` sends the class of a stalk element to its image under the stalk
map of `toQuotientNatPresheaf`. -/
@[simp]
theorem quotientNatPresheafStalkEquiv_mk
    (F : X.Presheaf CommRingCat.{u}) (m : ℕ) (x : X) (t : F.stalk x) :
    quotientNatPresheafStalkEquiv F m x (Ideal.Quotient.mk _ t) =
      (stalkFunctor CommRingCat.{u} x).map (toQuotientNatPresheaf F m) t :=
  (rfl)

/-- The quotient sheaf `F ⧸ m`, defined as the sheafification of `U ↦ F(U) ⧸ (m)`. -/
noncomputable abbrev quotientNatSheaf (F : X.Presheaf CommRingCat.{u}) (m : ℕ) :
    TopCat.Sheaf CommRingCat.{u} X :=
  (presheafToSheaf (Opens.grothendieckTopology X) CommRingCat.{u}).obj (quotientNatPresheaf F m)

/-- The canonical morphism `F ⟶ (quotientNatSheaf F m).obj`. -/
noncomputable def toQuotientNatSheaf (F : X.Presheaf CommRingCat.{u}) (m : ℕ) :
    F ⟶ (quotientNatSheaf F m).obj :=
  toQuotientNatPresheaf F m ≫
    CategoryTheory.toSheafify (Opens.grothendieckTopology X) (quotientNatPresheaf F m)

/-- `toQuotientNatSheaf` factors through the quotient presheaf and sheafification. -/
theorem toQuotientNatSheaf_def (F : X.Presheaf CommRingCat.{u}) (m : ℕ) :
    toQuotientNatSheaf F m =
      toQuotientNatPresheaf F m ≫
        CategoryTheory.toSheafify (Opens.grothendieckTopology X) (quotientNatPresheaf F m) :=
  (rfl)

/-- The morphism of quotient presheaves induced by `φ : F ⟶ f_* G`. -/
noncomputable def quotientNatPresheafMap {F : Y.Presheaf CommRingCat.{u}}
    {G : X.Presheaf CommRingCat.{u}} (f : X ⟶ Y)
    (φ : F ⟶ (pushforward CommRingCat.{u} f).obj G) (m : ℕ) :
    quotientNatPresheaf F m ⟶ (pushforward CommRingCat.{u} f).obj (quotientNatPresheaf G m) where
  app U := CommRingCat.ofHom
    (Ideal.quotientMap (Ideal.span {(m : G.obj (op ((Opens.map f).obj U.unop)))}) (φ.app U).hom
      Ideal.span_natCast_le_comap)
  naturality _ _ i := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (φ.naturality_apply i x)

/-- `quotientNatPresheafMap` commutes with the quotient projections. -/
@[reassoc (attr := simp)]
theorem toQuotientNatPresheaf_comp_quotientNatPresheafMap
    {F : Y.Presheaf CommRingCat.{u}} {G : X.Presheaf CommRingCat.{u}} (f : X ⟶ Y)
    (φ : F ⟶ (pushforward CommRingCat.{u} f).obj G) (m : ℕ) :
    toQuotientNatPresheaf F m ≫ quotientNatPresheafMap f φ m =
      φ ≫ (pushforward CommRingCat.{u} f).map (toQuotientNatPresheaf G m) := by
  ext U x
  rfl

/-- The morphism of quotient sheaves `F ⧸ m ⟶ f_* (G ⧸ m)` induced by `φ : F ⟶ f_* G`. -/
noncomputable def quotientNatSheafMap {F : Y.Presheaf CommRingCat.{u}}
    {G : X.Presheaf CommRingCat.{u}} (f : X ⟶ Y)
    (φ : F ⟶ (pushforward CommRingCat.{u} f).obj G) (m : ℕ) :
    quotientNatSheaf F m ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} f).obj (quotientNatSheaf G m) :=
  ⟨CategoryTheory.sheafifyLift (Opens.grothendieckTopology Y)
    (quotientNatPresheafMap f φ m ≫
      (pushforward CommRingCat.{u} f).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (quotientNatPresheaf G m)))
    ((TopCat.Sheaf.pushforward CommRingCat.{u} f).obj (quotientNatSheaf G m)).property⟩

/-- `quotientNatSheafMap` commutes with the sheafification units. -/
@[reassoc (attr := simp)]
theorem toSheafify_comp_quotientNatSheafMap_hom
    {F : Y.Presheaf CommRingCat.{u}} {G : X.Presheaf CommRingCat.{u}} (f : X ⟶ Y)
    (φ : F ⟶ (pushforward CommRingCat.{u} f).obj G) (m : ℕ) :
    CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (quotientNatPresheaf F m) ≫
        (quotientNatSheafMap f φ m).hom =
      quotientNatPresheafMap f φ m ≫
        (pushforward CommRingCat.{u} f).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (quotientNatPresheaf G m)) :=
  CategoryTheory.toSheafify_sheafifyLift _ _ _

/-- `quotientNatSheafMap` commutes with the projections `toQuotientNatSheaf`. -/
@[reassoc (attr := simp)]
theorem toQuotientNatSheaf_comp_quotientNatSheafMap_hom
    {F : Y.Presheaf CommRingCat.{u}} {G : X.Presheaf CommRingCat.{u}} (f : X ⟶ Y)
    (φ : F ⟶ (pushforward CommRingCat.{u} f).obj G) (m : ℕ) :
    toQuotientNatSheaf F m ≫ (quotientNatSheafMap f φ m).hom =
      φ ≫ (pushforward CommRingCat.{u} f).map (toQuotientNatSheaf G m) := by
  have h := toQuotientNatPresheaf_comp_quotientNatPresheafMap f φ m
  rw [toQuotientNatSheaf_def, toQuotientNatSheaf_def, Category.assoc,
    toSheafify_comp_quotientNatSheafMap_hom, Functor.map_comp]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans (Category.assoc _ _ _)

private theorem stalk_quotientNatPresheafMap_eq
    {F : Y.Presheaf CommRingCat.{u}} {G : X.Presheaf CommRingCat.{u}} (f : X ⟶ Y)
    (φ : F ⟶ (pushforward CommRingCat.{u} f).obj G) (m : ℕ) (x : X)
    (q : F.stalk (f x) ⧸ Ideal.span {(m : F.stalk (f x))}) :
    ((stalkFunctor CommRingCat.{u} (f x)).map (quotientNatPresheafMap f φ m) ≫
        (quotientNatPresheaf G m).stalkPushforward CommRingCat.{u} f x)
      (quotientNatPresheafStalkEquiv F m (f x) q) =
      quotientNatPresheafStalkEquiv G m x
        (Ideal.quotientMap (Ideal.span {(m : G.stalk x)})
          ((stalkFunctor CommRingCat.{u} (f x)).map φ ≫
            G.stalkPushforward CommRingCat.{u} f x).hom
          Ideal.span_natCast_le_comap q) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [quotientNatPresheafStalkEquiv_mk]
  -- Unfold `quotientNatPresheafStalkEquiv` and `Ideal.quotientMap` on `mk a` on the right.
  change _ = (stalkFunctor CommRingCat.{u} x).map (toQuotientNatPresheaf G m)
    (((stalkFunctor CommRingCat.{u} (f x)).map φ ≫ G.stalkPushforward CommRingCat.{u} f x) a)
  have h1 := congrArg (fun α ↦ (stalkFunctor CommRingCat.{u} (f x)).map α ≫
      (quotientNatPresheaf G m).stalkPushforward CommRingCat.{u} f x)
    (toQuotientNatPresheaf_comp_quotientNatPresheafMap f φ m)
  simp only [Functor.map_comp, Category.assoc] at h1
  rw [stalkPushforward_naturality f (toQuotientNatPresheaf G m) x] at h1
  simpa only [CommRingCat.comp_apply] using ConcreteCategory.congr_hom h1 a

private theorem isIso_stalkFunctor_map_quotientNatPresheafMap
    {F : Y.Presheaf CommRingCat.{u}} {G : X.Presheaf CommRingCat.{u}}
    (f : X ⟶ Y) (φ : F ⟶ (pushforward CommRingCat.{u} f).obj G) (m : ℕ) (x : X)
    (hstalk : Function.Bijective
      (Ideal.quotientMap (Ideal.span {(m : G.stalk x)})
        ((stalkFunctor CommRingCat.{u} (f x)).map φ ≫
          G.stalkPushforward CommRingCat.{u} f x).hom
        Ideal.span_natCast_le_comap)) :
    IsIso ((stalkFunctor CommRingCat.{u} (f x)).map (quotientNatPresheafMap f φ m) ≫
      stalkPushforward CommRingCat.{u} f (quotientNatPresheaf G m) x) := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  have hcomp : ((stalkFunctor CommRingCat.{u} (f x)).map (quotientNatPresheafMap f φ m) ≫
      stalkPushforward CommRingCat.{u} f (quotientNatPresheaf G m) x) ∘
      quotientNatPresheafStalkEquiv F m (f x) =
      quotientNatPresheafStalkEquiv G m x ∘
      Ideal.quotientMap (Ideal.span {(m : G.stalk x)})
        ((stalkFunctor CommRingCat.{u} (f x)).map φ ≫
          G.stalkPushforward CommRingCat.{u} f x).hom
        Ideal.span_natCast_le_comap :=
    funext (stalk_quotientNatPresheafMap_eq f φ m x)
  have hbij : Function.Bijective
      (((stalkFunctor CommRingCat.{u} (f x)).map (quotientNatPresheafMap f φ m) ≫
        stalkPushforward CommRingCat.{u} f (quotientNatPresheaf G m) x) ∘
        quotientNatPresheafStalkEquiv F m (f x)) := by
    rw [hcomp]
    exact (quotientNatPresheafStalkEquiv G m x).bijective.comp hstalk
  exact (Function.Bijective.of_comp_iff _
    (quotientNatPresheafStalkEquiv F m (f x)).bijective).mp hbij

/-- **Stalkwise isomorphism criterion for `F ⧸ m ⟶ f_* (G ⧸ m)`.** If `f : X ⟶ Y` is a
homeomorphism and the stalk maps `F_{f(x)} ⧸ (m) → G_x ⧸ (m)` induced by `φ : F ⟶ f_* G` are
bijective for every `x : X`, then `quotientNatSheafMap f φ m` is an isomorphism of sheaves. -/
theorem isIso_quotientNatSheafMap_of_isHomeomorph
    {F : Y.Presheaf CommRingCat.{u}} {G : X.Presheaf CommRingCat.{u}}
    {f : X ⟶ Y} (hf : IsHomeomorph f)
    (φ : F ⟶ (pushforward CommRingCat.{u} f).obj G) (m : ℕ)
    (hstalk : ∀ x : X, Function.Bijective
      (Ideal.quotientMap (Ideal.span {(m : G.stalk x)})
        ((stalkFunctor CommRingCat.{u} (f x)).map φ ≫
          G.stalkPushforward CommRingCat.{u} f x).hom
        Ideal.span_natCast_le_comap)) :
    IsIso (quotientNatSheafMap f φ m) := by
  have (y : Y) : IsIso ((stalkFunctor CommRingCat.{u} y).map (quotientNatSheafMap f φ m).hom) := by
    obtain ⟨x, rfl⟩ := hf.surjective y
    have hηY : IsIso ((stalkFunctor CommRingCat.{u} (f x)).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (quotientNatPresheaf F m))) :=
      isIso_stalkFunctor_map_toSheafify (f x) (quotientNatPresheaf F m)
    have hηX : IsIso ((stalkFunctor CommRingCat.{u} x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (quotientNatPresheaf G m))) :=
      isIso_stalkFunctor_map_toSheafify x (quotientNatPresheaf G m)
    have hspQ : IsIso (stalkPushforward CommRingCat.{u} f (quotientNatSheaf G m).obj x) :=
      stalkPushforward.stalkPushforward_iso_of_isInducing CommRingCat.{u} hf.isInducing _ x
    have hP := isIso_stalkFunctor_map_quotientNatPresheafMap f φ m x (hstalk x)
    have hsq : (stalkFunctor CommRingCat.{u} (f x)).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (quotientNatPresheaf F m)) ≫
        (stalkFunctor CommRingCat.{u} (f x)).map (quotientNatSheafMap f φ m).hom ≫
        stalkPushforward CommRingCat.{u} f (quotientNatSheaf G m).obj x =
        ((stalkFunctor CommRingCat.{u} (f x)).map (quotientNatPresheafMap f φ m) ≫
          stalkPushforward CommRingCat.{u} f (quotientNatPresheaf G m) x) ≫
        (stalkFunctor CommRingCat.{u} x).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (quotientNatPresheaf G m)) := by
      have h := congrArg (fun α ↦ (stalkFunctor CommRingCat.{u} (f x)).map α ≫
          stalkPushforward CommRingCat.{u} f (quotientNatSheaf G m).obj x)
        (toSheafify_comp_quotientNatSheafMap_hom f φ m)
      have hL := congrArg (· ≫ stalkPushforward CommRingCat.{u} f (quotientNatSheaf G m).obj x)
        ((stalkFunctor CommRingCat.{u} (f x)).map_comp
          (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (quotientNatPresheaf F m))
          (quotientNatSheafMap f φ m).hom)
      rw [Functor.map_comp, Category.assoc,
        stalkPushforward_naturality f
          (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (quotientNatPresheaf G m)) x]
        at h
      exact (Category.assoc _ _ _).symm.trans (hL.symm.trans (h.trans (Category.assoc _ _ _).symm))
    have hR : IsIso ((stalkFunctor CommRingCat.{u} (f x)).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (quotientNatPresheaf F m)) ≫
        (stalkFunctor CommRingCat.{u} (f x)).map (quotientNatSheafMap f φ m).hom ≫
        stalkPushforward CommRingCat.{u} f (quotientNatSheaf G m).obj x) := by
      rw [hsq]
      exact IsIso.comp_isIso
    have hM : IsIso ((stalkFunctor CommRingCat.{u} (f x)).map (quotientNatSheafMap f φ m).hom ≫
        stalkPushforward CommRingCat.{u} f (quotientNatSheaf G m).obj x) :=
      IsIso.of_isIso_comp_left
        ((stalkFunctor CommRingCat.{u} (f x)).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (quotientNatPresheaf F m))) _
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hspQ hM
  exact isIso_of_stalkFunctor_map_iso (quotientNatSheafMap f φ m)

end TopCat.Presheaf
