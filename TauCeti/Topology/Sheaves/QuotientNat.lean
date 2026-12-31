/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.CategoryTheory.Sites.CommRingCat.Quotient
public import TauCeti.RingTheory.Ideal.Maps

import Mathlib.Topology.Sheaves.LocallySurjective
import TauCeti.RingTheory.Ideal.Quotient.EquivOfEqKer
import TauCeti.Topology.Sheaves.Stalks
import TauCeti.Topology.Sheaves.Stalks.Support

/-!
# The quotient of a presheaf of commutative rings by a natural number

Given a presheaf `F` of commutative rings on a topological space `X` and a natural number `m`, the
rings `F(U) ⧸ (m)` form a presheaf `TopCat.Presheaf.quotientNatPresheaf F m`. Its sheafification is
the quotient sheaf `TopCat.Presheaf.quotientNatSheaf F m`.

Because stalks are filtered colimits, the stalk of the quotient presheaf
`TopCat.Presheaf.quotientNatPresheaf F m` at `x` is canonically isomorphic to `F_x ⧸ (m)`
(`TopCat.Presheaf.quotientNatPresheafStalkEquiv`); sheafification preserves stalks via
`TopCat.Presheaf.isIso_stalkFunctor_map_toSheafify`. A morphism `φ : F ⟶ f_* G` along a continuous
map `f : X ⟶ Y` induces a morphism of quotient presheaves and sheaves; when `f` is a surjective
inducing map and the induced maps `F_{f(x)} ⧸ (m) → G_x ⧸ (m)` are bijective for every `x`, the
sheaf morphism is an isomorphism
(`TopCat.Presheaf.isIso_quotientNatSheafMap_of_isInducing_of_surjective`).

## Main definitions

* `TopCat.Presheaf.quotientNatPresheaf`: the presheaf `U ↦ F(U) ⧸ (m)`.
* `TopCat.Presheaf.toQuotientNatPresheaf`: the projection `F ⟶ quotientNatPresheaf F m`.
* `TopCat.Presheaf.quotientNatPresheafLift`: universal property of `quotientNatPresheaf`.
* `TopCat.Presheaf.quotientNatPresheafStalkEquiv`: `F_x ⧸ (m) ≃+* (quotientNatPresheaf F m)_x`.
* `TopCat.Presheaf.quotientNatSheaf`: the sheafification of `quotientNatPresheaf F m`.
* `TopCat.Presheaf.toQuotientNatSheaf`: the projection `F ⟶ (quotientNatSheaf F m).obj`.
* `TopCat.Presheaf.quotientNatSheafLift`: universal property of `quotientNatSheaf`.
* `TopCat.Presheaf.quotientNatSheafFactor`: reduction `F ⧸ m ⟶ F ⧸ d` for `d ∣ m`.
* `TopCat.Presheaf.quotientNatPresheafMap` and `TopCat.Presheaf.quotientNatSheafMap`: functoriality
  along `φ : F ⟶ f_* G`.

## Main results

* `TopCat.Presheaf.stalkFunctor_map_toQuotientNatPresheaf_surjective`: the projection is surjective
  on stalks.
* `TopCat.Presheaf.ker_stalkFunctor_map_toQuotientNatPresheaf`: its kernel on the stalk at `x` is
  `(m)`.
* `TopCat.Presheaf.natCast_quotientNatSheaf_obj_eq_zero`: `m` vanishes in every section ring of
  `quotientNatSheaf F m`.
* `TopCat.Presheaf.quotientNatPresheaf_hom_ext` and `TopCat.Presheaf.quotientNatSheaf_hom_ext`:
  uniqueness of morphisms out of `quotientNatPresheaf` and `quotientNatSheaf`.
* `TopCat.Presheaf.toQuotientNatSheaf_comp_quotientNatSheafFactor_hom`,
  `TopCat.Presheaf.quotientNatSheafFactor_refl`, and
  `TopCat.Presheaf.quotientNatSheafFactor_comp`: projection compatibility and functoriality of
  `quotientNatSheafFactor`.
* `TopCat.Presheaf.quotientNatPresheafMap_id`, `TopCat.Presheaf.quotientNatPresheafMap_comp`,
  `TopCat.Presheaf.quotientNatSheafMap_id`, `TopCat.Presheaf.quotientNatSheafMap_comp`, and
  `TopCat.Presheaf.quotientNatSheafFactor_comp_quotientNatSheafMap`: functoriality and reduction
  naturality of `quotientNatPresheafMap` and `quotientNatSheafMap`.
* `TopCat.Presheaf.quotientNatPresheafStalkEquiv_naturality`: naturality of
  `quotientNatPresheafStalkEquiv` with respect to `quotientNatPresheafMap`.
* `TopCat.Presheaf.isIso_quotientNatSheafMap_of_isInducing_of_surjective`: stalkwise isomorphism
  criterion for `quotientNatSheafMap` along a surjective inducing map.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TopCat.Presheaf

variable {X Y : TopCat.{u}}

/-- The presheaf of quotient rings `U ↦ F(U) ⧸ (m)`. Exposed so consumers can work directly with
the quotient ring carrier, matching `SheafOfModules.Submodule.quotientPresheaf`. -/
noncomputable abbrev quotientNatPresheaf (F : X.Presheaf CommRingCat.{u}) (m : ℕ) :
    X.Presheaf CommRingCat.{u} :=
  TauCeti.CategoryTheory.Presheaf.quotientPresheaf F (fun U ↦ Ideal.span {(m : F.obj U)})
    (fun _ ↦ Ideal.span_natCast_le_comap)

/-- The projection `F ⟶ quotientNatPresheaf F m`, given sectionwise by the quotient map. -/
noncomputable def toQuotientNatPresheaf (F : X.Presheaf CommRingCat.{u}) (m : ℕ) :
    F ⟶ quotientNatPresheaf F m :=
  TauCeti.CategoryTheory.Presheaf.toQuotientPresheaf F (fun U ↦ Ideal.span {(m : F.obj U)})
    (fun _ ↦ Ideal.span_natCast_le_comap)

/-- On each open, `toQuotientNatPresheaf` is the quotient map modulo `(m)`. -/
@[simp]
theorem toQuotientNatPresheaf_app_apply (F : X.Presheaf CommRingCat.{u}) (m : ℕ)
    (U : (Opens X)ᵒᵖ) (s : F.obj U) :
    (toQuotientNatPresheaf F m).app U s = Ideal.Quotient.mk (Ideal.span {(m : F.obj U)}) s :=
  TauCeti.CategoryTheory.Presheaf.toQuotientPresheaf_app_apply F
    (fun U ↦ Ideal.span {(m : F.obj U)}) (fun _ ↦ Ideal.span_natCast_le_comap) U s

/-- The projection `F ⟶ quotientNatPresheaf F m` is surjective on every stalk. -/
theorem stalkFunctor_map_toQuotientNatPresheaf_surjective
    (F : X.Presheaf CommRingCat.{u}) (m : ℕ) (x : X) :
    Function.Surjective ((stalkFunctor CommRingCat.{u} x).map (toQuotientNatPresheaf F m)) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
    (CategoryTheory.Presheaf.isLocallySurjective_of_surjective _ _
      (TauCeti.CategoryTheory.Presheaf.toQuotientPresheaf_app_surjective F
        (fun U ↦ Ideal.span {(m : F.obj U)}) (fun _ ↦ Ideal.span_natCast_le_comap))) x

/-- The kernel on the stalk at `x` of `F ⟶ quotientNatPresheaf F m` is the principal ideal `(m)`. -/
theorem ker_stalkFunctor_map_toQuotientNatPresheaf
    (F : X.Presheaf CommRingCat.{u}) (m : ℕ) (x : X) :
    RingHom.ker ((stalkFunctor CommRingCat.{u} x).map (toQuotientNatPresheaf F m)).hom =
      Ideal.span {(m : F.stalk x)} := by
  refine le_antisymm (fun t ht ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · obtain ⟨U, hx, s, rfl⟩ := F.exists_germ_eq t
    have h0 : (quotientNatPresheaf F m).germ U x hx ((toQuotientNatPresheaf F m).app (op U) s) =
        0 := by
      rwa [← stalkFunctor_map_germ_apply]
    obtain ⟨V, i, hxV, hV⟩ := (TopCat.Presheaf.germ_eq_zero_iff _ hx).mp h0
    rw [toQuotientNatPresheaf_app_apply,
      TauCeti.CategoryTheory.Presheaf.quotientPresheaf_map_mk F
        (fun U ↦ Ideal.span {(m : F.obj U)}) (fun _ ↦ Ideal.span_natCast_le_comap)] at hV
    rw [← F.germ_res_apply i x hxV s]
    exact Ideal.span_natCast_le_comap (f := (F.germ V x hxV).hom)
      (Ideal.Quotient.eq_zero_iff_mem.mp hV)
  · rw [SetLike.mem_coe, RingHom.mem_ker, ← map_natCast (F.germ ⊤ x (Opens.mem_top x)).hom]
    have h := stalkFunctor_map_germ_apply ⊤ x (Opens.mem_top x) (toQuotientNatPresheaf F m)
      (m : F.obj (op ⊤))
    -- Match the `RingHom` coercion in `h` with the `CommRingCat` stalk map application.
    change ((stalkFunctor CommRingCat.{u} x).map (toQuotientNatPresheaf F m))
        (F.germ ⊤ x (Opens.mem_top x) (m : F.obj (op ⊤))) = 0
    rw [h, toQuotientNatPresheaf_app_apply, Ideal.Quotient.mk_singleton_self]
    exact map_zero _

/-- The canonical isomorphism `F_x ⧸ (m) ≃+* (quotientNatPresheaf F m)_x` on stalks. -/
noncomputable def quotientNatPresheafStalkEquiv
    (F : X.Presheaf CommRingCat.{u}) (m : ℕ) (x : X) :
    F.stalk x ⧸ Ideal.span {(m : F.stalk x)} ≃+* (quotientNatPresheaf F m).stalk x :=
  RingHom.quotientEquivOfEqKer
    (f := ((stalkFunctor CommRingCat.{u} x).map (toQuotientNatPresheaf F m)).hom)
    (stalkFunctor_map_toQuotientNatPresheaf_surjective F m x)
    (ker_stalkFunctor_map_toQuotientNatPresheaf F m x).symm

/-- `quotientNatPresheafStalkEquiv` sends the class of a stalk element to its image under the stalk
map of `toQuotientNatPresheaf`. -/
@[simp]
theorem quotientNatPresheafStalkEquiv_mk
    (F : X.Presheaf CommRingCat.{u}) (m : ℕ) (x : X) (t : F.stalk x) :
    quotientNatPresheafStalkEquiv F m x (Ideal.Quotient.mk _ t) =
      (stalkFunctor CommRingCat.{u} x).map (toQuotientNatPresheaf F m) t :=
  RingHom.quotientEquivOfEqKer_mk _ _ t

/-- Universal property of `quotientNatPresheaf`: a morphism `ψ : F ⟶ G` killing `m` on every open
factors through `toQuotientNatPresheaf F m`. -/
noncomputable def quotientNatPresheafLift
    {F G : X.Presheaf CommRingCat.{u}} {m : ℕ} (ψ : F ⟶ G)
    (hψ : ∀ U, ψ.app U (m : F.obj U) = 0) :
    quotientNatPresheaf F m ⟶ G :=
  TauCeti.CategoryTheory.Presheaf.quotientPresheafLift F (fun U ↦ Ideal.span {(m : F.obj U)})
    (fun _ ↦ Ideal.span_natCast_le_comap) ψ
    (fun U ↦ (Ideal.span_singleton_le_iff_mem (RingHom.ker (ψ.app U).hom)).mpr (hψ U))

/-- On each open, `quotientNatPresheafLift` sends the class of `s` to `ψ.app U s`. -/
@[simp]
theorem quotientNatPresheafLift_app_mk
    {F G : X.Presheaf CommRingCat.{u}} {m : ℕ} (ψ : F ⟶ G)
    (hψ : ∀ U, ψ.app U (m : F.obj U) = 0) (U : (Opens X)ᵒᵖ) (s : F.obj U) :
    (quotientNatPresheafLift ψ hψ).app U (Ideal.Quotient.mk (Ideal.span {(m : F.obj U)}) s) =
      ψ.app U s :=
  TauCeti.CategoryTheory.Presheaf.quotientPresheafLift_app_mk F
    (fun U ↦ Ideal.span {(m : F.obj U)}) (fun _ ↦ Ideal.span_natCast_le_comap) ψ
    (fun U ↦ (Ideal.span_singleton_le_iff_mem (RingHom.ker (ψ.app U).hom)).mpr (hψ U)) U s

/-- `quotientNatPresheafLift` factors the given morphism through `toQuotientNatPresheaf`. -/
@[reassoc (attr := simp)]
theorem toQuotientNatPresheaf_comp_quotientNatPresheafLift
    {F G : X.Presheaf CommRingCat.{u}} {m : ℕ} (ψ : F ⟶ G)
    (hψ : ∀ U, ψ.app U (m : F.obj U) = 0) :
    toQuotientNatPresheaf F m ≫ quotientNatPresheafLift ψ hψ = ψ :=
  TauCeti.CategoryTheory.Presheaf.toQuotientPresheaf_comp_quotientPresheafLift F
    (fun U ↦ Ideal.span {(m : F.obj U)}) (fun _ ↦ Ideal.span_natCast_le_comap) ψ
    (fun U ↦ (Ideal.span_singleton_le_iff_mem (RingHom.ker (ψ.app U).hom)).mpr (hψ U))

/-- Morphisms out of `quotientNatPresheaf F m` are determined by precomposition with
`toQuotientNatPresheaf F m`. -/
theorem quotientNatPresheaf_hom_ext
    {F G : X.Presheaf CommRingCat.{u}} {m : ℕ}
    {α β : quotientNatPresheaf F m ⟶ G}
    (h : toQuotientNatPresheaf F m ≫ α = toQuotientNatPresheaf F m ≫ β) :
    α = β :=
  TauCeti.CategoryTheory.Presheaf.quotientPresheaf_hom_ext F
    (fun U ↦ Ideal.span {(m : F.obj U)}) (fun _ ↦ Ideal.span_natCast_le_comap) h

/-- The quotient sheaf `F ⧸ m`, defined as the sheafification of `U ↦ F(U) ⧸ (m)`. -/
noncomputable abbrev quotientNatSheaf (F : X.Presheaf CommRingCat.{u}) (m : ℕ) :
    TopCat.Sheaf CommRingCat.{u} X :=
  TauCeti.CategoryTheory.Presheaf.quotientSheaf F (fun U ↦ Ideal.span {(m : F.obj U)})
    (fun _ ↦ Ideal.span_natCast_le_comap) (Opens.grothendieckTopology X)

/-- The canonical morphism `F ⟶ (quotientNatSheaf F m).obj`. -/
noncomputable def toQuotientNatSheaf (F : X.Presheaf CommRingCat.{u}) (m : ℕ) :
    F ⟶ (quotientNatSheaf F m).obj :=
  TauCeti.CategoryTheory.Presheaf.toQuotientSheaf F (fun U ↦ Ideal.span {(m : F.obj U)})
    (fun _ ↦ Ideal.span_natCast_le_comap) (Opens.grothendieckTopology X)

/-- `toQuotientNatSheaf` factors through the quotient presheaf and sheafification. -/
theorem toQuotientNatSheaf_def (F : X.Presheaf CommRingCat.{u}) (m : ℕ) :
    toQuotientNatSheaf F m =
      toQuotientNatPresheaf F m ≫
        CategoryTheory.toSheafify (Opens.grothendieckTopology X) (quotientNatPresheaf F m) :=
  TauCeti.CategoryTheory.Presheaf.toQuotientSheaf_def F
    (fun U ↦ Ideal.span {(m : F.obj U)}) (fun _ ↦ Ideal.span_natCast_le_comap)
    (Opens.grothendieckTopology X)

/-- In every section ring of `quotientNatSheaf F m`, the natural number `m` is zero. -/
@[simp]
theorem natCast_quotientNatSheaf_obj_eq_zero (F : X.Presheaf CommRingCat.{u}) (m : ℕ)
    (U : (Opens X)ᵒᵖ) :
    (m : (quotientNatSheaf F m).obj.obj U) = 0 := by
  rw [← map_natCast ((toQuotientNatSheaf F m).app U).hom]
  exact TauCeti.CategoryTheory.Presheaf.le_ker_toQuotientSheaf_app F
    (fun U ↦ Ideal.span {(m : F.obj U)}) (fun _ ↦ Ideal.span_natCast_le_comap)
    (Opens.grothendieckTopology X) U (Ideal.subset_span (Set.mem_singleton _))

/-- Universal property of `quotientNatSheaf`: a morphism `ψ : F ⟶ H.obj` into a sheaf killing `m`
on every open factors through `toQuotientNatSheaf F m`. -/
noncomputable def quotientNatSheafLift
    {F : X.Presheaf CommRingCat.{u}} {H : TopCat.Sheaf CommRingCat.{u} X} {m : ℕ}
    (ψ : F ⟶ H.obj) (hψ : ∀ U, ψ.app U (m : F.obj U) = 0) :
    quotientNatSheaf F m ⟶ H :=
  TauCeti.CategoryTheory.Presheaf.quotientSheafLift F (fun U ↦ Ideal.span {(m : F.obj U)})
    (fun _ ↦ Ideal.span_natCast_le_comap) (Opens.grothendieckTopology X) ψ
    (fun U ↦ (Ideal.span_singleton_le_iff_mem (RingHom.ker (ψ.app U).hom)).mpr (hψ U))

/-- `quotientNatSheafLift` factors the given morphism through `toQuotientNatSheaf`. -/
@[reassoc (attr := simp)]
theorem toQuotientNatSheaf_comp_quotientNatSheafLift_hom
    {F : X.Presheaf CommRingCat.{u}} {H : TopCat.Sheaf CommRingCat.{u} X} {m : ℕ}
    (ψ : F ⟶ H.obj) (hψ : ∀ U, ψ.app U (m : F.obj U) = 0) :
    toQuotientNatSheaf F m ≫ (quotientNatSheafLift ψ hψ).hom = ψ :=
  TauCeti.CategoryTheory.Presheaf.toQuotientSheaf_comp_quotientSheafLift_hom F
    (fun U ↦ Ideal.span {(m : F.obj U)}) (fun _ ↦ Ideal.span_natCast_le_comap)
    (Opens.grothendieckTopology X) ψ
    (fun U ↦ (Ideal.span_singleton_le_iff_mem (RingHom.ker (ψ.app U).hom)).mpr (hψ U))

/-- Morphisms out of `quotientNatSheaf F m` into a sheaf are determined by precomposition with
`toQuotientNatSheaf F m`. -/
theorem quotientNatSheaf_hom_ext
    {F : X.Presheaf CommRingCat.{u}} {H : TopCat.Sheaf CommRingCat.{u} X} {m : ℕ}
    {α β : quotientNatSheaf F m ⟶ H}
    (h : toQuotientNatSheaf F m ≫ α.hom = toQuotientNatSheaf F m ≫ β.hom) :
    α = β :=
  TauCeti.CategoryTheory.Presheaf.quotientSheaf_hom_ext F (fun U ↦ Ideal.span {(m : F.obj U)})
    (fun _ ↦ Ideal.span_natCast_le_comap) (Opens.grothendieckTopology X) h

/-- For `d ∣ m`, the canonical reduction morphism `F ⧸ m ⟶ F ⧸ d` induced by `toQuotientNatSheaf`.
-/
noncomputable def quotientNatSheafFactor (F : X.Presheaf CommRingCat.{u}) {m d : ℕ} (h : d ∣ m) :
    quotientNatSheaf F m ⟶ quotientNatSheaf F d :=
  quotientNatSheafLift (toQuotientNatSheaf F d) fun U ↦ by
    obtain ⟨k, rfl⟩ := h
    rw [Nat.cast_mul, map_mul, map_natCast, natCast_quotientNatSheaf_obj_eq_zero, zero_mul]

/-- `quotientNatSheafFactor` commutes with the projections `toQuotientNatSheaf`. -/
@[reassoc (attr := simp)]
theorem toQuotientNatSheaf_comp_quotientNatSheafFactor_hom
    (F : X.Presheaf CommRingCat.{u}) {m d : ℕ} (h : d ∣ m) :
    toQuotientNatSheaf F m ≫ (quotientNatSheafFactor F h).hom = toQuotientNatSheaf F d :=
  toQuotientNatSheaf_comp_quotientNatSheafLift_hom _ _

/-- The reduction morphism from a quotient sheaf to itself is the identity. -/
@[simp]
theorem quotientNatSheafFactor_refl (F : X.Presheaf CommRingCat.{u}) (m : ℕ) :
    quotientNatSheafFactor F (dvd_refl m) = 𝟙 (quotientNatSheaf F m) :=
  quotientNatSheaf_hom_ext (by simp)

/-- Reduction morphisms between quotient sheaves compose transitively. -/
@[reassoc (attr := simp)]
theorem quotientNatSheafFactor_comp (F : X.Presheaf CommRingCat.{u}) {m d e : ℕ}
    (h₁ : d ∣ m) (h₂ : e ∣ d) :
    quotientNatSheafFactor F h₁ ≫ quotientNatSheafFactor F h₂ =
      quotientNatSheafFactor F (h₂.trans h₁) :=
  quotientNatSheaf_hom_ext (by simp)

/-- The morphism of quotient presheaves induced by `φ : F ⟶ f_* G`. -/
noncomputable def quotientNatPresheafMap {F : Y.Presheaf CommRingCat.{u}}
    {G : X.Presheaf CommRingCat.{u}} (f : X ⟶ Y)
    (φ : F ⟶ (pushforward CommRingCat.{u} f).obj G) (m : ℕ) :
    quotientNatPresheaf F m ⟶ (pushforward CommRingCat.{u} f).obj (quotientNatPresheaf G m) :=
  quotientNatPresheafLift (φ ≫ (pushforward CommRingCat.{u} f).map (toQuotientNatPresheaf G m))
    fun U ↦ by
      rw [NatTrans.comp_app, CommRingCat.comp_apply, TopCat.Presheaf.pushforward_map_app',
        map_natCast (φ.app U).hom, toQuotientNatPresheaf_app_apply,
        Ideal.Quotient.mk_singleton_self]
      rfl

/-- On each open, `quotientNatPresheafMap` sends the class of `s` to the class of
`φ.app U s`. -/
-- Not `@[simp]`: `TopCat.Presheaf.pushforward_obj_obj` simplifies the codomain in `DFunLike.coe`.
theorem quotientNatPresheafMap_app_mk
    {F : Y.Presheaf CommRingCat.{u}} {G : X.Presheaf CommRingCat.{u}} (f : X ⟶ Y)
    (φ : F ⟶ (pushforward CommRingCat.{u} f).obj G) (m : ℕ)
    (U : (Opens Y)ᵒᵖ) (s : F.obj U) :
    (quotientNatPresheafMap f φ m).app U
        (Ideal.Quotient.mk (Ideal.span {(m : F.obj U)}) s) =
      Ideal.Quotient.mk (Ideal.span {(m : ((pushforward CommRingCat.{u} f).obj G).obj U)})
        (φ.app U s) := by
  rw [quotientNatPresheafMap, quotientNatPresheafLift_app_mk, NatTrans.comp_app,
    CommRingCat.comp_apply, TopCat.Presheaf.pushforward_map_app',
    toQuotientNatPresheaf_app_apply]
  rfl

/-- `quotientNatPresheafMap` commutes with the quotient projections. -/
@[reassoc (attr := simp)]
theorem toQuotientNatPresheaf_comp_quotientNatPresheafMap
    {F : Y.Presheaf CommRingCat.{u}} {G : X.Presheaf CommRingCat.{u}} (f : X ⟶ Y)
    (φ : F ⟶ (pushforward CommRingCat.{u} f).obj G) (m : ℕ) :
    toQuotientNatPresheaf F m ≫ quotientNatPresheafMap f φ m =
      φ ≫ (pushforward CommRingCat.{u} f).map (toQuotientNatPresheaf G m) :=
  toQuotientNatPresheaf_comp_quotientNatPresheafLift _ _

/-- The quotient-presheaf map induced by the identity morphism is the identity. -/
@[simp]
theorem quotientNatPresheafMap_id (F : X.Presheaf CommRingCat.{u}) (m : ℕ) :
    quotientNatPresheafMap (𝟙 X) (𝟙 F) m = 𝟙 (quotientNatPresheaf F m) := by
  apply quotientNatPresheaf_hom_ext
  exact (toQuotientNatPresheaf_comp_quotientNatPresheafMap (𝟙 X) (𝟙 F) m).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

private theorem pushforward_comp_chase {Z : TopCat.{u}}
    {F F' : Z.Presheaf CommRingCat.{u}} {G G' : Y.Presheaf CommRingCat.{u}}
    {H H' : X.Presheaf CommRingCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (πF : F ⟶ F') (πG : G ⟶ G') (πH : H ⟶ H')
    (ψ : F ⟶ (pushforward CommRingCat.{u} g).obj G)
    (φ : G ⟶ (pushforward CommRingCat.{u} f).obj H)
    (ψ' : F' ⟶ (pushforward CommRingCat.{u} g).obj G')
    (φ' : G' ⟶ (pushforward CommRingCat.{u} f).obj H')
    (hG : πG ≫ φ' = φ ≫ (pushforward CommRingCat.{u} f).map πH)
    (hF : πF ≫ ψ' = ψ ≫ (pushforward CommRingCat.{u} g).map πG) :
    πF ≫ ψ' ≫ (pushforward CommRingCat.{u} g).map φ' =
      (ψ ≫ (pushforward CommRingCat.{u} g).map φ) ≫
        (pushforward CommRingCat.{u} g).map ((pushforward CommRingCat.{u} f).map πH) := by
  rw [reassoc_of% hF, ← Functor.map_comp, hG, Functor.map_comp, Category.assoc]

/-- `quotientNatPresheafMap` is contravariantly functorial under composition of morphisms. -/
@[simp]
theorem quotientNatPresheafMap_comp {Z : TopCat.{u}}
    {F : Z.Presheaf CommRingCat.{u}} {G : Y.Presheaf CommRingCat.{u}}
    {H : X.Presheaf CommRingCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (ψ : F ⟶ (pushforward CommRingCat.{u} g).obj G)
    (φ : G ⟶ (pushforward CommRingCat.{u} f).obj H) (m : ℕ) :
    quotientNatPresheafMap (f ≫ g) (ψ ≫ (pushforward CommRingCat.{u} g).map φ) m =
      quotientNatPresheafMap g ψ m ≫
        (pushforward CommRingCat.{u} g).map (quotientNatPresheafMap f φ m) := by
  apply quotientNatPresheaf_hom_ext
  exact (toQuotientNatPresheaf_comp_quotientNatPresheafMap (f ≫ g)
    (ψ ≫ (pushforward CommRingCat.{u} g).map φ) m).trans
    (pushforward_comp_chase f g (toQuotientNatPresheaf F m) (toQuotientNatPresheaf G m)
      (toQuotientNatPresheaf H m) ψ φ (quotientNatPresheafMap g ψ m)
      (quotientNatPresheafMap f φ m)
      (toQuotientNatPresheaf_comp_quotientNatPresheafMap f φ m)
      (toQuotientNatPresheaf_comp_quotientNatPresheafMap g ψ m)).symm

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
  rw [toQuotientNatSheaf_def, toQuotientNatSheaf_def, Category.assoc,
    toSheafify_comp_quotientNatSheafMap_hom, Functor.map_comp]
  exact toQuotientNatPresheaf_comp_quotientNatPresheafMap_assoc f φ m _

/-- The quotient-sheaf map induced by the identity morphism is the identity. -/
@[simp]
theorem quotientNatSheafMap_id (F : X.Presheaf CommRingCat.{u}) (m : ℕ) :
    quotientNatSheafMap (𝟙 X) (𝟙 F) m = 𝟙 (quotientNatSheaf F m) := by
  apply quotientNatSheaf_hom_ext
  exact (toQuotientNatSheaf_comp_quotientNatSheafMap_hom (𝟙 X) (𝟙 F) m).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- `quotientNatSheafMap` is contravariantly functorial under composition of morphisms. -/
@[simp]
theorem quotientNatSheafMap_comp {Z : TopCat.{u}}
    {F : Z.Presheaf CommRingCat.{u}} {G : Y.Presheaf CommRingCat.{u}}
    {H : X.Presheaf CommRingCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (ψ : F ⟶ (pushforward CommRingCat.{u} g).obj G)
    (φ : G ⟶ (pushforward CommRingCat.{u} f).obj H) (m : ℕ) :
    quotientNatSheafMap (f ≫ g) (ψ ≫ (pushforward CommRingCat.{u} g).map φ) m =
      quotientNatSheafMap g ψ m ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u} g).map (quotientNatSheafMap f φ m) := by
  apply quotientNatSheaf_hom_ext
  exact (toQuotientNatSheaf_comp_quotientNatSheafMap_hom (f ≫ g)
    (ψ ≫ (pushforward CommRingCat.{u} g).map φ) m).trans
    (pushforward_comp_chase f g (toQuotientNatSheaf F m) (toQuotientNatSheaf G m)
      (toQuotientNatSheaf H m) ψ φ (quotientNatSheafMap g ψ m).hom
      (quotientNatSheafMap f φ m).hom
      (toQuotientNatSheaf_comp_quotientNatSheafMap_hom f φ m)
      (toQuotientNatSheaf_comp_quotientNatSheafMap_hom g ψ m)).symm

/-- `quotientNatSheafMap` is natural with respect to the reduction morphisms
`quotientNatSheafFactor`. -/
@[reassoc]
theorem quotientNatSheafFactor_comp_quotientNatSheafMap
    {F : Y.Presheaf CommRingCat.{u}} {G : X.Presheaf CommRingCat.{u}} (f : X ⟶ Y)
    (φ : F ⟶ (pushforward CommRingCat.{u} f).obj G) {m d : ℕ} (h : d ∣ m) :
    quotientNatSheafFactor F h ≫ quotientNatSheafMap f φ d =
      quotientNatSheafMap f φ m ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u} f).map (quotientNatSheafFactor G h) := by
  apply quotientNatSheaf_hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    toQuotientNatSheaf_comp_quotientNatSheafFactor_hom_assoc,
    toQuotientNatSheaf_comp_quotientNatSheafMap_hom,
    toQuotientNatSheaf_comp_quotientNatSheafMap_hom_assoc]
  exact ((Category.assoc _ _ _).trans <| congrArg (φ ≫ ·) <|
    (Functor.map_comp _ _ _).symm.trans <|
      congrArg (pushforward CommRingCat.{u} f).map
        (toQuotientNatSheaf_comp_quotientNatSheafFactor_hom G h)).symm

/-- Naturality of `quotientNatPresheafStalkEquiv` with respect to `quotientNatPresheafMap`:
under the stalk identifications, the induced stalk map of `quotientNatPresheafMap f φ m` is the
quotient map induced by the stalk map of `φ`. -/
theorem quotientNatPresheafStalkEquiv_naturality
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
  -- `(stalkFunctor _ _).obj` and `.stalk` agree definitionally, so `rw` at implicit
  -- transparency cannot match `Ideal.quotientMap_mk` directly.
  erw [Ideal.quotientMap_mk]
  rw [quotientNatPresheafStalkEquiv_mk]
  simpa only [CommRingCat.comp_apply] using ConcreteCategory.congr_hom
    (stalkFunctor_map_comp_stalkPushforward_of_comm f (toQuotientNatPresheaf F m) φ
      (quotientNatPresheafMap f φ m) (toQuotientNatPresheaf G m)
      (toQuotientNatPresheaf_comp_quotientNatPresheafMap f φ m) x) a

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
    funext (quotientNatPresheafStalkEquiv_naturality f φ m x)
  have hbij : Function.Bijective
      (((stalkFunctor CommRingCat.{u} (f x)).map (quotientNatPresheafMap f φ m) ≫
        stalkPushforward CommRingCat.{u} f (quotientNatPresheaf G m) x) ∘
        quotientNatPresheafStalkEquiv F m (f x)) := by
    rw [hcomp]
    exact (quotientNatPresheafStalkEquiv G m x).bijective.comp hstalk
  exact (Function.Bijective.of_comp_iff _
    (quotientNatPresheafStalkEquiv F m (f x)).bijective).mp hbij

/-- **Stalkwise isomorphism criterion for `F ⧸ m ⟶ f_* (G ⧸ m)`.** If `f : X ⟶ Y` is a
surjective inducing map and the stalk maps `F_{f(x)} ⧸ (m) → G_x ⧸ (m)` induced by `φ : F ⟶ f_* G`
are bijective for every `x : X`, then `quotientNatSheafMap f φ m` is an isomorphism of sheaves. -/
theorem isIso_quotientNatSheafMap_of_isInducing_of_surjective
    {F : Y.Presheaf CommRingCat.{u}} {G : X.Presheaf CommRingCat.{u}}
    {f : X ⟶ Y} (hfi : Topology.IsInducing f) (hfs : Function.Surjective f)
    (φ : F ⟶ (pushforward CommRingCat.{u} f).obj G) (m : ℕ)
    (hstalk : ∀ x : X, Function.Bijective
      (Ideal.quotientMap (Ideal.span {(m : G.stalk x)})
        ((stalkFunctor CommRingCat.{u} (f x)).map φ ≫
          G.stalkPushforward CommRingCat.{u} f x).hom
        Ideal.span_natCast_le_comap)) :
    IsIso (quotientNatSheafMap f φ m) := by
  have (y : Y) : IsIso ((stalkFunctor CommRingCat.{u} y).map (quotientNatSheafMap f φ m).hom) := by
    obtain ⟨x, rfl⟩ := hfs y
    have hηY : IsIso ((stalkFunctor CommRingCat.{u} (f x)).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (quotientNatPresheaf F m))) :=
      isIso_stalkFunctor_map_toSheafify (f x) (quotientNatPresheaf F m)
    have hηX : IsIso ((stalkFunctor CommRingCat.{u} x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (quotientNatPresheaf G m))) :=
      isIso_stalkFunctor_map_toSheafify x (quotientNatPresheaf G m)
    have hspQ : IsIso (stalkPushforward CommRingCat.{u} f (quotientNatSheaf G m).obj x) :=
      stalkPushforward.stalkPushforward_iso_of_isInducing CommRingCat.{u} hfi _ x
    have hP := isIso_stalkFunctor_map_quotientNatPresheafMap f φ m x (hstalk x)
    have hsq := stalkFunctor_map_comp_stalkPushforward_of_comm f
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (quotientNatPresheaf F m))
      (quotientNatPresheafMap f φ m)
      (quotientNatSheafMap f φ m).hom
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (quotientNatPresheaf G m))
      (toSheafify_comp_quotientNatSheafMap_hom f φ m) x
    have hM := IsIso.of_isIso_fac_left hsq
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hspQ hM
  exact isIso_of_stalkFunctor_map_iso (quotientNatSheafMap f φ m)

end TopCat.Presheaf
