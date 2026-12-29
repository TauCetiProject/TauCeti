/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Stalks.Pullback
import TauCeti.Topology.Sheaves.FiberStalk
import Mathlib.Topology.Connected.Clopen

/-!
# Inverse images along closed maps with connected fibres

Let `f : X ⟶ Y` be a closed map with connected (in particular nonempty) fibres, for instance the
projection `Y × [0, 1] ⟶ Y`, and let `F` be a sheaf on `Y`. Then the unit `F ⟶ f_* f⁻¹ F` is an
isomorphism: a section of `f⁻¹ F` near a fibre `f⁻¹(y)` is the inverse image of a unique section
of `F` near `y`.

A section `s` of `f⁻¹ F` is given near each point `x` by a section `σ` of `F` near `f x`, and the
set of points at which `s` and `σ` have the same germ is open
(`TopCat.Sheaf.isOpen_setOf_germ_pullback_eq`). On a fibre, the stalks of `f⁻¹ F` are all the stalk
of `F` at `y`, so on a connected fibre one section `σ` has the germs of `s` at all points
(`TopCat.Sheaf.exists_forall_germ_pullback_eq`). As `f` is closed, a germ of `f_* f⁻¹ F` at `y` is
determined by its germs along the fibre (`TopCat.Presheaf.fiberStalkMap_injective`), so the germ of
`s` at `y` is that of `σ`.

## Main results

* `TopCat.Sheaf.exists_forall_germ_pullback_eq`: along a connected fibre `f⁻¹(y)`, a section of
  `f⁻¹ F` has the germs of a single section of `F` near `y`.
* `TopCat.Sheaf.isIso_pullbackPushforwardAdjunction_unit_app_of_isClosedMap`: the unit
  `F ⟶ f_* f⁻¹ F` is an isomorphism for a closed map `f` with connected fibres.

## References

* The Stacks Project, Section 20.18 (tag 09V4), on proper base change in topology. For a proper map,
  it identifies the stalk of `f_* f⁻¹ F` at `y` with the sections of `f⁻¹ F` on the fibre `f⁻¹(y)`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf

universe u

noncomputable section

namespace TopCat.Sheaf

variable {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]
variable {X Y : TopCat.{u}}

variable (A)

/-- If the fibre `f⁻¹(y)` is connected, then a section `s` of `f⁻¹ F` over a neighbourhood of the
fibre has the germs of a single section `σ` of `F` near `y` at all points of the fibre. -/
theorem exists_forall_germ_pullback_eq (f : X ⟶ Y) (F : Y.Sheaf A) {M : Opens X}
    (s : ToType (((pullback A f).obj F).presheaf.obj (op M))) {y : Y}
    (hy : IsConnected (f ⁻¹' {y})) (hM : f ⁻¹' {y} ⊆ M) :
    ∃ (W : Opens Y) (_ : y ∈ W) (σ : ToType (F.presheaf.obj (op W))),
      ∀ (x : X) (hx : f x = y) (hW : f x ∈ W),
        ((pullback A f).obj F).presheaf.germ M x (hM hx) s =
          (stalkPullbackIso A f F x).hom (F.presheaf.germ W (f x) hW σ) := by
  obtain ⟨x₀, hx₀⟩ := hy.nonempty
  obtain ⟨W, hW, σ, hσ⟩ := exists_germ_pullback_eq A f F s (hM hx₀)
  refine ⟨W, hx₀ ▸ hW, σ, fun x hx _ ↦ ?_⟩
  have hmem {a : X} (ha : f a = y) : f a ∈ W := (ha.trans hx₀.symm : f a = f x₀) ▸ hW
  -- on the fibre, whether `s` has the germ of a given section of `F` is locally constant
  have key := hy.isPreconnected.induction₂
    (fun a b ↦ ∀ (ha : f a = y) (hb : f b = y),
      ((pullback A f).obj F).presheaf.germ M a (hM ha) s =
          (stalkPullbackIso A f F a).hom (F.presheaf.germ W (f a) (hmem ha) σ) ↔
        ((pullback A f).obj F).presheaf.germ M b (hM hb) s =
          (stalkPullbackIso A f F b).hom (F.presheaf.germ W (f b) (hmem hb) σ))
    (fun a ha ↦ ?_) (fun a b c _ hb _ hab hbc ha hc ↦ (hab ha hb).trans (hbc hb hc))
    (fun a b _ _ hab hb ha ↦ (hab ha hb).symm) hx₀ hx
  · exact (key hx₀ hx).1 hσ
  · obtain ⟨W', hW', σ', hσ'⟩ := exists_germ_pullback_eq A f F s (hM ha)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isOpen_setOf_germ_pullback_eq A f F s σ').mem_nhds ⟨hM ha, hW', hσ'⟩)]
    rintro b ⟨_, hbW', hb⟩ _ hby
    rw [hσ', hb,
      (ConcreteCategory.injective_of_mono_of_preservesPullback
        (stalkPullbackIso A f F a).hom).eq_iff,
      (ConcreteCategory.injective_of_mono_of_preservesPullback
        (stalkPullbackIso A f F b).hom).eq_iff]
    -- both sides compare the germs of `σ'` and `σ` at the same point `f a = f b`
    have hpt {c d : Y} (e : c = d) (h₁ : c ∈ W') (h₂ : c ∈ W) (h₃ : d ∈ W') (h₄ : d ∈ W) :
        F.presheaf.germ W' c h₁ σ' = F.presheaf.germ W c h₂ σ ↔
          F.presheaf.germ W' d h₃ σ' = F.presheaf.germ W d h₄ σ := by
      subst e
      rfl
    exact hpt (ha.trans hby.symm) _ _ _ _

/-- **The unit of a closed map with connected fibres is an isomorphism.** If `f : X ⟶ Y` is closed
and its fibres are connected, hence nonempty, then `F ⟶ f_* f⁻¹ F` is an isomorphism for every
sheaf `F` on `Y`. -/
theorem isIso_pullbackPushforwardAdjunction_unit_app_of_isClosedMap (f : X ⟶ Y)
    (hf : IsClosedMap f) (hc : ∀ y, IsConnected (f ⁻¹' {y})) (F : Y.Sheaf A) :
    IsIso ((pullbackPushforwardAdjunction A f).unit.app F) := by
  let G := (pullback A f).obj F
  let η := (pullbackPushforwardAdjunction A f).unit.app F
  have := mono_pullbackPushforwardAdjunction_unit_app A f (fun y ↦ (hc y).nonempty) F
  have (y : Y) : IsIso ((stalkFunctor A y).map η.hom) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun g ↦ ?_⟩
    · have := stalk_mono_of_mono η y
      exact ConcreteCategory.injective_of_mono_of_preservesPullback _
    obtain ⟨V, hyV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ g
    -- near the fibre over `y`, the section `s` of `f⁻¹ F` comes from a section `σ` of `F`
    obtain ⟨W, hyW, σ, hσ⟩ := exists_forall_germ_pullback_eq A f F (M := (Opens.map f).obj V) s
      (hc y) fun x hx ↦ Opens.mem_map.2 ((hx : f x = y) ▸ hyV)
    refine ⟨F.presheaf.germ W y hyW σ, ?_⟩
    -- as `f` is closed, germs of `f_* f⁻¹ F` at `y` are determined by their germs along the fibre
    refine (stalkFunctor_map_germ_apply W y hyW η.hom σ).trans <|
      fiberStalkMap_injective G hf y <| (Concrete.productEquiv _).injective (funext fun x ↦ ?_)
    rw [Concrete.productEquiv_apply_apply, Concrete.productEquiv_apply_apply]
    refine (germ_fiberStalkMap_π_apply f G.presheaf W hyW x (η.hom.app (op W) σ)).trans <|
      .trans ?_ (germ_fiberStalkMap_π_apply f G.presheaf V hyV x s).symm
    exact (pullbackPushforwardAdjunction_unit_app_hom_app_germ_apply A f F W x _ σ).trans
      (hσ x.val x.property _).symm
  exact isIso_of_stalkFunctor_map_iso η

end TopCat.Sheaf
