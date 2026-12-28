/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Stalks.Pullback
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
(`TopCat.Sheaf.exists_forall_germ_pullback_eq`). As `f` is closed, `s` and `σ` agree over a
neighbourhood of `y`.

## Main results

* `TopCat.Sheaf.isOpen_setOf_germ_pullback_eq`: a section of `f⁻¹ F` agrees with the inverse image
  of a given section of `F` on an open set.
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

/-- Equality of the germs of two sections at a point, transported along an equality of points. -/
private theorem germ_eq_iff_of_eq {Y : TopCat.{u}} {F : Y.Presheaf A} {W W' : Opens Y}
    (σ : ToType (F.obj (op W))) (σ' : ToType (F.obj (op W'))) {y z : Y} (h : y = z)
    (hy : y ∈ W) (hy' : y ∈ W') (hz : z ∈ W) (hz' : z ∈ W') :
    F.germ W y hy σ = F.germ W' y hy' σ' ↔ F.germ W z hz σ = F.germ W' z hz' σ' := by
  subst h
  rfl

variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]
variable {X Y : TopCat.{u}}

/-- The set of points `x` at which a section `s` of `f⁻¹ F` has the germ defined by a given section
`σ` of `F`, through the identification of the stalk of `f⁻¹ F` at `x` with that of `F` at `f x`, is
open. -/
theorem isOpen_setOf_germ_pullback_eq (f : X ⟶ Y) (F : Y.Sheaf A) {M : Opens X}
    (s : ToType (((pullback A f).obj F).presheaf.obj (op M))) {W : Opens Y}
    (σ : ToType (F.presheaf.obj (op W))) :
    IsOpen {x : X | ∃ (hx : x ∈ M) (hW : f x ∈ W), ((pullback A f).obj F).presheaf.germ M x hx s =
      (stalkPullbackIso A f F x).hom (F.presheaf.germ W (f x) hW σ)} := by
  let G := ((pullback A f).obj F).presheaf
  let σ' : ToType (G.obj (op ((Opens.map f).obj W))) :=
    ((pullbackPushforwardAdjunction A f).unit.app F).hom.app (op W) σ
  have hσ' (x : X) (hW : f x ∈ W) : G.germ ((Opens.map f).obj W) x hW σ' =
      (stalkPullbackIso A f F x).hom (F.presheaf.germ W (f x) hW σ) :=
    pullbackPushforwardAdjunction_unit_app_hom_app_germ_apply A f F W x hW σ
  convert isOpen_setOf_germ_eq G (U := M ⊓ (Opens.map f).obj W)
    (G.map (homOfLE inf_le_left).op s) (G.map (homOfLE inf_le_right).op σ') using 1
  ext x
  have hs (hx : x ∈ M ⊓ (Opens.map f).obj W) :=
    G.germ_res_apply (homOfLE inf_le_left : M ⊓ (Opens.map f).obj W ⟶ M) x hx s
  have ht (hx : x ∈ M ⊓ (Opens.map f).obj W) :=
    (G.germ_res_apply (homOfLE inf_le_right : M ⊓ (Opens.map f).obj W ⟶ _) x hx σ').trans
      (hσ' x hx.2)
  exact ⟨fun ⟨hx, hW, h⟩ ↦ ⟨⟨hx, hW⟩, (hs ⟨hx, hW⟩).trans (h.trans (ht ⟨hx, hW⟩).symm)⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx.1, hx.2, (hs hx).symm.trans (h.trans (ht hx))⟩⟩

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
      ((isOpen_setOf_germ_pullback_eq f F s σ').mem_nhds ⟨hM ha, hW', hσ'⟩)]
    rintro b ⟨_, hbW', hb⟩ _ hby
    rw [hσ', hb,
      (ConcreteCategory.injective_of_mono_of_preservesPullback
        (stalkPullbackIso A f F a).hom).eq_iff,
      (ConcreteCategory.injective_of_mono_of_preservesPullback
        (stalkPullbackIso A f F b).hom).eq_iff]
    exact germ_eq_iff_of_eq σ' σ (ha.trans hby.symm) _ _ _ _

variable (A)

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
    obtain ⟨W, hyW, σ, hσ⟩ := exists_forall_germ_pullback_eq f F (M := (Opens.map f).obj V) s (hc y)
      (fun x hx ↦ show f x ∈ V from (hx : f x = y) ▸ hyV)
    obtain ⟨V', hyV', hV'⟩ : ∃ V' : Opens Y, y ∈ V' ∧ ∀ x, f x ∈ V' →
        ∃ (hx : x ∈ (Opens.map f).obj V) (hW : f x ∈ W), G.presheaf.germ _ x hx s =
          (stalkPullbackIso A f F x).hom (F.presheaf.germ W (f x) hW σ) := by
      have hO := isOpen_setOf_germ_pullback_eq f F (M := (Opens.map f).obj V) s σ
      refine ⟨⟨_, (hf _ hO.isClosed_compl).isOpen_compl⟩, ?_, fun x hx ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩
        exact hx ⟨hyV, hyW, hσ x rfl hyW⟩
      · by_contra h
        exact hx ⟨x, h, rfl⟩
    have hV'V : V' ≤ V := fun z hz ↦ by
      obtain ⟨x, rfl⟩ := (hc z).nonempty
      exact (hV' x hz).1
    have hV'W : V' ≤ W := fun z hz ↦ by
      obtain ⟨x, rfl⟩ := (hc z).nonempty
      exact (hV' x hz).2.1
    refine ⟨F.presheaf.germ W y hyW σ, ?_⟩
    rw [← F.presheaf.germ_res_apply (homOfLE hV'W) y hyV' σ]
    refine (stalkFunctor_map_germ_apply V' y hyV' η.hom _).trans ?_
    refine Eq.trans ?_ (TopCat.Presheaf.germ_res_apply _ (homOfLE hV'V) y hyV' s)
    congr 1
    refine section_ext G ((Opens.map f).obj V') _ _ fun x hx ↦ ?_
    refine (pullbackPushforwardAdjunction_unit_app_hom_app_germ_apply A f F V' x hx _).trans ?_
    refine Eq.trans ?_ ((hV' x hx).2.2.symm.trans
      (G.presheaf.germ_res_apply ((Opens.map f).map (homOfLE hV'V)) x hx s).symm)
    rw [F.presheaf.germ_res_apply (homOfLE hV'W) (f x) hx σ]
  exact isIso_of_stalkFunctor_map_iso η

end TopCat.Sheaf
