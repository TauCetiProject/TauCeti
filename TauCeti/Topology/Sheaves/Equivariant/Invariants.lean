/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.Geometry.RingedSpace.Stalks
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.Topology.Sheaves.Equivariant
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.FiberStalk

/-!
# Invariant sections of a direct image

Let a group `Γ` act on a space `X` together with a sheaf `Q`, as a functor
`E : SingleObj Γ ⥤ PresheafedSpace A`, and let `π : X ⟶ Y` be invariant, `g ≫ π = π` for every
`g`. Then `Γ` acts on the direct image `π_* Q` (`TauCeti.Topology.pushforwardAction`), and its
invariants `(π_* Q)^Γ` are the limit of this action. A morphism `u : F ⟶ π_* Q` from a presheaf
`F` on `Y` which is invariant, `u ≫ g = u` for every `g`, is a cone over the action
(`TauCeti.Topology.pushforwardActionCone`).

This file gives a criterion for such a cone to be a limit, so that `F ≅ (π_* Q)^Γ`
(`TauCeti.Topology.isLimitPushforwardActionCone`), for sheaves valued in a concrete category such
as modules. It suffices that

* `π` is closed and surjective, and `Γ` acts transitively on its fibres, as for the quotient map
  `X ⟶ X/Γ` of a finite group acting on a Hausdorff space;
* `u` induces isomorphisms `F_(π x) ⟶ Q_x` on stalks, through the canonical map
  `(π_* Q)_(π x) ⟶ Q_x` (`TopCat.Presheaf.stalkPushforward`).

For the inverse image `Q = π^* F` with its canonical action, `u` is the unit of the adjunction,
and this is the first map `F ≅ (π_* π^* F)^Γ` of Pardon's Lemma A.4.9; see
`TauCeti.Topology.Sheaves.Equivariant.Pullback`.

The proof is local on `Y`. Injectivity of `u` on sections only needs `π` surjective and `u`
injective on stalks (`TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective`). For
surjectivity onto the invariant sections, let `σ` be an invariant section of `Q` over `π⁻¹ V` and
`y = π x ∈ V`. The germ of `σ` at `x` is the image of the germ at `y` of a section `t` of `F`, so
`u t` and `σ` have the same germ at `x`. Both are invariant, and an element `g` carries germs at
`g x` to germs at `x` (`AlgebraicGeometry.PresheafedSpace.Hom.stalkMap`), so they have the same
germ at every point of the fibre `π⁻¹ y`, which is the orbit of `x`. They then agree near every
point of the fibre, hence over `π⁻¹ W` for an open neighbourhood `W` of `y` because `π` is closed
(`TopCat.Presheaf.exists_pushforward_map_eq_of_forall_germ_eq`). These local preimages glue, by
injectivity and the sheaf property of `F`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, arXiv:1309.2370v6, Appendix A,
  Lemma A.4.9.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry TopCat.Presheaf

universe u v w

variable {A : Type v} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
  [PreservesFilteredColimits (CategoryTheory.forget A)]

namespace TauCeti.Topology

variable {Γ : Type w} [Group Γ] (E : SingleObj Γ ⥤ PresheafedSpace.{u, v, u} A)
  {Y : TopCat.{u}} (π : (E.obj (SingleObj.star Γ)).carrier ⟶ Y)
  (hπ : ∀ g, (E.map g).base ≫ π = π) {F : Y.Presheaf A}
  (u : F ⟶ (TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf)
  (hu : ∀ g : SingleObj.star Γ ⟶ SingleObj.star Γ, u ≫ (pushforwardAction E π hπ).map g = u)

variable {E π hπ}

omit [PreservesFilteredColimits (CategoryTheory.forget A)] in
/-- Two invariant sections of the direct image `π_* Q` which have the same germ at `g⁻¹ x` have
the same germ at `x`: the action of `g` carries germs at `g⁻¹ x` to germs at `x`. -/
private theorem germ_eq_of_pushforwardAction {V : Opens Y}
    {s t : ToType (((TopCat.Presheaf.pushforward A π).obj
      (E.obj (SingleObj.star Γ)).presheaf).obj (op V))}
    (hs : ∀ g : SingleObj.star Γ ⟶ SingleObj.star Γ,
      ((pushforwardAction E π hπ).map g).app (op V) s = s)
    (ht : ∀ g : SingleObj.star Γ ⟶ SingleObj.star Γ,
      ((pushforwardAction E π hπ).map g).app (op V) t = t)
    (g : SingleObj.star Γ ⟶ SingleObj.star Γ) {x x' : (E.obj (SingleObj.star Γ)).carrier}
    (hx : x ∈ (Opens.map π).obj V) (hx' : x' ∈ (Opens.map π).obj V)
    (hgx : (E.map (inv g)).base x = x')
    (h : (E.obj (SingleObj.star Γ)).presheaf.germ _ x' hx' s =
      (E.obj (SingleObj.star Γ)).presheaf.germ _ x' hx' t) :
    (E.obj (SingleObj.star Γ)).presheaf.germ _ x hx s =
      (E.obj (SingleObj.star Γ)).presheaf.germ _ x hx t := by
  subst hgx
  -- an invariant section is its image under `g`, which is the coefficient morphism of `g⁻¹`
  -- followed by a restriction, so its germ at `x` is the image of its germ at `g⁻¹ x`
  have key : ∀ r : ToType (((TopCat.Presheaf.pushforward A π).obj
        (E.obj (SingleObj.star Γ)).presheaf).obj (op V)),
      ((pushforwardAction E π hπ).map g).app (op V) r = r →
      (E.obj (SingleObj.star Γ)).presheaf.germ _ x hx r =
        (E.map (inv g)).stalkMap x ((E.obj (SingleObj.star Γ)).presheaf.germ _ _ hx' r) := by
    intro r hr
    refine (congrArg _ hr.symm).trans ?_
    rw [pushforwardAction_map_app]
    exact (congrArg _ (ConcreteCategory.comp_apply _ _ r)).trans
      ((germ_res_apply' _ _ x hx _).trans (PresheafedSpace.stalkMap_germ_apply _ _ _ _ _).symm)
  rw [key s (hs g), key t (ht g), h]

variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- Injectivity of `u` on sections: every point of `Y` is some `π x`, and the map of `u` on stalks
at `π x` is the first factor of the map `F_(π x) ⟶ Q_x`. -/
private theorem app_injective_of_stalkPushforward_injective (hF : F.IsSheaf)
    (hsurj : Function.Surjective π)
    (hstalk : ∀ x, Function.Injective
      ((stalkFunctor A (π x)).map u ≫ (E.obj (SingleObj.star Γ)).presheaf.stalkPushforward A π x))
    (V : Opens Y) : Function.Injective (u.app (op V)) :=
  app_injective_of_stalkFunctor_map_injective (F := ⟨F, hF⟩) u V fun y _ ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    have hx := hstalk x
    rw [ConcreteCategory.coe_comp] at hx
    exact hx.of_comp

include hu in
/-- Local surjectivity of `u` onto the invariant sections: an invariant section `σ` of `π_* Q`
over `V` is, near every point of `V`, the image of a section of `F`. -/
private theorem exists_app_eq_of_pushforwardAction
    (hQ : (E.obj (SingleObj.star Γ)).presheaf.IsSheaf) (hcl : IsClosedMap π)
    (htrans : ∀ x x', π x = π x' → ∃ g, (E.map g).base x = x')
    (hstalk : ∀ x, Function.Surjective
      ((stalkFunctor A (π x)).map u ≫ (E.obj (SingleObj.star Γ)).presheaf.stalkPushforward A π x))
    {V : Opens Y}
    (σ : ToType (((TopCat.Presheaf.pushforward A π).obj
      (E.obj (SingleObj.star Γ)).presheaf).obj (op V)))
    (hσ : ∀ g : SingleObj.star Γ ⟶ SingleObj.star Γ,
      ((pushforwardAction E π hπ).map g).app (op V) σ = σ)
    (x : (E.obj (SingleObj.star Γ)).carrier) (hx : π x ∈ V) :
    ∃ (W : Opens Y) (_ : π x ∈ W) (hWV : W ≤ V) (t : ToType (F.obj (op W))),
      u.app (op W) t = ((TopCat.Presheaf.pushforward A π).obj
        (E.obj (SingleObj.star Γ)).presheaf).map (homOfLE hWV).op σ := by
  -- the germ of `σ` at `x` comes from a section `t₁` of `F` over a neighbourhood `W₁ ≤ V` of `π x`
  obtain ⟨f₀, hf₀⟩ :=
    hstalk x ((E.obj (SingleObj.star Γ)).presheaf.germ ((Opens.map π).obj V) x hx σ)
  obtain ⟨W₀, hW₀, t₀, rfl⟩ := F.exists_germ_eq f₀
  let W₁ := W₀ ⊓ V
  have hW₁ : π x ∈ W₁ := ⟨hW₀, hx⟩
  let t₁ := F.map (homOfLE (inf_le_left : W₁ ≤ W₀)).op t₀
  let σ₁ := ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf).map
    (homOfLE (inf_le_right : W₁ ≤ V)).op σ
  -- `u t₁` and `σ₁` have the same germ at `x`
  have hxW₁ : x ∈ (Opens.map π).obj W₁ := hW₁
  have hgermx : (E.obj (SingleObj.star Γ)).presheaf.germ _ x hxW₁ (u.app (op W₁) t₁) =
      (E.obj (SingleObj.star Γ)).presheaf.germ _ x hxW₁ σ₁ :=
    calc (E.obj (SingleObj.star Γ)).presheaf.germ _ x hxW₁ (u.app (op W₁) t₁)
        = (E.obj (SingleObj.star Γ)).presheaf.stalkPushforward A π x
            (((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf).germ W₁
              (π x) hW₁ (u.app (op W₁) t₁)) := (stalkPushforward_germ_apply _ _ _ _ _ _ _).symm
      _ = ((stalkFunctor A (π x)).map u ≫
            (E.obj (SingleObj.star Γ)).presheaf.stalkPushforward A π x)
            (F.germ W₁ (π x) hW₁ t₁) := by
          rw [ConcreteCategory.comp_apply, stalkFunctor_map_germ_apply]
      _ = ((stalkFunctor A (π x)).map u ≫
            (E.obj (SingleObj.star Γ)).presheaf.stalkPushforward A π x)
            (F.germ W₀ (π x) hW₀ t₀) := by
          rw [germ_res_apply]
      _ = (E.obj (SingleObj.star Γ)).presheaf.germ _ x hxW₁ σ₁ :=
          hf₀.trans (germ_res_apply (E.obj (SingleObj.star Γ)).presheaf _ x hxW₁ σ).symm
  -- the fibre over `π x` is an orbit, and `u t₁` and `σ₁` are invariant, so their germs agree
  -- on the whole fibre
  obtain ⟨W, hW, hWW₁, ht⟩ := exists_pushforward_map_eq_of_forall_germ_eq hQ hcl
      (u.app (op W₁) t₁) σ₁ hW₁ fun z hz hzx ↦ by
    obtain ⟨g, hg⟩ := htrans z x hzx
    refine germ_eq_of_pushforwardAction (hπ := hπ) (fun g ↦ ?_) (fun g ↦ ?_) (inv g) hz hxW₁
      (by rw [IsIso.inv_inv]; exact hg) hgermx
    · exact (ConcreteCategory.comp_apply (u.app (op W₁)) _ t₁).symm.trans
        (congrArg (fun φ ↦ φ.app (op W₁) t₁) (hu g))
    · exact (NatTrans.naturality_apply ((pushforwardAction E π hπ).map g) _ σ).trans
        (congrArg _ (hσ g))
  refine ⟨W, hW, hWW₁.trans inf_le_right, F.map (homOfLE hWW₁).op t₁,
    (NatTrans.naturality_apply u _ t₁).trans (ht.trans ?_)⟩
  -- the two restrictions of `σ` compose to the restriction along `W ≤ V`, as opens form a thin
  -- category
  exact Functor.map_map_apply _ _ _ _ σ

include hu in
/-- Surjectivity of `u` onto the invariant sections: the local preimages of
`exists_app_eq_of_pushforwardAction` glue, since `u` is injective on sections. -/
private theorem exists_app_eq_of_pushforwardAction_of_bijective (hF : F.IsSheaf)
    (hQ : (E.obj (SingleObj.star Γ)).presheaf.IsSheaf) (hcl : IsClosedMap π)
    (hsurj : Function.Surjective π) (htrans : ∀ x x', π x = π x' → ∃ g, (E.map g).base x = x')
    (hstalk : ∀ x, Function.Bijective
      ((stalkFunctor A (π x)).map u ≫ (E.obj (SingleObj.star Γ)).presheaf.stalkPushforward A π x))
    {V : Opens Y}
    (σ : ToType (((TopCat.Presheaf.pushforward A π).obj
      (E.obj (SingleObj.star Γ)).presheaf).obj (op V)))
    (hσ : ∀ g : SingleObj.star Γ ⟶ SingleObj.star Γ,
      ((pushforwardAction E π hπ).map g).app (op V) σ = σ) :
    ∃ t : ToType (F.obj (op V)), u.app (op V) t = σ := by
  have hinj := app_injective_of_stalkPushforward_injective u hF hsurj fun x ↦ (hstalk x).1
  have hloc : ∀ y : V, ∃ (W : Opens Y) (_ : y.val ∈ W) (hWV : W ≤ V) (t : ToType (F.obj (op W))),
      u.app (op W) t = ((TopCat.Presheaf.pushforward A π).obj
        (E.obj (SingleObj.star Γ)).presheaf).map (homOfLE hWV).op σ := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj y.val
    obtain ⟨W, hW, hWV, t, ht⟩ := exists_app_eq_of_pushforwardAction u hu hQ hcl htrans
      (fun x ↦ (hstalk x).2) σ hσ x (by rw [hx]; exact y.property)
    exact ⟨W, by rw [← hx]; exact hW, hWV, t, ht⟩
  choose W hyW hWV t ht using hloc
  -- the image of a restriction of a local preimage is the corresponding restriction of `σ`
  have hres : ∀ y (W' : Opens Y) (h : W' ≤ W y),
      u.app (op W') (F.map (homOfLE h).op (t y)) = ((TopCat.Presheaf.pushforward A π).obj
        (E.obj (SingleObj.star Γ)).presheaf).map (homOfLE (h.trans (hWV y))).op σ := by
    intro y W' h
    rw [NatTrans.naturality_apply, ht y]
    exact Functor.map_map_apply _ _ _ _ σ
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨F, hF⟩ W V
    (fun y ↦ homOfLE (hWV y)) (fun y hy ↦ Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyW _⟩) t
    fun i j ↦ hinj _ ((hres i _ inf_le_left).trans (hres j _ inf_le_right).symm)
  refine ⟨s, TopCat.Sheaf.eq_of_locally_eq' ⟨_, hQ⟩ (fun y ↦ (Opens.map π).obj (W y))
    ((Opens.map π).obj V) (fun y ↦ (Opens.map π).map (homOfLE (hWV y)))
    (fun z hz ↦ Opens.mem_iSup.2 ⟨⟨π z, hz⟩, hyW _⟩) _ _ fun y ↦ ?_⟩
  exact (NatTrans.naturality_apply u (homOfLE (hWV y)).op s).symm.trans
    ((congrArg (u.app _) (hs y)).trans (ht y))

/-- **Invariant sections of a direct image** (the first map of Pardon's Lemma A.4.9, in a general
form). Let `Γ` act on a space `X` and a sheaf `Q`, let `π : X ⟶ Y` be an invariant closed
surjection whose fibres are orbits, and let `u : F ⟶ π_* Q` be an invariant morphism from a sheaf
on `Y` inducing isomorphisms `F_(π x) ⟶ Q_x` on stalks. Then `F` is the sheaf of invariants
`(π_* Q)^Γ`: the cone `u` is a limit of the action of `Γ` on `π_* Q`. -/
def isLimitPushforwardActionCone [HasLimitsOfShape (SingleObj Γ) A]
    [PreservesLimitsOfShape (SingleObj Γ) (CategoryTheory.forget A)] (hF : F.IsSheaf)
    (hQ : (E.obj (SingleObj.star Γ)).presheaf.IsSheaf) (hcl : IsClosedMap π)
    (hsurj : Function.Surjective π) (htrans : ∀ x x', π x = π x' → ∃ g, (E.map g).base x = x')
    (hstalk : ∀ x, Function.Bijective
      ((stalkFunctor A (π x)).map u ≫ (E.obj (SingleObj.star Γ)).presheaf.stalkPushforward A π x)) :
    IsLimit (pushforwardActionCone E π hπ u hu) :=
  have := reflectsLimitsOfShape_of_reflectsIsomorphisms (J := SingleObj Γ)
    (G := CategoryTheory.forget A)
  evaluationJointlyReflectsLimits _ fun V ↦ isLimitOfReflects (CategoryTheory.forget A) <|
    Classical.choice <| (Types.isLimit_iff _).2 fun s hs ↦ by
      obtain ⟨t, ht⟩ := exists_app_eq_of_pushforwardAction_of_bijective u hu hF hQ hcl hsurj htrans
        hstalk (V := V.unop) (s (SingleObj.star Γ)) fun g ↦ hs g
      refine ⟨t, fun j ↦ ?_, fun t' ht' ↦
        app_injective_of_stalkPushforward_injective u hF hsurj (fun x ↦ (hstalk x).1) V.unop
          ((ht' (SingleObj.star Γ)).trans ht.symm)⟩
      obtain rfl : j = SingleObj.star Γ := rfl
      exact ht

end TauCeti.Topology
