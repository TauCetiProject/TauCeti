/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.PresheafedSpace
public import TauCeti.Topology.Sheaves.Cech.FiniteFibers
public import TauCeti.Topology.Sheaves.Cech.Invariants

/-!
# Čech cohomology of a quotient by a finite group

Let a group `Γ` act on a space `X` together with a presheaf `Q`, as a functor
`E : SingleObj Γ ⥤ PresheafedSpace A`: each `g ∈ Γ` acts by a homeomorphism `g : X ⟶ X` and a
coefficient morphism `Q ⟶ g_* Q`, compatibly with composition. This is a `Γ`-equivariant presheaf
on `X`. Let `π : X ⟶ Y` be invariant, `g ≫ π = π` for every `g`, for instance the quotient map
`X ⟶ X/Γ`. Then `Γ` acts in two places:

* on the Čech cohomology `Hⁿ(X; Q)`, where `g` acts by pullback along `g⁻¹` with its coefficient
  morphism (`TauCeti.Topology.cechCohomologyAction`);
* on the direct image `π_* Q`, where `g` acts on the sections `Q(π⁻¹ V)` over the invariant open
  `π⁻¹ V` by the coefficient morphism of `g⁻¹` (`TauCeti.Topology.pushforwardAction`).

If `X` is Hausdorff, `π` is closed with finite fibres and `Q` is a sheaf, pullback along `π` is an
isomorphism `Hⁿ(Y; π_* Q) ≅ Hⁿ(X; Q)` (Pardon, Lemma A.4.8,
`TauCeti.Topology.cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers`), and it intertwines
the two actions (`TauCeti.Topology.pushforwardActionCompCechCohomologyIso`). These hypotheses hold
for the quotient map of a finite group acting on a Hausdorff space. If moreover `Γ` is finite and
its order is a unit of `k`, for a `k`-linear category of coefficients, the Čech cohomology of the
invariants `(π_* Q)^Γ` commutes with taking invariants
(`TauCeti.Topology.isIso_limit_post_cechCohomology`), and together

`Hⁿ(Y; (π_* Q)^Γ) ≅ Hⁿ(Y; π_* Q)^Γ ≅ Hⁿ(X; Q)^Γ`

(`TauCeti.Topology.cechCohomologyLimitPushforwardActionIso`). Its composite with the inclusion
of the invariants of `Hⁿ(X; Q)` is pullback along `π` of the inclusion `(π_* Q)^Γ ⟶ π_* Q`
(`TauCeti.Topology.cechCohomologyLimitPushforwardActionIso_hom_π`).

For a sheaf `F` on `X/Γ` and `Q = π^* F`, these are the second and third maps of Pardon's chain
of isomorphisms

`Hⁿ(X/Γ; F) ⟶ Hⁿ(X/Γ; (π_* π^* F)^Γ) ⟶ Hⁿ(X/Γ; π_* π^* F)^Γ ⟶ Hⁿ(X; π^* F)^Γ`.

Mathlib's `AlgebraicGeometry.PresheafedSpace.pushforwardDiagramToColimit` builds the same direct
images, valued in the opposite category, for the colimit of the underlying spaces only; here `π`
is any invariant map. The canonical equivariant structure of `π^* F` and the first map are not
treated here; the
statements above hold for every equivariant sheaf, such as orientation sheaves on which `Γ` acts
with a sign, which are not pulled back from the quotient.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, arXiv:1309.2370v6, Appendix A,
  Lemmas A.4.8 and A.4.9.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

universe u v

namespace TauCeti.Topology

variable {A : Type v} [Category.{u} A] {Γ : Type*} [Group Γ]
  (E : SingleObj Γ ⥤ PresheafedSpace.{u} A)

section Action

variable [Preadditive A] [HasProducts.{u} A] [CategoryWithHomology A]
  [HasColimitsOfShape (PointOpenCover (E.obj (SingleObj.star Γ)).carrier) A] (n : ℕ)

/-- **The action of a group on the Čech cohomology of an equivariant presheaf.** An action
`E : SingleObj Γ ⥤ PresheafedSpace A` of a group `Γ` on a space `X` with a presheaf `Q` consists
of homeomorphisms `g : X ⟶ X` with coefficient morphisms `Q ⟶ g_* Q`; then `g` acts on
`Hⁿ(X; Q)` by pullback along `g⁻¹`. -/
@[expose, simps]
def cechCohomologyAction : SingleObj Γ ⥤ A where
  obj _ := (cechCohomology (E.obj (SingleObj.star Γ)).carrier A n).obj
    (E.obj (SingleObj.star Γ)).presheaf
  map g := TopCat.Hom.cechCohomologyPullback
    (E.map (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)).base n
    (E.map (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)).c
  map_id X := by
    obtain rfl : X = SingleObj.star Γ := rfl
    rw [IsIso.inv_id, E.map_id]
    exact TopCat.Hom.cechCohomologyPullback_id n _
  map_comp {X Y Z} f g := by
    obtain rfl : X = SingleObj.star Γ := rfl
    obtain rfl : Y = SingleObj.star Γ := rfl
    obtain rfl : Z = SingleObj.star Γ := rfl
    rw [IsIso.inv_comp, E.map_comp]
    refine Eq.trans ?_ (TopCat.Hom.cechCohomologyPullback_comp (E.map (inv g)).base n
      (E.map (inv g)).c (E.map (inv f)).base (E.map (inv f)).c)
    simp only [TopCat.Presheaf.Pushforward.comp, Iso.refl_inv]
    -- the identity's object `(f ≫ g)_* Q` is `g_* (f_* Q)` only after unfolding `pushforward`
    erw [Category.comp_id]
    rfl

end Action

section Pushforward

variable {Y : TopCat.{u}} (π : (E.obj (SingleObj.star Γ)).carrier ⟶ Y)
  (hπ : ∀ g, (E.map g).base ≫ π = π)

/-- **The action of a group on a direct image.** For an action `E` of `Γ` on a space `X` with a
presheaf `Q` (see `TauCeti.Topology.cechCohomologyAction`) and a map `π : X ⟶ Y` with
`g ≫ π = π` for every `g`, the element `g` acts on `π_* Q`, whose sections over `V` are those of
`Q` over the invariant open `π⁻¹ V`, by the coefficient morphism `Q ⟶ (g⁻¹)_* Q` of `g⁻¹`,
followed by the identification `(g⁻¹ ≫ π)_* Q = π_* Q`. -/
@[expose, simps]
def pushforwardAction : SingleObj Γ ⥤ Y.Presheaf A where
  obj _ := (TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf
  map g := (TopCat.Presheaf.pushforward A π).map
      (E.map (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)).c ≫
    (TopCat.Presheaf.pushforwardEq
      (hπ (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)) _).hom
  map_id X := by
    obtain rfl : X = SingleObj.star Γ := rfl
    have key (m : SingleObj.star Γ ⟶ SingleObj.star Γ) (hm : E.map m = 𝟙 _) :
        (TopCat.Presheaf.pushforward A π).map (E.map m).c ≫
          (TopCat.Presheaf.pushforwardEq (hπ m) _).hom = 𝟙 _ := by
      ext U
      -- the composite is formed in `Presheaf A Y`, whose morphisms are natural transformations
      erw [NatTrans.comp_app]
      simp only [TopCat.Presheaf.pushforward_map_app', TopCat.Presheaf.pushforwardEq_hom_app]
      rw [PresheafedSpace.congr_app hm, PresheafedSpace.id_c_app]
      -- the opens `(m ≫ π)⁻¹ U` and `m⁻¹ (π⁻¹ U)` agree only after unfolding `Opens.map`, so the
      -- restrictions compose with `erw`; morphisms of opens are unique, which closes the goal
      erw [← Functor.map_comp, ← Functor.map_comp]
      exact (congrArg _ (Subsingleton.elim _ (𝟙 _))).trans (CategoryTheory.Functor.map_id _ _)
    exact key _ (by simp)
  map_comp {X Y Z} f g := by
    obtain rfl : X = SingleObj.star Γ := rfl
    obtain rfl : Y = SingleObj.star Γ := rfl
    obtain rfl : Z = SingleObj.star Γ := rfl
    have key (a b c : SingleObj.star Γ ⟶ SingleObj.star Γ) (h : E.map c = E.map b ≫ E.map a) :
        (TopCat.Presheaf.pushforward A π).map (E.map c).c ≫
          (TopCat.Presheaf.pushforwardEq (hπ c) _).hom =
        ((TopCat.Presheaf.pushforward A π).map (E.map a).c ≫
          (TopCat.Presheaf.pushforwardEq (hπ a) _).hom) ≫
        (TopCat.Presheaf.pushforward A π).map (E.map b).c ≫
          (TopCat.Presheaf.pushforwardEq (hπ b) _).hom := by
      ext U
      -- as for `map_id`, the composites unfold to natural transformations only with `erw`
      erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app]
      simp only [TopCat.Presheaf.pushforward_map_app', TopCat.Presheaf.pushforwardEq_hom_app]
      rw [PresheafedSpace.congr_app h, PresheafedSpace.comp_c_app]
      -- cancel the coefficient morphism of `a`, move that of `b` past the restriction by
      -- naturality, and compare the remaining restrictions, as morphisms of opens are unique
      refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg (_ ≫ ·) ?_
      erw [NatTrans.naturality_assoc]
      exact congrArg (_ ≫ ·) (((Functor.map_comp _ _ _).symm.trans
        (congrArg _ (Subsingleton.elim _ _))).trans (Functor.map_comp _ _ _))
    exact key _ _ _ (by simp)

/-- The action on the direct image on sections: `g` acts on `Q(π⁻¹ V)` by the coefficient
morphism of `g⁻¹`, followed by the restriction along `π⁻¹ V = g ⁻¹' (π⁻¹ V)`. -/
theorem pushforwardAction_map_app (g : SingleObj.star Γ ⟶ SingleObj.star Γ) (V : (Opens Y)ᵒᵖ) :
    ((pushforwardAction E π hπ).map g).app V =
      (E.map (inv g)).c.app (op ((Opens.map π).obj V.unop)) ≫
        (E.obj (SingleObj.star Γ)).presheaf.map
          (eqToHom (congrArg (fun f ↦ (Opens.map f).op.obj V) (hπ (inv g)))) := by
  -- the composite is formed in `Presheaf A Y`, whose morphisms are natural transformations
  erw [pushforwardAction_map, NatTrans.comp_app]
  simp only [TopCat.Presheaf.pushforward_map_app', TopCat.Presheaf.pushforwardEq_hom_app]
  rfl

end Pushforward

section Comparison

variable [Preadditive A] [HasProducts.{u} A] [CategoryWithHomology A] {Y : TopCat.{u}}
  (π : (E.obj (SingleObj.star Γ)).carrier ⟶ Y)
  (hπ : ∀ g, (E.map g).base ≫ π = π)
  [HasColimitsOfShape (PointOpenCover (E.obj (SingleObj.star Γ)).carrier) A]
  [HasColimitsOfShape (PointOpenCover Y) A] (n : ℕ)

/-- **Pullback along an invariant map is equivariant.** Pullback `Hⁿ(Y; π_* Q) ⟶ Hⁿ(X; Q)` along
`π` intertwines the action of `Γ` on `π_* Q` with its action on `Hⁿ(X; Q)` by pullback. -/
@[reassoc]
theorem cechCohomology_map_pushforwardAction_map_comp_cechCohomologyPullback
    (g : SingleObj.star Γ ⟶ SingleObj.star Γ) :
    (cechCohomology Y A n).map ((pushforwardAction E π hπ).map g) ≫
        TopCat.Hom.cechCohomologyPullback π n
          (𝟙 ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf)) =
      TopCat.Hom.cechCohomologyPullback π n
          (𝟙 ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf)) ≫
        (cechCohomologyAction E n).map g := by
  have h₁ := TopCat.Hom.cechCohomologyPullback_naturality π n ((pushforwardAction E π hπ).map g)
    (𝟙 ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf))
    ((pushforwardAction E π hπ).map g)
    (𝟙 (E.obj (SingleObj.star Γ)).presheaf) (by simp)
  have h₂ := TopCat.Hom.cechCohomologyPullback_comp (E.map (inv g)).base n (E.map (inv g)).c π
    (𝟙 ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf))
  have h₃ := TopCat.Hom.cechCohomologyPullback_congr _ n
    (𝟙 ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf) ≫
      (TopCat.Presheaf.pushforward A π).map (E.map (inv g)).c ≫
        (TopCat.Presheaf.Pushforward.comp (E.map (inv g)).base π _).inv) (hπ (inv g))
  refine h₁.trans ((((_ ≫= (cechCohomology _ A n).map_id _).trans
    (Category.comp_id _)).trans ?_).trans (h₃.symm.trans h₂))
  congr 1
  rw [pushforwardAction_map, Category.id_comp, Category.assoc]
  -- `Pushforward.comp` is the identity of `g_* (π_* Q)`, seen as `(g ≫ π)_* Q`
  erw [Category.id_comp]

variable [T2Space (E.obj (SingleObj.star Γ)).carrier] (hf : IsClosedMap π)
  (hfin : ∀ y, (π ⁻¹' {y}).Finite) (hQ : (E.obj (SingleObj.star Γ)).presheaf.IsSheaf)

/-- **The Čech cohomology of a direct image with its group action** (the third map of Pardon,
Lemma A.4.9). For a closed map `π` with finite fibres from a Hausdorff space, invariant under the
action `E` of `Γ` on `X` and a sheaf `Q`, the isomorphism `Hⁿ(Y; π_* Q) ≅ Hⁿ(X; Q)` of Pardon,
Lemma A.4.8, is an isomorphism of `Γ`-objects: an isomorphism of functors on `SingleObj Γ`. In
particular it identifies the invariants `Hⁿ(Y; π_* Q)^Γ ≅ Hⁿ(X; Q)^Γ` for all coefficients. -/
def pushforwardActionCompCechCohomologyIso :
    pushforwardAction E π hπ ⋙ cechCohomology Y A n ≅ cechCohomologyAction E n :=
  NatIso.ofComponents
    (fun _ ↦ cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers hf hfin n ⟨_, hQ⟩)
    fun {X Y} g ↦ by
      obtain rfl : X = SingleObj.star Γ := rfl
      obtain rfl : Y = SingleObj.star Γ := rfl
      rw [Functor.comp_map, cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers_hom]
      exact cechCohomology_map_pushforwardAction_map_comp_cechCohomologyPullback E π hπ n g

/-- The isomorphism `Hⁿ(Y; π_* Q) ≅ Hⁿ(X; Q)` of `Γ`-objects is pullback along `π`. -/
@[simp]
theorem pushforwardActionCompCechCohomologyIso_hom_app (X : SingleObj Γ) :
    (pushforwardActionCompCechCohomologyIso E π hπ n hf hfin hQ).hom.app X =
      TopCat.Hom.cechCohomologyPullback π n (𝟙 _) := by
  obtain rfl : X = SingleObj.star Γ := rfl
  rw [pushforwardActionCompCechCohomologyIso]
  exact cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers_hom hf hfin n _

section Invariants

variable {k : Type*} [CommRing k] [Linear k A] [Fintype Γ] [HasLimitsOfShape (SingleObj Γ) A]
  (hΓ : IsUnit (Fintype.card Γ : k))

/-- **Čech cohomology of a quotient by a finite group** (Pardon, Lemma A.4.9, for an equivariant
sheaf). Let a finite group `Γ`, whose order is a unit of `k`, act on a Hausdorff space `X` and a
sheaf `Q` with values in a `k`-linear category, and let `π : X ⟶ Y` be an invariant closed map with
finite fibres, such as the quotient map `X ⟶ X/Γ`. Then the Čech cohomology of the invariants
`(π_* Q)^Γ` of the direct image is the invariant part of the Čech cohomology of `Q`:
`Hⁿ(Y; (π_* Q)^Γ) ≅ Hⁿ(Y; π_* Q)^Γ ≅ Hⁿ(X; Q)^Γ`. -/
def cechCohomologyLimitPushforwardActionIso :
    (cechCohomology Y A n).obj (limit (pushforwardAction E π hπ)) ≅
      limit (cechCohomologyAction E n) :=
  have := isIso_limit_post_cechCohomology Y n hΓ (pushforwardAction E π hπ)
  asIso (limit.post _ _) ≪≫
    HasLimit.isoOfNatIso (pushforwardActionCompCechCohomologyIso E π hπ n hf hfin hQ)

/-- The isomorphism `Hⁿ(Y; (π_* Q)^Γ) ≅ Hⁿ(X; Q)^Γ`, followed by the inclusion of the invariants,
is pullback along `π` with the inclusion `(π_* Q)^Γ ⟶ π_* Q` as coefficient morphism. -/
@[reassoc (attr := simp)]
theorem cechCohomologyLimitPushforwardActionIso_hom_π (X : SingleObj Γ) :
    (cechCohomologyLimitPushforwardActionIso E π hπ n hf hfin hQ hΓ).hom ≫
        limit.π (cechCohomologyAction E n) X =
      TopCat.Hom.cechCohomologyPullback π n (limit.π (pushforwardAction E π hπ) X) := by
  obtain rfl : X = SingleObj.star Γ := rfl
  simp only [cechCohomologyLimitPushforwardActionIso, Iso.trans_hom, asIso_hom, Category.assoc,
    HasLimit.isoOfNatIso_hom_π, pushforwardActionCompCechCohomologyIso_hom_app]
  refine (Category.assoc _ _ _).symm.trans (((limit.post_π _ _ _) =≫ _).trans ?_)
  refine (TopCat.Hom.cechCohomologyPullback_naturality π n
    (limit.π (pushforwardAction E π hπ) (SingleObj.star Γ))
    (𝟙 ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf))
    (limit.π (pushforwardAction E π hπ) (SingleObj.star Γ))
    (𝟙 (E.obj (SingleObj.star Γ)).presheaf) (by simp)).trans ?_
  exact (_ ≫= (cechCohomology _ A n).map_id _).trans (Category.comp_id _)

end Invariants

end Comparison

end TauCeti.Topology
