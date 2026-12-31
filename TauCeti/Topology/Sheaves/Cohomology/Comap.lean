/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.Topology.Sheaves.Functors

/-!
# Pullback of sheaf cohomology along a continuous map

Let `f : X ⟶ Y` be a continuous map, `G` a sheaf of abelian groups on `Y` and `F` one on `X`. A
morphism `φ : G ⟶ f_* F`, that is, a compatible family of maps `G(U) → F(f⁻¹ U)`, induces maps

`f^* : Hⁿ(Y, G) → Hⁿ(X, F)`

(`TopCat.Hom.cohomologyComap`): the map `Hⁿ(Y, G) → Hⁿ(Y, f_* F)` induced by `φ`, followed by the
edge map `Hⁿ(Y, f_* F) → Hⁿ(X, F)` of the Leray spectral sequence
(`CategoryTheory.Sheaf.H.lerayEdge`). Equivalently, it is the pullback of classes
`Hⁿ(Y, G) → Hⁿ(X, f⁻¹ G)` followed by the map induced by the morphism `f⁻¹ G ⟶ F` adjoint to `φ`
(`CategoryTheory.Sheaf.H.map_homEquiv_symm_pullback`). The typical `φ` is composition of functions
with `f`, for sheaves of functions on `Y` and on `X`; no inverse image sheaf then appears in the
statements.

## Main declarations

* `TopCat.Hom.cohomologyComap`: the map `Hⁿ(Y, G) → Hⁿ(X, F)` induced by `φ : G ⟶ f_* F`.
* `TopCat.Hom.cohomologyComap_map`, `TopCat.Hom.map_cohomologyComap`: naturality in `G` and `F`.
* `TopCat.Hom.equiv₀_cohomologyComap`: in degree zero it is `φ` on global sections.
* `TopCat.Hom.cohomologyComap_δ`: for a morphism `S ⟶ f_* T` of short exact sequences, it commutes
  with the connecting maps of `S` and `T`.
* `TopCat.Hom.cohomologyComap_id`, `TopCat.Hom.cohomologyComap_cohomologyComap`: functoriality in
  the continuous map.
-/

public noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

/-- Direct image along a bundled continuous map has a left adjoint. Instance search does not find
Mathlib's instance for a general morphism of `TopCat` here, since the carrier of `TopCat.of X` is
unfolded. -/
instance TopCat.Sheaf.isRightAdjoint_pushforward_ofHom {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    (Sheaf.pushforward AddCommGrpCat.{u} (TopCat.ofHom f)).IsRightAdjoint :=
  (Sheaf.pullbackPushforwardAdjunction _ _).isRightAdjoint

namespace TopCat.Hom

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The map `Hⁿ(Y, G) → Hⁿ(X, F)` on sheaf cohomology induced by a continuous map `f : X ⟶ Y` and a
morphism `φ : G ⟶ f_* F` of sheaves of abelian groups. -/
def cohomologyComap {G : Y.Sheaf AddCommGrpCat.{u}} {F : X.Sheaf AddCommGrpCat.{u}}
    (φ : G ⟶ (Sheaf.pushforward AddCommGrpCat.{u} f).obj F) (n : ℕ) :
    CategoryTheory.Sheaf.H G n →+ CategoryTheory.Sheaf.H F n :=
  (CategoryTheory.Sheaf.H.lerayEdge (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f)
    ((Opens.map f).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv F n).comp
    (CategoryTheory.Sheaf.H.map φ n)

variable {G G' : Y.Sheaf AddCommGrpCat.{u}} {F F' : X.Sheaf AddCommGrpCat.{u}}

/-- `cohomologyComap` is the map induced by `φ`, followed by the edge map
`Hⁿ(Y, f_* F) → Hⁿ(X, F)` of the Leray spectral sequence. -/
lemma cohomologyComap_apply (φ : G ⟶ (Sheaf.pushforward AddCommGrpCat.{u} f).obj F) (n : ℕ)
    (x : CategoryTheory.Sheaf.H G n) :
    f.cohomologyComap φ n x =
      CategoryTheory.Sheaf.H.lerayEdge (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f)
        ((Opens.map f).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv F n
        (CategoryTheory.Sheaf.H.map φ n x) :=
  (rfl)

/-- Changing the coefficients on `Y` by `α : G' ⟶ G` before pulling back along `φ` is pulling back
along `α ≫ φ`. -/
lemma cohomologyComap_map (α : G' ⟶ G) (φ : G ⟶ (Sheaf.pushforward AddCommGrpCat.{u} f).obj F)
    (n : ℕ) (x : CategoryTheory.Sheaf.H G' n) :
    f.cohomologyComap φ n (CategoryTheory.Sheaf.H.map α n x) = f.cohomologyComap (α ≫ φ) n x := by
  rw [cohomologyComap_apply, cohomologyComap_apply, CategoryTheory.Sheaf.H.map_comp_apply]

/-- Changing the coefficients on `X` by `β : F ⟶ F'` after pulling back along `φ` is pulling back
along `φ ≫ f_* β`. -/
lemma map_cohomologyComap (φ : G ⟶ (Sheaf.pushforward AddCommGrpCat.{u} f).obj F) (β : F ⟶ F')
    (n : ℕ) (x : CategoryTheory.Sheaf.H G n) :
    CategoryTheory.Sheaf.H.map β n (f.cohomologyComap φ n x) =
      f.cohomologyComap (φ ≫ (Sheaf.pushforward AddCommGrpCat.{u} f).map β) n x := by
  rw [cohomologyComap_apply, cohomologyComap_apply, CategoryTheory.Sheaf.H.map_comp_apply]
  exact (CategoryTheory.Sheaf.H.lerayEdge_naturality _ _ β _).symm

/-- In degree zero, `cohomologyComap` is `φ` on global sections. -/
lemma equiv₀_cohomologyComap (φ : G ⟶ (Sheaf.pushforward AddCommGrpCat.{u} f).obj F)
    (x : CategoryTheory.Sheaf.H G 0) :
    CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop (f.cohomologyComap φ 0 x) =
      φ.hom.app (op ⊤) (CategoryTheory.Sheaf.H.equiv₀ G isTerminalTop x) :=
  (CategoryTheory.Sheaf.H.equiv₀_lerayEdge_sheafAdjunctionContinuous (Opens.map f)
    isTerminalTop isTerminalTop F _).trans
    (CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop φ x).symm

/-- **Pullback of cohomology commutes with connecting maps.** Let `S` and `T` be short exact
sequences of sheaves of abelian groups on `Y` and on `X`, and `ψ : S ⟶ f_* T` a morphism. Then the
pullbacks along the components of `ψ` commute with the connecting maps of `S` and `T`. The direct
image `f_* T` need not be exact. -/
theorem cohomologyComap_δ {S : ShortComplex (Y.Sheaf AddCommGrpCat.{u})} (hS : S.ShortExact)
    {T : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hT : T.ShortExact)
    (ψ : S ⟶ T.map (Sheaf.pushforward AddCommGrpCat.{u} f)) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (x : CategoryTheory.Sheaf.H S.X₃ n₀) :
    f.cohomologyComap ψ.τ₁ n₁ (CategoryTheory.Sheaf.H.δ hS n₀ n₁ h x) =
      CategoryTheory.Sheaf.H.δ hT n₀ n₁ h (f.cohomologyComap ψ.τ₃ n₀ x) := by
  let adj := Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  -- In terms of the inverse image sheaves, this is `Sheaf.H.map_pullback_δ` for the adjoint of `ψ`.
  refine ((cohomologyComap_apply _ _ _ _).trans
    (CategoryTheory.Sheaf.H.map_homEquiv_symm_pullback adj _ ψ.τ₁ _).symm).trans (Eq.trans ?_
    (congrArg (CategoryTheory.Sheaf.H.δ hT n₀ n₁ h) ((cohomologyComap_apply _ _ _ _).trans
      (CategoryTheory.Sheaf.H.map_homEquiv_symm_pullback adj _ ψ.τ₃ x).symm)).symm)
  exact CategoryTheory.Sheaf.H.map_pullback_δ _ _ hS hT
    { τ₁ := (adj.homEquiv _ _).symm ψ.τ₁
      τ₂ := (adj.homEquiv _ _).symm ψ.τ₂
      τ₃ := (adj.homEquiv _ _).symm ψ.τ₃
      comm₁₂ := by
        refine (adj.homEquiv_naturality_right_symm _ _).symm.trans
          (Eq.trans ?_ (adj.homEquiv_naturality_left_symm _ _))
        exact congrArg _ ψ.comm₁₂
      comm₂₃ := by
        refine (adj.homEquiv_naturality_right_symm _ _).symm.trans
          (Eq.trans ?_ (adj.homEquiv_naturality_left_symm _ _))
        exact congrArg _ ψ.comm₂₃ } n₀ n₁ h x

/-- **Functoriality of `cohomologyComap`: the identity.** Pulling back along the identity of `X`
and `φ : G ⟶ F` is the map induced by `φ`. The direct image of `F` along `𝟙 X` is `F` itself, by
definition (`TopCat.Sheaf.pushforward_obj_of_eq_id`), so `φ` is also a morphism to it. -/
theorem cohomologyComap_id {F G : X.Sheaf AddCommGrpCat.{u}} (φ : G ⟶ F) (n : ℕ)
    (x : CategoryTheory.Sheaf.H G n) :
    (𝟙 X : X ⟶ X).cohomologyComap (F := F) φ n x = CategoryTheory.Sheaf.H.map φ n x := by
  refine (cohomologyComap_apply _ _ _ _).trans ?_
  refine (CategoryTheory.Sheaf.H.lerayEdge_apply _ _ _).trans ?_
  refine (congrArg (CategoryTheory.Sheaf.H.map · n _)
    (Sheaf.pullbackIdIso_hom_app_eq_counit_app AddCommGrpCat.{u} F).symm).trans ?_
  rw [Sheaf.pullbackIdIso_eq]
  exact CategoryTheory.Sheaf.H.map_sheafPullbackId'_hom_app_pullback (Opens.mapId X) F n _

/-- **Functoriality of `cohomologyComap`: composition.** Pulling back along `g : Y ⟶ Z` and
`φ : G ⟶ g_* F`, and then along `f : X ⟶ Y` and `ψ : F ⟶ f_* E`, is pulling back along `f ≫ g`
and `φ ≫ g_* ψ`. The direct image `(f ≫ g)_* E` is `g_* f_* E` by definition
(`TopCat.Sheaf.pushforward_obj_of_eq_comp`). -/
theorem cohomologyComap_cohomologyComap {Z : TopCat.{u}} (g : Y ⟶ Z)
    {G : Z.Sheaf AddCommGrpCat.{u}} {F : Y.Sheaf AddCommGrpCat.{u}}
    {E : X.Sheaf AddCommGrpCat.{u}}
    (φ : G ⟶ (Sheaf.pushforward AddCommGrpCat.{u} g).obj F)
    (ψ : F ⟶ (Sheaf.pushforward AddCommGrpCat.{u} f).obj E) (n : ℕ)
    (x : CategoryTheory.Sheaf.H G n) :
    f.cohomologyComap ψ n (g.cohomologyComap φ n x) =
      (f ≫ g).cohomologyComap (F := E)
        (φ ≫ (Sheaf.pushforward AddCommGrpCat.{u} g).map ψ) n x := by
  -- By naturality in the coefficients, it suffices to compose the edge maps of `g` and of `f`.
  have key (y : CategoryTheory.Sheaf.H ((Sheaf.pushforward AddCommGrpCat.{u} g).obj
      ((Sheaf.pushforward AddCommGrpCat.{u} f).obj E)) n) :
      CategoryTheory.Sheaf.H.lerayEdge (Sheaf.pullbackPushforwardAdjunction _ f)
          ((Opens.map f).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv E n
          (CategoryTheory.Sheaf.H.lerayEdge (Sheaf.pullbackPushforwardAdjunction _ g)
            ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv _ n y) =
        CategoryTheory.Sheaf.H.lerayEdge (Sheaf.pullbackPushforwardAdjunction _ (f ≫ g))
          ((Opens.map (f ≫ g)).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv E n
          y := by
    refine (CategoryTheory.Sheaf.H.lerayEdge_apply _ _ _).trans ?_
    refine (congrArg _ ((congrArg _ (CategoryTheory.Sheaf.H.lerayEdge_apply _ _ y)).trans
      (CategoryTheory.Sheaf.H.pullback_naturality _ _ _ _))).trans ?_
    refine (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm.trans ?_
    refine Eq.trans ?_ ((CategoryTheory.Sheaf.H.lerayEdge_apply
      (Sheaf.pullbackPushforwardAdjunction _ (f ≫ g)) _ (F := E) y).trans
      (congrArg (CategoryTheory.Sheaf.H.map · n _)
        (Sheaf.pullbackCompIsoOfEq_inv_app_comp_counit_app AddCommGrpCat.{u} f g E).symm)).symm
    refine Eq.trans (congrArg _ ?_) (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm
    rw [Sheaf.pullbackCompIsoOfEq_eq]
    exact (CategoryTheory.Sheaf.H.map_sheafPullbackComp'_inv_app_pullback
      ((Opens.mapComp f g).symm ≪≫ Opens.mapIso _ _ rfl) _ n y).symm
  rw [cohomologyComap_apply f, cohomologyComap_apply (f ≫ g), map_cohomologyComap]
  exact (congrArg _ (cohomologyComap_apply _ _ _ _)).trans (key _)

end TopCat.Hom
