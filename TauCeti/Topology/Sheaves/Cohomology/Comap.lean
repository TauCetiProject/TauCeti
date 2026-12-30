/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.Topology.Sheaves.Functors
import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Pullback of sheaf cohomology along a continuous map

Let `f : X ⟶ Y` be a continuous map, `G` a sheaf of abelian groups on `Y` and `F` one on `X`. A
morphism `φ : G ⟶ f_* F`, that is, a compatible family of maps `G(U) → F(f⁻¹ U)`, induces maps

`f^* : Hⁿ(Y, G) → Hⁿ(X, F)`

(`TopCat.Hom.cohomologyComap`): the pullback of classes `Hⁿ(Y, G) → Hⁿ(X, f⁻¹ G)` followed by the
map induced by the morphism `f⁻¹ G ⟶ F` adjoint to `φ`. The typical `φ` is composition of functions
with `f`, for sheaves of functions on `Y` and on `X`; no inverse image sheaf then appears in the
statements.

## Main declarations

* `TopCat.Hom.pullbackConstantSheafIso`: the inverse image of the constant sheaf `ℤ` is the
  constant sheaf `ℤ`.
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

/-- The inverse image along a continuous map `f : X ⟶ Y` of the constant sheaf `ℤ` on `Y` is the
constant sheaf `ℤ` on `X`. -/
def pullbackConstantSheafIso :
    (Sheaf.pullback AddCommGrpCat.{u} f).obj
        ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift ℤ))) ≅
      (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift ℤ)) :=
  (Opens.map f).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _

/-- The map `Hⁿ(Y, G) → Hⁿ(X, F)` on sheaf cohomology induced by a continuous map `f : X ⟶ Y` and a
morphism `φ : G ⟶ f_* F` of sheaves of abelian groups. -/
def cohomologyComap {G : Y.Sheaf AddCommGrpCat.{u}} {F : X.Sheaf AddCommGrpCat.{u}}
    (φ : G ⟶ (Sheaf.pushforward AddCommGrpCat.{u} f).obj F) (n : ℕ) :
    CategoryTheory.Sheaf.H G n →+ CategoryTheory.Sheaf.H F n :=
  (CategoryTheory.Sheaf.H.map
    (((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).homEquiv G F).symm φ) n).comp
    (CategoryTheory.Sheaf.H.pullback
      (Sheaf.pullback AddCommGrpCat.{u} f)
      f.pullbackConstantSheafIso.inv G n)

variable {G G' : Y.Sheaf AddCommGrpCat.{u}} {F F' : X.Sheaf AddCommGrpCat.{u}}

/-- `cohomologyComap` is the pullback of classes to the inverse image sheaf, followed by the map
induced by the adjoint `f⁻¹ G ⟶ F` of `φ`. -/
lemma cohomologyComap_apply (φ : G ⟶ (Sheaf.pushforward AddCommGrpCat.{u} f).obj F) (n : ℕ)
    (x : CategoryTheory.Sheaf.H G n) :
    f.cohomologyComap φ n x = CategoryTheory.Sheaf.H.map
      (((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).homEquiv G F).symm φ) n
      (CategoryTheory.Sheaf.H.pullback
        (Sheaf.pullback AddCommGrpCat.{u} f)
        f.pullbackConstantSheafIso.inv G n x) :=
  (rfl)

/-- Changing the coefficients on `Y` by `α : G' ⟶ G` before pulling back along `φ` is pulling back
along `α ≫ φ`. -/
lemma cohomologyComap_map (α : G' ⟶ G) (φ : G ⟶ (Sheaf.pushforward AddCommGrpCat.{u} f).obj F)
    (n : ℕ) (x : CategoryTheory.Sheaf.H G' n) :
    f.cohomologyComap φ n (CategoryTheory.Sheaf.H.map α n x) = f.cohomologyComap (α ≫ φ) n x := by
  rw [cohomologyComap_apply, cohomologyComap_apply, CategoryTheory.Sheaf.H.pullback_naturality,
    Adjunction.homEquiv_naturality_left_symm]
  exact (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm

/-- Changing the coefficients on `X` by `β : F ⟶ F'` after pulling back along `φ` is pulling back
along `φ ≫ f_* β`. -/
lemma map_cohomologyComap (φ : G ⟶ (Sheaf.pushforward AddCommGrpCat.{u} f).obj F) (β : F ⟶ F')
    (n : ℕ) (x : CategoryTheory.Sheaf.H G n) :
    CategoryTheory.Sheaf.H.map β n (f.cohomologyComap φ n x) =
      f.cohomologyComap (φ ≫ (Sheaf.pushforward AddCommGrpCat.{u} f).map β) n x := by
  rw [cohomologyComap_apply, cohomologyComap_apply, Adjunction.homEquiv_naturality_right_symm,
    CategoryTheory.Sheaf.H.map_comp_apply]

/-- In degree zero, `cohomologyComap` is `φ` on global sections. -/
lemma equiv₀_cohomologyComap (φ : G ⟶ (Sheaf.pushforward AddCommGrpCat.{u} f).obj F)
    (x : CategoryTheory.Sheaf.H G 0) :
    CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop (f.cohomologyComap φ 0 x) =
      φ.hom.app (op ⊤) (CategoryTheory.Sheaf.H.equiv₀ G isTerminalTop x) := by
  let adj := Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  have hφ : adj.unit.app G ≫ (Sheaf.pushforward AddCommGrpCat.{u} f).map
      ((adj.homEquiv G F).symm φ) = φ :=
    (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv G F).apply_symm_apply φ)
  rw [cohomologyComap_apply, ← CategoryTheory.Sheaf.H.equiv₀_naturality]
  refine (congrArg _ (CategoryTheory.Sheaf.H.equiv₀_pullback_sheafPullback (Opens.map f)
    isTerminalTop isTerminalTop G x)).trans ?_
  exact ConcreteCategory.congr_hom (congrArg (fun α ↦ α.hom.app (op ⊤)) hφ) _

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
  let adj := Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (𝟙 X)
  let τ := Functor.sheafPullbackId' (Opens.mapId X) AddCommGrpCat.{u} (Opens.grothendieckTopology X)
  -- The identification `(𝟙 X)⁻¹ ≅ 𝟭` is conjugate to `(𝟙 X)_* ≅ 𝟭`, the identity on sections.
  have hτ : (conjugateEquiv .id adj τ.hom).app F = 𝟙 F := by
    refine (congrArg (·.app F) (Functor.conjugateEquiv_sheafPullbackId'_hom (Opens.mapId X)
      AddCommGrpCat.{u} (Opens.grothendieckTopology X))).trans ?_
    ext U : 3
    exact (Functor.sheafPushforwardContinuousId'_inv_app_hom_app _ _ _ F U).trans (F.obj.map_id U)
  have hs : (adj.homEquiv G F).symm φ = τ.hom.app G ≫ φ := by
    refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_
      (Adjunction.homEquiv_conjugateEquiv .id adj τ.hom φ))
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hτ).symm
    exact (Category.id_comp φ).symm.trans (Category.comp_id _).symm
  refine (cohomologyComap_apply _ _ _ _).trans ?_
  refine (congrArg (CategoryTheory.Sheaf.H.map · n _) hs).trans ?_
  refine (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).trans (congrArg _ ?_)
  exact CategoryTheory.Sheaf.H.map_sheafPullbackId'_hom_app_pullback (Opens.mapId X) G n x

section Comp

variable {Z : TopCat.{u}} (g : Y ⟶ Z)

/-- The identification `f⁻¹ g⁻¹ ≅ (f ≫ g)⁻¹` of inverse images of sheaves of abelian groups. -/
private def pullbackCompIso :
    Sheaf.pullback AddCommGrpCat.{u} g ⋙ Sheaf.pullback AddCommGrpCat.{u} f ≅
      Sheaf.pullback AddCommGrpCat.{u} (f ≫ g) :=
  Functor.sheafPullbackComp' (Opens.mapComp f g).symm AddCommGrpCat.{u}
    (Opens.grothendieckTopology Z) (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

/-- The adjoint of `φ ≫ g_* ψ` under `(f ≫ g)⁻¹ ⊣ (f ≫ g)_*` is computed by the adjoints of `φ`
and of `ψ`. -/
private lemma homEquiv_symm_comp_map {G : Z.Sheaf AddCommGrpCat.{u}}
    {F : Y.Sheaf AddCommGrpCat.{u}} {E : X.Sheaf AddCommGrpCat.{u}}
    (φ : G ⟶ (Sheaf.pushforward AddCommGrpCat.{u} g).obj F)
    (ψ : F ⟶ (Sheaf.pushforward AddCommGrpCat.{u} f).obj E) :
    ((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (f ≫ g)).homEquiv G E).symm
        (φ ≫ (Sheaf.pushforward AddCommGrpCat.{u} g).map ψ) =
      (pullbackCompIso f g).inv.app G ≫ (Sheaf.pullback AddCommGrpCat.{u} f).map
        (((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g).homEquiv G F).symm φ) ≫
        ((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).homEquiv F E).symm ψ := by
  let adjf := Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  let adjg := Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g
  let adj := Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (f ≫ g)
  -- `f⁻¹ g⁻¹ ≅ (f ≫ g)⁻¹` is conjugate to `(f ≫ g)_* ≅ g_* f_*`, the identity on sections.
  have hσ : (conjugateEquiv (adjg.comp adjf) adj (pullbackCompIso f g).inv).app E =
      𝟙 ((Sheaf.pushforward AddCommGrpCat.{u} (f ≫ g)).obj E) := by
    refine (congrArg (·.app E) (Functor.conjugateEquiv_sheafPullbackComp'_inv
      (Opens.mapComp f g).symm AddCommGrpCat.{u} (Opens.grothendieckTopology Z)
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))).trans ?_
    ext U : 3
    exact (Functor.sheafPushforwardContinuousComp'_hom_app_hom_app ..).trans (E.obj.map_id _)
  refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_
    (Adjunction.homEquiv_conjugateEquiv (adjg.comp adjf) adj (pullbackCompIso f g).inv _))
  refine Eq.trans ?_ (congrArg (_ ≫ ·) hσ).symm
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine Eq.trans ?_ (DFunLike.congr_fun
    (congrFun₂ (Adjunction.comp_homEquiv adjg adjf) G E) _).symm
  refine Eq.trans ?_ (congrArg (adjg.homEquiv _ _) (adjf.homEquiv_naturality_left _ _)).symm
  rw [Equiv.apply_symm_apply, adjg.homEquiv_naturality_right, Equiv.apply_symm_apply]
  -- The two sides only differ in writing the target as `(f ≫ g)_* E` or as `g_* f_* E`.
  rfl

/-- **Functoriality of `cohomologyComap`: composition.** Pulling back along `g : Y ⟶ Z` and
`φ : G ⟶ g_* F`, and then along `f : X ⟶ Y` and `ψ : F ⟶ f_* E`, is pulling back along `f ≫ g`
and `φ ≫ g_* ψ`. The direct image `(f ≫ g)_* E` is `g_* f_* E` by definition
(`TopCat.Sheaf.pushforward_obj_of_eq_comp`). -/
theorem cohomologyComap_cohomologyComap {G : Z.Sheaf AddCommGrpCat.{u}}
    {F : Y.Sheaf AddCommGrpCat.{u}} {E : X.Sheaf AddCommGrpCat.{u}}
    (φ : G ⟶ (Sheaf.pushforward AddCommGrpCat.{u} g).obj F)
    (ψ : F ⟶ (Sheaf.pushforward AddCommGrpCat.{u} f).obj E) (n : ℕ)
    (x : CategoryTheory.Sheaf.H G n) :
    f.cohomologyComap ψ n (g.cohomologyComap φ n x) =
      (f ≫ g).cohomologyComap (F := E)
        (φ ≫ (Sheaf.pushforward AddCommGrpCat.{u} g).map ψ) n x := by
  rw [cohomologyComap_apply, cohomologyComap_apply, cohomologyComap_apply,
    CategoryTheory.Sheaf.H.pullback_naturality]
  refine (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm.trans ?_
  refine Eq.trans ?_
    (congrArg (CategoryTheory.Sheaf.H.map · n _) (homEquiv_symm_comp_map f g φ ψ)).symm
  refine Eq.trans (congrArg _ ?_) (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm
  exact (CategoryTheory.Sheaf.H.map_sheafPullbackComp'_inv_app_pullback
    (Opens.mapComp f g).symm G n x).symm

end Comp

end TopCat.Hom
