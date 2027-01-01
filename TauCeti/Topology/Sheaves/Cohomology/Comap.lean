/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution.Pullback.Map
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.Topology.Sheaves.Functors
import TauCeti.Algebra.Homology.Adjunction
import TauCeti.CategoryTheory.Sites.Limits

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
* `TopCat.Hom.constantSheafComap`: the pullback `A_Y ⟶ f_* A_X` of constants.
* `TopCat.Hom.cohomologyComap_resolutionClass`: on classes of global sections of resolutions of `G`
  and `F`, `cohomologyComap` is given by any chain map lifting `φ`.
-/

public noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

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
      φ.hom.app (op ⊤) (CategoryTheory.Sheaf.H.equiv₀ G isTerminalTop x) := by
  rw [cohomologyComap_apply]
  -- `Sheaf.pullbackPushforwardAdjunction` is `Functor.sheafAdjunctionContinuous` for `Opens.map f`,
  -- and `f⁻¹ ⊤` is `⊤`, both by definition.
  exact (CategoryTheory.Sheaf.H.equiv₀_lerayEdge_sheafAdjunctionContinuous (Opens.map f)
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
  rw [cohomologyComap_apply, cohomologyComap_apply]
  exact CategoryTheory.Sheaf.H.lerayEdge_map_δ _ _ hS hT ψ n₀ n₁ h x

/-- **Functoriality of `cohomologyComap`: the identity.** Pulling back along the identity of `X`
and `φ : G ⟶ F` is the map induced by `φ`. The direct image of `F` along `𝟙 X` is `F` itself, by
definition (`TopCat.Sheaf.pushforward_obj_of_eq_id`), so `φ` is also a morphism to it. -/
@[simp]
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
  let adjf := Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  let adjg := Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g
  let adj := Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (f ≫ g)
  let cf := ((Opens.map f).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) (AddCommGrpCat.of (ULift ℤ))).inv
  let cg := ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology Z) (Opens.grothendieckTopology Y) (AddCommGrpCat.of (ULift ℤ))).inv
  let c := ((Opens.map (f ≫ g)).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology Z) (Opens.grothendieckTopology X) (AddCommGrpCat.of (ULift ℤ))).inv
  let E' := (Sheaf.pushforward AddCommGrpCat.{u} f).obj E
  -- By naturality in the coefficients, it suffices to compose the edge maps of `g` and of `f`.
  have key (y : CategoryTheory.Sheaf.H ((Sheaf.pushforward AddCommGrpCat.{u} g).obj E') n) :
      CategoryTheory.Sheaf.H.lerayEdge adjf cf E n
          (CategoryTheory.Sheaf.H.lerayEdge adjg cg E' n y) =
        CategoryTheory.Sheaf.H.lerayEdge adj c E n y :=
    calc
      _ = CategoryTheory.Sheaf.H.lerayEdge (adjg.comp adjf)
            (cf ≫ (Sheaf.pullback AddCommGrpCat.{u} f).map cg) E n y :=
        (CategoryTheory.Sheaf.H.lerayEdge_comp_apply adjg cg adjf cf E n y).symm
      _ = CategoryTheory.Sheaf.H.map ((adjg.comp adjf).counit.app E) n
            (CategoryTheory.Sheaf.H.pullback _ cf _ n
              (CategoryTheory.Sheaf.H.pullback _ cg _ n y)) :=
        (CategoryTheory.Sheaf.H.lerayEdge_apply _ _ _).trans
          (congrArg _ (CategoryTheory.Sheaf.H.pullback_comp_apply _ cg _ cf _ n y))
      _ = CategoryTheory.Sheaf.H.map ((adjg.comp adjf).counit.app E) n
            (CategoryTheory.Sheaf.H.map
              ((Sheaf.pullbackCompIsoOfEq _ (Eq.refl (f ≫ g))).inv.app _) n
              (CategoryTheory.Sheaf.H.pullback _ c _ n y)) := by
        rw [Sheaf.pullbackCompIsoOfEq_eq]
        exact congrArg _ (CategoryTheory.Sheaf.H.map_sheafPullbackComp'_inv_app_pullback
          ((Opens.mapComp f g).symm ≪≫ Opens.mapIso _ _ rfl) _ n y).symm
      _ = CategoryTheory.Sheaf.H.map (adj.counit.app E) n
            (CategoryTheory.Sheaf.H.pullback _ c _ n y) :=
        (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm.trans
          (congrArg (CategoryTheory.Sheaf.H.map · n _)
            (Sheaf.pullbackCompIsoOfEq_inv_app_comp_counit_app AddCommGrpCat.{u} f g E))
      _ = CategoryTheory.Sheaf.H.lerayEdge adj c E n y :=
        (CategoryTheory.Sheaf.H.lerayEdge_apply _ _ _).symm
  rw [cohomologyComap_apply f, cohomologyComap_apply (f ≫ g), map_cohomologyComap]
  exact (congrArg _ (cohomologyComap_apply _ _ _ _)).trans (key _)

/-! ### Constant sheaves -/

/-- **Pullback of constants** along a continuous map `f : X ⟶ Y`: the morphism `A_Y ⟶ f_* A_X` of
constant sheaves sending the constant `a` on `U` to the constant `a` on `f⁻¹ U`
(`TopCat.Hom.constantSheafComap_hom_app_toSheafify_app`). It is adjoint to the isomorphism
`f⁻¹ A_Y ≅ A_X`. With `TopCat.Hom.cohomologyComap` it gives the pullback
`Hⁿ(Y, A) → Hⁿ(X, A)`. -/
def constantSheafComap (A : AddCommGrpCat.{u}) :
    (constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj A ⟶
      (Sheaf.pushforward AddCommGrpCat.{u} f).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj A) :=
  (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).homEquiv _ _
    ((Opens.map f).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) A).hom

/-- On the constant presheaves, `TopCat.Hom.constantSheafComap` is the identity of `A`. -/
theorem toSheafify_comp_constantSheafComap_hom (A : AddCommGrpCat.{u}) :
    toSheafify (Opens.grothendieckTopology Y) ((Functor.const _).obj A) ≫
        (f.constantSheafComap A).hom =
      Functor.whiskerLeft (Opens.map f).op
        (toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj A)) := by
  rw [constantSheafComap, Functor.sheafPullbackConstantSheafIso_hom]
  exact (Functor.homEquiv_sheafPullbackConstantSheafHom (Opens.map f) AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) A)

/-- `TopCat.Hom.constantSheafComap` sends the constant `a` on `U` to the constant `a` on `f⁻¹ U`. -/
theorem constantSheafComap_hom_app_toSheafify_app (A : AddCommGrpCat.{u}) (U : Opens Y) (a : A) :
    (f.constantSheafComap A).hom.app (op U)
        ((toSheafify (Opens.grothendieckTopology Y) ((Functor.const _).obj A)).app (op U) a) =
      (toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj A)).app
        (op ((Opens.map f).obj U)) a :=
  congr($(f.toSheafify_comp_constantSheafComap_hom A).app (op U) a)

/-- Pullback of constants is natural in the group of constants. -/
@[reassoc]
theorem constantSheaf_map_comp_constantSheafComap {A B : AddCommGrpCat.{u}} (g : A ⟶ B) :
    (constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).map g ≫
        f.constantSheafComap B =
      f.constantSheafComap A ≫ (Sheaf.pushforward AddCommGrpCat.{u} f).map
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map g) := by
  refine constantSheaf_hom_ext _ ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    toSheafify_comp_constantSheaf_map_hom_assoc, toSheafify_comp_constantSheafComap_hom,
    ← Category.assoc, toSheafify_comp_constantSheafComap_hom]
  exact (congrArg (Functor.whiskerLeft (Opens.map f).op)
    (toSheafify_comp_constantSheaf_map_hom (J := Opens.grothendieckTopology X) g)).symm

/-! ### Classes of sections of a resolution -/

section ResolutionClass

variable {K : CochainComplex (Y.Sheaf AddCommGrpCat.{u}) ℕ}
  {L : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℕ}
  (ι : G ⟶ K.X 0) [Mono ι] (hι : ι ≫ K.d 0 1 = 0)
  (hι' : (ShortComplex.mk ι (K.d 0 1) hι).Exact) (hK : ∀ j, K.ExactAt (j + 1))
  (ι' : F ⟶ L.X 0) [Mono ι'] (hι₁ : ι' ≫ L.d 0 1 = 0)
  (hι₁' : (ShortComplex.mk ι' (L.d 0 1) hι₁).Exact) (hL : ∀ j, L.ExactAt (j + 1))
  {φ : G ⟶ (Sheaf.pushforward AddCommGrpCat.{u} f).obj F}
  (Ψ : K ⟶ ((Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex _).obj L)
  (hΨ : ι ≫ Ψ.f 0 = φ ≫ (Sheaf.pushforward AddCommGrpCat.{u} f).map ι')

omit [Mono ι] [Mono ι'] in
/-- A chain map `Ψ : K ⟶ f_* L` sends a section of `Kⁿ` over `U` killed by the differential to a
section of `Lⁿ` over `f⁻¹ U` killed by the differential. -/
lemma d_hom_app_eq_zero_of_pushforward {n : ℕ} {U : Opens Y} (s : (K.X n).obj.obj (op U))
    (hs : (K.d n (n + 1)).hom.app (op U) s = 0) :
    (L.d n (n + 1)).hom.app (op ((Opens.map f).obj U)) ((Ψ.f n).hom.app (op U) s) = 0 := by
  have h := congr($(Ψ.comm n (n + 1)).hom.app (op U) s)
  rw [CategoryTheory.Sheaf.comp_hom_app_apply,
    CategoryTheory.Sheaf.comp_hom_app_apply, hs, map_zero] at h
  exact h

include hΨ in
/-- **Pullback of cohomology on classes of global sections.** Let `0 ⟶ G ⟶ K⁰ ⟶ K¹ ⟶ ⋯` and
`0 ⟶ F ⟶ L⁰ ⟶ L¹ ⟶ ⋯` be resolutions on `Y` and on `X`, and let the chain map `Ψ : K ⟶ f_* L`
lift `φ : G ⟶ f_* F`. Then the pullback `Hⁿ(Y, G) → Hⁿ(X, F)` along `φ` sends the class of a global
section `s` of `Kⁿ` killed by the differential to the class of its image under `Ψ`. -/
theorem cohomologyComap_resolutionClass {n : ℕ} (s : (K.X n).obj.obj (op ⊤))
    (hs : (K.d n (n + 1)).hom.app (op ⊤) s = 0) :
    f.cohomologyComap φ n ((CategoryTheory.Sheaf.cohomologyPresheafObjIsoH G n isTerminalTop).hom
        (CategoryTheory.Sheaf.H'.resolutionClass ι hι hι' hK ⊤ s hs)) =
      (CategoryTheory.Sheaf.cohomologyPresheafObjIsoH F n isTerminalTop).hom
        (CategoryTheory.Sheaf.H'.resolutionClass ι' hι₁ hι₁' hL ⊤
          ((Ψ.f n).hom.app (op ⊤) s) (d_hom_app_eq_zero_of_pushforward f Ψ s hs)) := by
  let adj := Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  let φ' := (adj.homEquiv G F).symm φ
  let ψ := ((adj.mapHomologicalComplex (ComplexShape.up ℕ)).homEquiv K L).symm Ψ
  have hf (i : ℕ) : ψ.f i = (adj.homEquiv _ _).symm (Ψ.f i) := by
    simp only [ψ, Adjunction.homEquiv_counit, HomologicalComplex.comp_f,
      Adjunction.mapHomologicalComplex_counit_app_f]
    -- `Functor.mapHomologicalComplex` applies the inverse image functor degreewise, by definition.
    rfl
  have hψ : (Sheaf.pullback AddCommGrpCat.{u} f).map ι ≫ ψ.f 0 = φ' ≫ ι' := by
    rw [hf]
    exact adj.homEquiv_naturality_right_square _ _ _ _ hΨ
  have ht : (ψ.f n).hom.app (op ⊤)
      (((Sheaf.pullback AddCommGrpCat.{u} f).obj (K.X n)).obj.map (𝟙 (⊤ : Opens X)).op
        ((adj.unit.app (K.X n)).hom.app (op ⊤) s)) = (Ψ.f n).hom.app (op ⊤) s := by
    have h := adj.homEquiv_unit (X := K.X n) (Y := L.X n) (f := ψ.f n)
    rw [hf, Equiv.apply_symm_apply] at h
    rw [op_id, CategoryTheory.Functor.map_id, hf]
    exact (congrArg (fun g ↦ g.hom.app (op ⊤) s) h).symm
  rw [cohomologyComap_apply]
  refine (CategoryTheory.Sheaf.H.map_homEquiv_symm_pullback adj _ φ _).symm.trans ?_
  refine (congrArg (CategoryTheory.Sheaf.H.map φ' n)
    (CategoryTheory.Sheaf.cohomologyPresheafObjIsoH_hom_pullback_sheafPullback (Opens.map f)
      isTerminalTop isTerminalTop G n _).symm).trans ?_
  refine (ConcreteCategory.congr_hom ((CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH
    (Opens.grothendieckTopology X) n isTerminalTop).hom.naturality φ') _).symm.trans ?_
  exact congrArg _ ((Opens.map f).cohomologyPresheafFunctor_map_app_pullback_resolutionClass
    ψ (𝟙 _) s hs ht ι hι hι' hK ι' hι₁ hι₁' hL hψ)

end ResolutionClass

end TopCat.Hom
