/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution.Pullback.Comap
public import TauCeti.Topology.Sheaves.Cohomology.Comap

/-!
# The linear pullback on the cohomology of sheaves of modules on spaces

Let `f : X ⟶ Y` be a continuous map, `G` a sheaf of `R`-modules on `Y` and `F` one on `X`. A
morphism `φ : G ⟶ f_* F` of sheaves of `R`-modules induces an `R`-linear map `Hⁿ(Y, G) → Hⁿ(X, F)`.
Here the cohomology of a space is `CategoryTheory.Sheaf.H'` of the underlying abelian sheaf over the
open subset `⊤`, which has the `R`-module structure `CategoryTheory.Sheaf.cohomologyModule`. The map
is `CategoryTheory.Sheaf.H'.comapLinear` for the inverse image functor on open subsets, since the
inverse image of `⊤` is `⊤` by definition. Under the identification of `CategoryTheory.Sheaf.H'`
over `⊤` with `CategoryTheory.Sheaf.H` it is the additive map `TopCat.Hom.cohomologyComap`.

## Main declarations

* `TopCat.Hom.cohomologyComapLinear`: the linear map induced by `φ : G ⟶ f_* F`. It is natural in
  the two sheaves (`cohomologyComapLinear_cohomologyMapLinear`,
  `cohomologyMapLinear_cohomologyComapLinear`) and functorial in the map of spaces
  (`cohomologyComapLinear_id`, `cohomologyComapLinear_cohomologyComapLinear`). In degree zero it is
  the map `φ` on global sections (`cohomologyZeroSectionsLinearEquiv_cohomologyComapLinear`).
* `TopCat.Hom.cohomologyPresheafObjIsoH_hom_cohomologyComapLinear`: the comparison with
  `TopCat.Hom.cohomologyComap`.
* `TopCat.Hom.cohomologyComapLinear_resolutionClassLinear`: its value on the class of a closed
  global section of a resolution.

## References

* The Stacks project, [Tag 01F7](https://stacks.math.columbia.edu/tag/01F7).
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u w

namespace TopCat.Hom

-- Instance search finds the instances on `X` and on `Y`, but not on a space that is written as
-- `TopCat.of M`. They are variables so that the results apply to such spaces.
variable {X Y : TopCat.{u}} (f : X ⟶ Y) {R : Type w} [CommRing R]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u}]
  [HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})]
  [(Opens.grothendieckTopology X).HasSheafCompose (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})]
  [(Opens.grothendieckTopology Y).HasSheafCompose (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})]
  {G G' : Y.Sheaf (ModuleCat.{u} R)} {F F' : X.Sheaf (ModuleCat.{u} R)}

/-- The `R`-linear map `Hⁿ(Y, G) → Hⁿ(X, F)` on cohomology induced by a continuous map `f : X ⟶ Y`
and a morphism `φ : G ⟶ f_* F` of sheaves of `R`-modules. -/
def cohomologyComapLinear (φ : G ⟶ (Sheaf.pushforward (ModuleCat.{u} R) f).obj F) (n : ℕ) :
    ((sheafCompose (Opens.grothendieckTopology Y)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj G).H'.{u} n (⊤ : Opens Y) →ₗ[R]
    ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).H'.{u} n (⊤ : Opens X) :=
  CategoryTheory.Sheaf.H'.comapLinear (Opens.map f) φ n ⊤

/-- The linear pullback is `CategoryTheory.Sheaf.H'.comapLinear` for the inverse image functor on
open subsets. -/
lemma cohomologyComapLinear_eq_comapLinear
    (φ : G ⟶ (Sheaf.pushforward (ModuleCat.{u} R) f).obj F) (n : ℕ) :
    f.cohomologyComapLinear φ n = CategoryTheory.Sheaf.H'.comapLinear (Opens.map f) φ n ⊤ :=
  (rfl)

/-- Changing the coefficients on `Y` by `α : G' ⟶ G` before pulling back along `φ` is pulling back
along `α ≫ φ`. -/
lemma cohomologyComapLinear_cohomologyMapLinear (α : G' ⟶ G)
    (φ : G ⟶ (Sheaf.pushforward (ModuleCat.{u} R) f).obj F) (n : ℕ)
    (x : ((sheafCompose (Opens.grothendieckTopology Y)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj G').H'.{u} n (⊤ : Opens Y)) :
    f.cohomologyComapLinear φ n (CategoryTheory.Sheaf.cohomologyMapLinear α n ⊤ x) =
      f.cohomologyComapLinear (α ≫ φ) n x :=
  LinearMap.congr_fun
    (CategoryTheory.Sheaf.H'.comapLinear_comp_cohomologyMapLinear (Opens.map f) α φ n ⊤) x

/-- Changing the coefficients on `X` by `β : F ⟶ F'` after pulling back along `φ` is pulling back
along `φ ≫ f_* β`. -/
lemma cohomologyMapLinear_cohomologyComapLinear
    (φ : G ⟶ (Sheaf.pushforward (ModuleCat.{u} R) f).obj F) (β : F ⟶ F') (n : ℕ)
    (x : ((sheafCompose (Opens.grothendieckTopology Y)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj G).H'.{u} n (⊤ : Opens Y)) :
    CategoryTheory.Sheaf.cohomologyMapLinear β n ⊤ (f.cohomologyComapLinear φ n x) =
      f.cohomologyComapLinear (φ ≫ (Sheaf.pushforward (ModuleCat.{u} R) f).map β) n x :=
  LinearMap.congr_fun
    (CategoryTheory.Sheaf.H'.cohomologyMapLinear_comp_comapLinear (Opens.map f) φ β n ⊤) x

/-- In degree zero, the linear pullback is the map `φ` on global sections. -/
lemma cohomologyZeroSectionsLinearEquiv_cohomologyComapLinear
    (φ : G ⟶ (Sheaf.pushforward (ModuleCat.{u} R) f).obj F)
    (x : ((sheafCompose (Opens.grothendieckTopology Y)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj G).H'.{u} 0 (⊤ : Opens Y)) :
    CategoryTheory.Sheaf.cohomologyZeroSectionsLinearEquiv F (⊤ : Opens X)
        (f.cohomologyComapLinear φ 0 x) =
      φ.hom.app (op ⊤) (CategoryTheory.Sheaf.cohomologyZeroSectionsLinearEquiv G ⊤ x) :=
  CategoryTheory.Sheaf.H'.cohomologyZeroSectionsLinearEquiv_comapLinear (Opens.map f) φ ⊤ x

/-- Under the identification of the cohomology over `⊤` with the cohomology of the space, the linear
pullback is `TopCat.Hom.cohomologyComap` for the underlying abelian sheaves. -/
theorem cohomologyPresheafObjIsoH_hom_cohomologyComapLinear
    (φ : G ⟶ (Sheaf.pushforward (ModuleCat.{u} R) f).obj F) (n : ℕ)
    (x : ((sheafCompose (Opens.grothendieckTopology Y)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj G).H'.{u} n (⊤ : Opens Y)) :
    (((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).cohomologyPresheafObjIsoH n
        (isTerminalTop (α := Opens X))).hom (f.cohomologyComapLinear φ n x) =
      f.cohomologyComap ((Opens.map f).forgetPushforwardMap φ) n
        ((((sheafCompose (Opens.grothendieckTopology Y)
          (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj G).cohomologyPresheafObjIsoH n
            (isTerminalTop (α := Opens Y))).hom x) := by
  rw [cohomologyComapLinear_eq_comapLinear]
  refine (congrArg (((sheafCompose (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).cohomologyPresheafObjIsoH n
      (isTerminalTop (α := Opens X))).hom
    (CategoryTheory.Sheaf.H'.comapLinear_apply (Opens.map f) φ n ⊤ x)).trans ?_
  -- the inverse image of `⊤` is `⊤`, by definition
  refine (CategoryTheory.Sheaf.cohomologyPresheafObjIsoH_hom_comap (Opens.map f)
    (isTerminalTop (α := Opens Y)) (isTerminalTop (α := Opens X)) _ n x).trans ?_
  -- `Sheaf.pullbackPushforwardAdjunction` is `Functor.sheafAdjunctionContinuous` for `Opens.map f`,
  -- by definition
  refine (CategoryTheory.Sheaf.H.map_homEquiv_symm_pullback
    (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f) _ _ _).trans ?_
  exact (cohomologyComap_apply f _ n _).symm

/-- **Functoriality of the linear pullback: the identity.** Pulling back along the identity of `X`
and `φ : G ⟶ F` is the map induced by `φ`. The direct image of `F` along `𝟙 X` is `F` itself, by
definition (`TopCat.Sheaf.pushforward_obj_of_eq_id`), so `φ` is also a morphism to it. -/
@[simp]
theorem cohomologyComapLinear_id {F G : X.Sheaf (ModuleCat.{u} R)} (φ : G ⟶ F) (n : ℕ)
    (x : ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj G).H'.{u} n (⊤ : Opens X)) :
    (𝟙 X : X ⟶ X).cohomologyComapLinear (F := F) φ n x =
      CategoryTheory.Sheaf.cohomologyMapLinear φ n ⊤ x := by
  let φ' := (sheafCompose (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).map φ
  refine (ConcreteCategory.bijective_of_isIso (((sheafCompose (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).cohomologyPresheafObjIsoH n
      (isTerminalTop (α := Opens X))).hom).injective ?_
  refine (cohomologyPresheafObjIsoH_hom_cohomologyComapLinear (𝟙 X) (F := F) φ n x).trans ?_
  refine (cohomologyComap_id φ' n _).trans ?_
  rw [CategoryTheory.Sheaf.cohomologyMapLinear_apply]
  exact congr($((CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH _ n
    (isTerminalTop (α := Opens X))).hom.naturality φ') x).symm

/-- **Functoriality of the linear pullback: composition.** Pulling back along `g : Y ⟶ Z` and
`φ : H ⟶ g_* G`, and then along `f : X ⟶ Y` and `ψ : G ⟶ f_* F`, is pulling back along `f ≫ g` and
`φ ≫ g_* ψ`. The direct image `(f ≫ g)_* F` is `g_* f_* F` by definition
(`TopCat.Sheaf.pushforward_obj_of_eq_comp`). -/
theorem cohomologyComapLinear_cohomologyComapLinear {Z : TopCat.{u}} (g : Y ⟶ Z)
    [HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{u}]
    [HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u})]
    [(Opens.grothendieckTopology Z).HasSheafCompose (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})]
    {H : Z.Sheaf (ModuleCat.{u} R)} (φ : H ⟶ (Sheaf.pushforward (ModuleCat.{u} R) g).obj G)
    (ψ : G ⟶ (Sheaf.pushforward (ModuleCat.{u} R) f).obj F) (n : ℕ)
    (x : ((sheafCompose (Opens.grothendieckTopology Z)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj H).H'.{u} n (⊤ : Opens Z)) :
    f.cohomologyComapLinear ψ n (g.cohomologyComapLinear φ n x) =
      (f ≫ g).cohomologyComapLinear (F := F)
        (φ ≫ (Sheaf.pushforward (ModuleCat.{u} R) g).map ψ) n x := by
  refine (ConcreteCategory.bijective_of_isIso (((sheafCompose (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).cohomologyPresheafObjIsoH n
      (isTerminalTop (α := Opens X))).hom).injective ?_
  refine (cohomologyPresheafObjIsoH_hom_cohomologyComapLinear f ψ n _).trans ?_
  refine (congrArg _ (cohomologyPresheafObjIsoH_hom_cohomologyComapLinear g φ n x)).trans ?_
  refine (cohomologyComap_cohomologyComap f g _ _ n _).trans ?_
  refine Eq.trans ?_ (cohomologyPresheafObjIsoH_hom_cohomologyComapLinear (f ≫ g) (F := F)
    (φ ≫ (Sheaf.pushforward (ModuleCat.{u} R) g).map ψ) n x).symm
  -- forgetting the module structures commutes with direct images by definition
  exact congrArg (fun χ ↦ (f ≫ g).cohomologyComap χ n _)
    ((sheafCompose (Opens.grothendieckTopology Z)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).map_comp φ
        ((Sheaf.pushforward (ModuleCat.{u} R) g).map ψ)).symm

/-- **The linear pullback on classes of closed sections.** Let `A` and `B` be resolutions of `G` and
`F`, and let the morphisms `Ψ i : Aⁱ ⟶ f_* Bⁱ` commute with the differentials and extend
`φ : G ⟶ f_* F`. Then the pullback along `φ` sends the class of a global section `s` of `Aⁿ` killed
by the differential to the class of its image in the global sections of `Bⁿ`. -/
theorem cohomologyComapLinear_resolutionClassLinear
    [(sheafCompose (Opens.grothendieckTopology Y)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).PreservesHomology]
    [(sheafCompose (Opens.grothendieckTopology X)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).PreservesHomology]
    {A : CochainComplex (Y.Sheaf (ModuleCat.{u} R)) ℕ}
    {B : CochainComplex (X.Sheaf (ModuleCat.{u} R)) ℕ}
    (ι : G ⟶ A.X 0) [Mono ι] (hι : ι ≫ A.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (A.d 0 1) hι).Exact) (hA : ∀ j, A.ExactAt (j + 1))
    (κ : F ⟶ B.X 0) [Mono κ] (hκ : κ ≫ B.d 0 1 = 0)
    (hκ' : (ShortComplex.mk κ (B.d 0 1) hκ).Exact) (hB : ∀ j, B.ExactAt (j + 1))
    {φ : G ⟶ (Sheaf.pushforward (ModuleCat.{u} R) f).obj F}
    (Ψ : ∀ i, A.X i ⟶ (Sheaf.pushforward (ModuleCat.{u} R) f).obj (B.X i))
    (hΨ : ∀ i, A.d i (i + 1) ≫ Ψ (i + 1) =
      Ψ i ≫ (Sheaf.pushforward (ModuleCat.{u} R) f).map (B.d i (i + 1)))
    (hφ : ι ≫ Ψ 0 = φ ≫ (Sheaf.pushforward (ModuleCat.{u} R) f).map κ) {n : ℕ}
    (s : LinearMap.ker ((A.d n (n + 1)).hom.app (op ⊤)).hom) :
    f.cohomologyComapLinear φ n
        (CategoryTheory.Sheaf.H'.resolutionClassLinear ι hι hι' hA ⊤ n s) =
      CategoryTheory.Sheaf.H'.resolutionClassLinear κ hκ hκ' hB ⊤ n
        ⟨(Ψ n).hom.app (op ⊤) s.val,
          (Opens.map f).d_hom_app_hom_app_eq_zero (CochainComplex.ofHom Ψ hΨ) s.property⟩ :=
  CategoryTheory.Sheaf.H'.comapLinear_resolutionClassLinear (Opens.map f) ι hι hι' hA κ hκ hκ' hB
    (CochainComplex.ofHom Ψ hΨ) hφ s

end TopCat.Hom
