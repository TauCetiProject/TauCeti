/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.Sheaves.Cech.OpenSubspace
public import TauCeti.Topology.Sheaves.ExtensionByZero
import TauCeti.Topology.Compactness.Paracompact
import TauCeti.Topology.Sets.Opens
import TauCeti.Topology.Sheaves.Cech.Supports.Shrinking

/-!
# Čech cohomology with supports of an extension by zero

Let `U` be an open subset of a topological space `X`, let `F` be a sheaf on `U`, and let `j_! F`
be its extension by zero to `X` (`TopologicalSpace.Opens.extendByZero`). For a closed subset `S`
of `X` contained in `U`, with trace `S'` on `U`, the Čech cohomology of `X` with supports in `S`
of `j_! F` is the Čech cohomology of `U` with supports in `S'` of `F`:

`Hⁿ_S(X; j_! F) ≅ Hⁿ_S'(U; F)`

(`TopologicalSpace.Opens.supportedCechCohomologyExtendByZeroIso`), naturally in `S` and in `F`. By
excision (`TopologicalSpace.Opens.supportedCechCohomologyRestrictIso`) the left side is the Čech
cohomology of `U` with supports in `S'` of the restriction of `j_! F` to `U`, and that restriction
is `F` (`TopologicalSpace.Opens.extendByZeroCompSheafRestrictIso`).

When `X` is Hausdorff, reading extension by zero on Čech cohomology with compact supports
(`TopologicalSpace.Opens.compactSupportCechCohomologyExtend`) through `(j_! F)|_U ≅ F` gives the
map

`Hⁿ_c(U; F) ⟶ Hⁿ_c(X; j_! F)`

(`TopologicalSpace.Opens.compactSupportCechCohomologyExtendByZero`). On the classes supported in a
compact subset `K` of `U` it is the inverse of the isomorphism `Hⁿ_K(X; j_! F) ≅ Hⁿ_K(U; F)`
followed by the structure map of `K`. By Pardon's Lemma A.4.7 it is an isomorphism, for sheaves of
modules on a locally compact Hausdorff space
(`TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtendByZero`): the colimit defining the
target also runs over the compact subsets of `X` that are not contained in `U`, but since the
stalks of `j_! F` vanish outside `U`, the classes supported in such a compact subset, and their
vanishing, already live on a compact subset of `U`
(`TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtend`). The shrinking argument behind
this runs in a paracompact open neighborhood of the compact subset, here a σ-compact one; on a
paracompact Hausdorff space it runs in `X` itself
(`TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtendByZero_of_paracompactSpace`).

## Main definitions

* `TopologicalSpace.Opens.supportedCechCohomologyExtendByZeroIso`:
  `Hⁿ_S(X; j_! F) ≅ Hⁿ_S'(U; F)` for a closed subset `S` of `X` contained in `U`, with trace `S'`
  on `U`.
* `TopologicalSpace.Opens.compactSupportCechCohomologyExtendByZero`: the map
  `Hⁿ_c(U; F) ⟶ Hⁿ_c(X; j_! F)`, natural in `F`.

## Main results

* `TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtend`: on a locally compact
  Hausdorff space, extension by zero `Hⁿ_c(U; P|_U) ⟶ Hⁿ_c(X; P)` is an isomorphism for every
  sheaf of modules `P` whose stalks vanish outside `U`;
  `TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtend_of_paracompactSpace` is the same
  on a paracompact Hausdorff space, and both are cases of
  `TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtend_of_forall`, for a Hausdorff space
  in which every compact set has a paracompact open neighborhood.
* `TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtendByZero`: Pardon's Lemma A.4.7,
  `Hⁿ_c(U; F) ≅ Hⁿ_c(X; j_! F)` for a sheaf of modules `F` on an open subset `U` of a locally
  compact Hausdorff space `X`;
  `TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtendByZero_of_paracompactSpace` is
  the same on a paracompact Hausdorff space.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, arXiv:1309.2370v6, Appendix A,
  Definition A.4.3 and Lemma A.4.7.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite TauCeti.Topology

universe u v w

namespace TopologicalSpace.Opens

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasProducts.{u} A] [HasKernels A]
  [CategoryWithHomology A] [HasZeroObject A] {X : TopCat.{u}} (U : Opens X)
  [HasSheafify (Opens.grothendieckTopology X) A]
  [HasColimitsOfShape (PointOpenCover X) A]
  [HasColimitsOfShape (PointOpenCover ((Opens.toTopCat X).obj U)) A] (n : ℕ)
  {S : Closeds X} {S' : Closeds ((Opens.toTopCat X).obj U)}

/-- **Supports in `U` of an extension by zero.** For a closed subset `S` of `X` contained in an
open subset `U`, with trace `S'` on `U`, and a sheaf `F` on `U`, the Čech cohomology of `X` with
supports in `S` of the extension by zero `j_! F` is the Čech cohomology of `U` with supports in
`S'` of `F`, `Hⁿ_S(X; j_! F) ≅ Hⁿ_S'(U; F)`. -/
def supportedCechCohomologyExtendByZeroIso (hSU : (S : Set X) ⊆ U)
    (h : (S' : Set ((Opens.toTopCat X).obj U)) = U.inclusion' ⁻¹' S)
    (F : Sheaf (Opens.grothendieckTopology U) A) :
    ((supportedCechCohomology X A n).obj S).obj ((U.extendByZero A).obj F).obj ≅
      ((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).obj S').obj F.obj :=
  U.supportedCechCohomologyRestrictIso n S S' h _ hSU ≪≫
    ((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).obj S').mapIso
      ((sheafToPresheaf _ A).mapIso ((U.extendByZeroCompSheafRestrictIso A).app F))

/-- `supportedCechCohomologyExtendByZeroIso` is excision onto `U`, followed by the identification
of the restriction of `j_! F` to `U` with `F`. -/
theorem supportedCechCohomologyExtendByZeroIso_hom (hSU : (S : Set X) ⊆ U)
    (h : (S' : Set ((Opens.toTopCat X).obj U)) = U.inclusion' ⁻¹' S)
    (F : Sheaf (Opens.grothendieckTopology U) A) :
    (supportedCechCohomologyExtendByZeroIso U n hSU h F).hom =
      U.supportedCechCohomologyRestrict n S S' h _ ≫
        ((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).obj S').map
          ((sheafToPresheaf _ A).map ((U.extendByZeroCompSheafRestrictIso A).hom.app F)) :=
  U.supportedCechCohomologyRestrictIso_hom n S S' h _ hSU =≫ _

/-- The isomorphisms `Hⁿ_S(X; j_! F) ≅ Hⁿ_S'(U; F)` are compatible with the enlargements of
supports. -/
@[reassoc]
theorem supportedCechCohomology_map_app_comp_supportedCechCohomologyExtendByZeroIso_hom
    {T : Closeds X} {T' : Closeds ((Opens.toTopCat X).obj U)} (hST : S ≤ T) (hST' : S' ≤ T')
    (hSU : (S : Set X) ⊆ U) (hTU : (T : Set X) ⊆ U)
    (h : (S' : Set ((Opens.toTopCat X).obj U)) = U.inclusion' ⁻¹' S)
    (h' : (T' : Set ((Opens.toTopCat X).obj U)) = U.inclusion' ⁻¹' T)
    (F : Sheaf (Opens.grothendieckTopology U) A) :
    ((supportedCechCohomology X A n).map (homOfLE hST)).app ((U.extendByZero A).obj F).obj ≫
        (supportedCechCohomologyExtendByZeroIso U n hTU h' F).hom =
      (supportedCechCohomologyExtendByZeroIso U n hSU h F).hom ≫
        ((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).map (homOfLE hST')).app
          F.obj := by
  -- first enlarge the supports on `X` and restrict to `U`, then identify the restriction with `F`
  rw [supportedCechCohomologyExtendByZeroIso_hom, supportedCechCohomologyExtendByZeroIso_hom]
  exact (U.supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrict_assoc n S S' h _ h'
      (homOfLE hST) (homOfLE hST') _).trans
    ((_ ≫= (((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).map
      (homOfLE hST')).naturality _).symm).trans
      (Category.assoc _ _ _).symm)

/-- The isomorphisms `Hⁿ_S(X; j_! F) ≅ Hⁿ_S'(U; F)` are natural in the sheaf `F`. -/
@[reassoc]
theorem supportedCechCohomologyExtendByZeroIso_hom_naturality (hSU : (S : Set X) ⊆ U)
    (h : (S' : Set ((Opens.toTopCat X).obj U)) = U.inclusion' ⁻¹' S)
    {F G : Sheaf (Opens.grothendieckTopology U) A} (φ : F ⟶ G) :
    ((supportedCechCohomology X A n).obj S).map ((U.extendByZero A).map φ).hom ≫
        (supportedCechCohomologyExtendByZeroIso U n hSU h G).hom =
      (supportedCechCohomologyExtendByZeroIso U n hSU h F).hom ≫
        ((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).obj S').map φ.hom := by
  -- naturality of excision onto `U`, then of the identification of the restriction with `F`
  rw [supportedCechCohomologyExtendByZeroIso_hom, supportedCechCohomologyExtendByZeroIso_hom]
  have h₂ := ((((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).obj S').map_comp
      _ _).symm.trans (congrArg
        (fun ψ ↦ ((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).obj S').map
          ((sheafToPresheaf _ A).map ψ))
        ((U.extendByZeroCompSheafRestrictIso A).hom.naturality φ))).trans
    (((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).obj S').map_comp _ _)
  exact (U.supportedCechCohomologyRestrict_naturality_assoc n S S' h _
      ((U.extendByZero A).map φ).hom _).trans
    ((_ ≫= h₂).trans (Category.assoc _ _ _).symm)

variable [T2Space X] [HasColimitsOfShape (Compacts X) A]
  [HasColimitsOfShape (Compacts ((Opens.toTopCat X).obj U)) A]

/-- The map `Hⁿ_c(U; F) ⟶ Hⁿ_c(X; j_! F)` from the Čech cohomology of `U` with compact supports
of a sheaf `F` to that of its extension by zero: extension by zero on Čech cohomology with compact
supports, `TopologicalSpace.Opens.compactSupportCechCohomologyExtend`, read through the unit
`F ≅ (j_! F)|_U` (`TopologicalSpace.Opens.extendByZeroCompSheafRestrictIso_inv_app`). -/
def compactSupportCechCohomologyExtendByZero (F : Sheaf (Opens.grothendieckTopology U) A) :
    (compactSupportCechCohomology ((Opens.toTopCat X).obj U) A n).obj F.obj ⟶
      (compactSupportCechCohomology X A n).obj ((U.extendByZero A).obj F).obj :=
  (compactSupportCechCohomology ((Opens.toTopCat X).obj U) A n).map
      ((sheafToPresheaf _ A).map ((U.extendByZeroCompSheafRestrictIso A).inv.app F)) ≫
    U.compactSupportCechCohomologyExtend n ((U.extendByZero A).obj F).obj

/-- On the classes supported in a compact subset `K` of `U`, the map `Hⁿ_c(U; F) ⟶ Hⁿ_c(X; j_! F)`
is the inverse of the isomorphism `Hⁿ_K(X; j_! F) ≅ Hⁿ_K(U; F)` followed by the structure map of
the compact subset `K` of `X`. -/
@[reassoc (attr := simp)]
theorem compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtendByZero
    (K : Compacts ((Opens.toTopCat X).obj U)) (F : Sheaf (Opens.grothendieckTopology U) A) :
    (compactSupportCechCohomologyι ((Opens.toTopCat X).obj U) A n K).app F.obj ≫
        compactSupportCechCohomologyExtendByZero U n F =
      (supportedCechCohomologyExtendByZeroIso U n
          (S := (K.map U.inclusion' (map_continuous _)).toCloseds) (S' := K.toCloseds)
          (U.compacts_map_inclusion'_subset K) (U.preimage_inclusion'_compacts_map K).symm
          F).inv ≫
        (compactSupportCechCohomologyι X A n (K.map U.inclusion' (map_continuous _))).app _ := by
  -- the inverse of `Hⁿ_K(X; j_! F) ≅ Hⁿ_K(U; F)` is the unit followed by the inverse of excision
  have key : (supportedCechCohomologyExtendByZeroIso U n
        (S := (K.map U.inclusion' (map_continuous _)).toCloseds) (S' := K.toCloseds)
        (U.compacts_map_inclusion'_subset K) (U.preimage_inclusion'_compacts_map K).symm F).inv =
      ((supportedCechCohomology _ A n).obj K.toCloseds).map
          ((sheafToPresheaf _ A).map ((U.extendByZeroCompSheafRestrictIso A).inv.app F)) ≫
        (U.supportedCechCohomologyRestrictIso n (K.map U.inclusion' (map_continuous _)).toCloseds
          K.toCloseds (U.preimage_inclusion'_compacts_map K).symm ((U.extendByZero A).obj F).obj
          (U.compacts_map_inclusion'_subset K)).inv :=
    Iso.trans_inv _ _
  exact ((compactSupportCechCohomologyι _ A n K).naturality_assoc _ _).symm.trans
    ((_ ≫= U.compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtend n _ K).trans
      ((Category.assoc _ _ _).symm.trans (key.symm =≫ _)))

/-- The map `Hⁿ_c(U; F) ⟶ Hⁿ_c(X; j_! F)` is natural in the sheaf `F`. -/
@[reassoc]
theorem compactSupportCechCohomologyExtendByZero_naturality
    {F G : Sheaf (Opens.grothendieckTopology U) A} (φ : F ⟶ G) :
    (compactSupportCechCohomology ((Opens.toTopCat X).obj U) A n).map φ.hom ≫
        compactSupportCechCohomologyExtendByZero U n G =
      compactSupportCechCohomologyExtendByZero U n F ≫
        (compactSupportCechCohomology X A n).map ((U.extendByZero A).map φ).hom := by
  -- the naturality of the unit, then that of extension by zero on compact supports
  have h₁ : φ.hom ≫ (sheafToPresheaf _ A).map ((U.extendByZeroCompSheafRestrictIso A).inv.app G) =
      (sheafToPresheaf _ A).map ((U.extendByZeroCompSheafRestrictIso A).inv.app F) ≫
        Functor.whiskerLeft U.isOpenEmbedding.isOpenMap.functor.op ((U.extendByZero A).map φ).hom :=
    -- the naturality square of the unit, mapped to presheaves. Its right factor is
    -- `(U.sheafRestrict.map ((U.extendByZero A).map φ)).hom`, which is by definition the
    -- whiskering above: `Opens.sheafRestrict` is `Functor.sheafPushforwardContinuous` along
    -- `U.isOpenEmbedding.isOpenMap.functor`, and Mathlib only states this componentwise
    -- (`TopologicalSpace.Opens.sheafRestrict_map_hom_app`), not for the whole transformation.
    -- This is also the form `compactSupportCechCohomologyExtend_naturality` takes below.
    congrArg (sheafToPresheaf _ A).map ((U.extendByZeroCompSheafRestrictIso A).inv.naturality φ)
  exact ((compactSupportCechCohomology _ A n).map_comp_assoc _ _ _).symm.trans <|
    (congrArg (fun ψ ↦ (compactSupportCechCohomology _ A n).map ψ ≫
      U.compactSupportCechCohomologyExtend n ((U.extendByZero A).obj G).obj) h₁).trans <|
    ((compactSupportCechCohomology _ A n).map_comp_assoc _ _ _).trans <|
    (_ ≫= U.compactSupportCechCohomologyExtend_naturality n _ ((U.extendByZero A).map φ).hom).trans
      (Category.assoc _ _ _).symm

section ModuleCat

variable {R : Type u} [Ring R]

omit [T2Space X] in
/-- On a paracompact space, the whole space is a paracompact open neighborhood of every set. -/
theorem _root_.TopologicalSpace.Compacts.exists_paracompactSpace_of_paracompactSpace
    [ParacompactSpace X] (K : Compacts X) :
    ∃ W : Opens X, (K : Set X) ⊆ W ∧ ParacompactSpace W :=
  ⟨⊤, fun _ _ ↦ trivial,
    (isClosed_univ (X := X)).isClosedEmbedding_subtypeVal.paracompactSpace⟩

/-- In a locally compact Hausdorff space, every compact set has a paracompact open neighborhood. -/
theorem _root_.TopologicalSpace.Compacts.exists_paracompactSpace_of_locallyCompactSpace
    [LocallyCompactSpace X] (K : Compacts X) :
    ∃ W : Opens X, (K : Set X) ⊆ W ∧ ParacompactSpace W :=
  let ⟨V, hV, hKV, hpc⟩ := K.isCompact.exists_isOpen_paracompactSpace_superset
  ⟨⟨V, hV⟩, hKV, hpc⟩

section Extend

variable (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R)
  (hP : Presheaf.IsSheaf (Opens.grothendieckTopology X) P)
  (hU : ∀ x ∉ U, IsZero (TopCat.Presheaf.stalk P x))

include hP hU

/-- Extension by zero is injective on Čech cohomology with compact supports, for a sheaf whose
stalks vanish off `U`: a class with supports in a compact `K` of `U` whose extension by zero
vanishes already vanishes with supports in some compact `K₂` of `X`, hence, shrinking the
vanishing away from `X ∖ U`, with supports in a compact of `U`. -/
private theorem compactSupportCechCohomologyExtend_injective
    (hX : ∀ K : Compacts X, ∃ W : Opens X, (K : Set X) ⊆ W ∧ ParacompactSpace W) :
    Function.Injective (U.compactSupportCechCohomologyExtend n P) := by
  refine (injective_iff_map_eq_zero (U.compactSupportCechCohomologyExtend n P).hom).2 fun z hz ↦ ?_
  let ρ (K : Compacts ((Opens.toTopCat X).obj U)) :=
    U.supportedCechCohomologyRestrictIso n (K.map U.inclusion' (map_continuous _)).toCloseds
      K.toCloseds (U.preimage_inclusion'_compacts_map K).symm P (U.compacts_map_inclusion'_subset K)
  obtain ⟨K, w, rfl⟩ := Concrete.isColimit_exists_rep _
    (isColimitCompactSupportCechCohomologyCocone _ (ModuleCat.{u} R) n _) z
  -- the leg of the colimit cocone at `K` is the structure map of `K`, and the extension by zero of
  -- the class of `w` is the class of the corresponding class with supports in `K` read in `X`
  -- `compactSupportCechCohomologyCocone_ι_app` cannot be used here, by `rw` or `dsimp`: `w` has the
  -- type `((Functor.const _).obj _).obj K` of the cocone leg, so rewriting the leg alone leaves an
  -- ill-typed application, and `change` restates the hypothesis with the structure map of `K`
  change U.compactSupportCechCohomologyExtend n P
    ((compactSupportCechCohomologyι _ (ModuleCat.{u} R) n K).app _ w) = 0 at hz
  rw [U.compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtend_apply] at hz
  have h0 : (compactSupportCechCohomologyCocone X (ModuleCat.{u} R) n P).ι.app
      (K.map U.inclusion' (map_continuous _)) ((ρ K).inv w) =
        (compactSupportCechCohomologyCocone X (ModuleCat.{u} R) n P).ι.app _ 0 :=
    hz.trans (map_zero _).symm
  obtain ⟨K₂, f, g, hfg⟩ := (Concrete.isColimit_rep_eq_iff_exists _
    (isColimitCompactSupportCechCohomologyCocone X (ModuleCat.{u} R) n P) _ _).1 h0
  -- shrink the vanishing within a paracompact open neighborhood `W` of `K₂`
  obtain ⟨W, hK₂W, _⟩ := hX K₂
  obtain ⟨N, hZN, hN⟩ := exists_supportedCechCohomology_map_app_apply_eq_zero_of_subset P hP
    (U : Set X)ᶜ (fun x hx ↦ hU x hx) W (leOfHom ((Compacts.toClosedsFunctor X).map f)) hK₂W n
    ((ρ K).inv w) (hfg.trans (map_zero _))
  -- the vanishing shrinks to the compact `K ⊔ K₄` of `U`, where `K₄` is `K₂ ∖ N` read in `U`
  obtain ⟨K₄, hK₄⟩ := Opens.exists_compacts_map_inclusion'_eq_sdiff K₂ hZN
  have hv := hN (((K ⊔ K₄).map U.inclusion' (map_continuous _)).toCloseds)
    (Compacts.map_mono U.inclusion' (map_continuous _) le_sup_left) fun p hp ↦
      Compacts.map_mono U.inclusion' (map_continuous _) le_sup_right <| by
        rw [← SetLike.mem_coe, Closeds.coe_inf, Monotone.functor_obj, Compacts.coe_toCloseds,
          Opens.coe_compl] at hp
        rw [← SetLike.mem_coe, hK₄, Set.sdiff_eq]
        exact hp
  -- read back in `U` through the excision isomorphisms
  have hw : ((supportedCechCohomology _ (ModuleCat.{u} R) n).map
      ((Compacts.toClosedsFunctor _).map (homOfLE (le_sup_left : K ≤ K ⊔ K₄)))).app _ w = 0 := by
    apply (ModuleCat.mono_iff_injective (ρ (K ⊔ K₄)).inv).1 inferInstance
    rw [map_zero, ← ConcreteCategory.comp_apply,
      U.supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrictIso_inv n P,
      ConcreteCategory.comp_apply]
    -- `hv` enlarges the support along `homOfLE`, which `rw` does not identify with the image of
    -- `homOfLE` under `Compacts.toClosedsFunctor`
    exact hv
  -- the class of `w` is the class of its support enlargement to `K ⊔ K₄`
  -- `rw [compactSupportCechCohomologyCocone_ι_app]` finds no occurrence of the cocone leg in this
  -- goal, so `change` replaces the leg by the structure map of `K`
  change (compactSupportCechCohomologyι _ (ModuleCat.{u} R) n K).app _ w = 0
  rw [← supportedCechCohomology_map_app_comp_compactSupportCechCohomologyι_app n
    (homOfLE (le_sup_left : K ≤ K ⊔ K₄)), ConcreteCategory.comp_apply, hw, map_zero]

/-- Extension by zero is surjective on Čech cohomology with compact supports, for a sheaf whose
stalks vanish off `U`: shrinking a class with supports in a compact `K` of `X` away from `X ∖ U`
gives a class with supports in a compact of `U`. -/
private theorem compactSupportCechCohomologyExtend_surjective
    (hX : ∀ K : Compacts X, ∃ W : Opens X, (K : Set X) ⊆ W ∧ ParacompactSpace W) :
    Function.Surjective (U.compactSupportCechCohomologyExtend n P) := by
  intro y
  obtain ⟨K, x, rfl⟩ := Concrete.isColimit_exists_rep _
    (isColimitCompactSupportCechCohomologyCocone X (ModuleCat.{u} R) n P) y
  -- shrink the class within a paracompact open neighborhood `W` of `K`
  obtain ⟨W, hKW, _⟩ := hX K
  obtain ⟨N, hZN, hN⟩ := exists_supportedCechCohomology_map_app_apply_eq_of_subset P hP
    (U : Set X)ᶜ (fun x hx ↦ hU x hx) W K.toCloseds hKW n x
  obtain ⟨K', hK'⟩ := Opens.exists_compacts_map_inclusion'_eq_sdiff K hZN
  have h₁ : (K'.map U.inclusion' (map_continuous _)).toCloseds ≤ K.toCloseds := fun p hp ↦ by
    rw [← SetLike.mem_coe, Compacts.coe_toCloseds, hK'] at hp
    rw [← SetLike.mem_coe, Compacts.coe_toCloseds]
    exact hp.1
  obtain ⟨x', hx'⟩ := hN _ h₁ fun p hp ↦ by
    rw [← SetLike.mem_coe, Closeds.coe_inf, Compacts.coe_toCloseds, Opens.coe_compl] at hp
    rw [← SetLike.mem_coe, Compacts.coe_toCloseds, hK', Set.sdiff_eq]
    exact hp
  refine ⟨(compactSupportCechCohomologyι _ (ModuleCat.{u} R) n K').app _
    ((U.supportedCechCohomologyRestrictIso n
      (K'.map U.inclusion' (map_continuous _)).toCloseds K'.toCloseds
      (U.preimage_inclusion'_compacts_map K').symm P
      (U.compacts_map_inclusion'_subset K')).hom x'), ?_⟩
  rw [U.compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtend_apply,
    Iso.hom_inv_id_apply, ← supportedCechCohomology_map_app_comp_compactSupportCechCohomologyι_app n
      (homOfLE h₁ : K'.map U.inclusion' (map_continuous _) ⟶ K) P, ConcreteCategory.comp_apply]
  -- `hx'` enlarges the support along `homOfLE`, which `rw` does not identify with the image of
  -- `homOfLE` under `Compacts.toClosedsFunctor`
  exact congrArg _ hx'

/-- **Extension by zero on Čech cohomology with compact supports is an isomorphism** for a sheaf
vanishing off an open set, on a Hausdorff space `X` in which every compact set has a paracompact
open neighborhood: for a sheaf of modules `P` on `X` whose stalks vanish outside an open set `U`,
extension by zero `Hⁿ_c(U; P|_U) ⟶ Hⁿ_c(X; P)` is an isomorphism in every degree. Locally compact
and paracompact Hausdorff spaces satisfy the hypothesis on `X`
(`TopologicalSpace.Compacts.exists_paracompactSpace_of_locallyCompactSpace`,
`TopologicalSpace.Compacts.exists_paracompactSpace_of_paracompactSpace`). -/
theorem isIso_compactSupportCechCohomologyExtend_of_forall
    (hX : ∀ K : Compacts X, ∃ W : Opens X, (K : Set X) ⊆ W ∧ ParacompactSpace W) :
    IsIso (U.compactSupportCechCohomologyExtend n P) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨U.compactSupportCechCohomologyExtend_injective n P hP hU hX,
      U.compactSupportCechCohomologyExtend_surjective n P hP hU hX⟩

/-- **Extension by zero on Čech cohomology with compact supports is an isomorphism** for a sheaf
vanishing off an open set (Pardon, Lemma A.4.7). Let `P` be a sheaf of modules on a locally compact
Hausdorff space `X` whose stalks vanish outside an open set `U`. Then extension by zero
`Hⁿ_c(U; P|_U) ⟶ Hⁿ_c(X; P)` is an isomorphism in every degree. -/
theorem isIso_compactSupportCechCohomologyExtend [LocallyCompactSpace X] :
    IsIso (U.compactSupportCechCohomologyExtend n P) :=
  U.isIso_compactSupportCechCohomologyExtend_of_forall n P hP hU
    Compacts.exists_paracompactSpace_of_locallyCompactSpace

/-- **Extension by zero on Čech cohomology with compact supports is an isomorphism** for a sheaf
vanishing off an open set, on a paracompact Hausdorff space `X`: for a sheaf of modules `P` on `X`
whose stalks vanish outside an open set `U`, extension by zero `Hⁿ_c(U; P|_U) ⟶ Hⁿ_c(X; P)` is an
isomorphism in every degree. -/
theorem isIso_compactSupportCechCohomologyExtend_of_paracompactSpace [ParacompactSpace X] :
    IsIso (U.compactSupportCechCohomologyExtend n P) :=
  U.isIso_compactSupportCechCohomologyExtend_of_forall n P hP hU
    Compacts.exists_paracompactSpace_of_paracompactSpace

end Extend

/-- Extension by zero `Hⁿ_c(U; F) ⟶ Hⁿ_c(X; j_! F)` is an isomorphism as soon as extension by zero
`Hⁿ_c(U; (j_! F)|_U) ⟶ Hⁿ_c(X; j_! F)` is one. -/
private theorem isIso_compactSupportCechCohomologyExtendByZero_of_isIso
    (F : Sheaf (Opens.grothendieckTopology U) (ModuleCat.{u} R))
    (hext : IsIso (U.compactSupportCechCohomologyExtend n ((U.extendByZero _).obj F).obj)) :
    IsIso (U.compactSupportCechCohomologyExtendByZero n F) := by
  -- the unit `F ≅ (j_! F)|_U` is an isomorphism, and so is its image in compact supports. Instance
  -- search does not see this through `compactSupportCechCohomology`, whose site is that of
  -- `(Opens.toTopCat X).obj U` rather than of `U`, so the isomorphism is built explicitly
  have hunit :=
    ((compactSupportCechCohomology ((Opens.toTopCat X).obj U) (ModuleCat.{u} R) n).mapIso
      ((sheafToPresheaf _ (ModuleCat.{u} R)).mapIso
        ((U.extendByZeroCompSheafRestrictIso (ModuleCat.{u} R)).app F).symm)).isIso_hom
  rw [compactSupportCechCohomologyExtendByZero]
  exact IsIso.comp_isIso' hunit hext

/-- **Pardon's Lemma A.4.7.** On a locally compact Hausdorff space `X`, for an open subset `U` and
a sheaf of modules `F` on `U`, the map `Hⁿ_c(U; F) ⟶ Hⁿ_c(X; j_! F)` is an isomorphism in every
degree. -/
theorem isIso_compactSupportCechCohomologyExtendByZero [LocallyCompactSpace X]
    (F : Sheaf (Opens.grothendieckTopology U) (ModuleCat.{u} R)) :
    IsIso (U.compactSupportCechCohomologyExtendByZero n F) :=
  -- the stalks of `j_! F` vanish outside `U`
  U.isIso_compactSupportCechCohomologyExtendByZero_of_isIso n F
    (U.isIso_compactSupportCechCohomologyExtend n ((U.extendByZero _).obj F).obj
      ((U.extendByZero _).obj F).property fun _ hx ↦ U.isZero_stalk_extendByZero_obj F hx)

/-- **Pardon's Lemma A.4.7 on a paracompact space.** On a paracompact Hausdorff space `X`, for an
open subset `U` and a sheaf of modules `F` on `U`, the map `Hⁿ_c(U; F) ⟶ Hⁿ_c(X; j_! F)` is an
isomorphism in every degree. -/
theorem isIso_compactSupportCechCohomologyExtendByZero_of_paracompactSpace [ParacompactSpace X]
    (F : Sheaf (Opens.grothendieckTopology U) (ModuleCat.{u} R)) :
    IsIso (U.compactSupportCechCohomologyExtendByZero n F) :=
  -- the stalks of `j_! F` vanish outside `U`
  U.isIso_compactSupportCechCohomologyExtendByZero_of_isIso n F
    (U.isIso_compactSupportCechCohomologyExtend_of_paracompactSpace n ((U.extendByZero _).obj F).obj
      ((U.extendByZero _).obj F).property fun _ hx ↦ U.isZero_stalk_extendByZero_obj F hx)

end ModuleCat

end TopologicalSpace.Opens
