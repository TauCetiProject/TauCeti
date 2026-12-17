/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.Sheaves.Cech.OpenSubspace
public import TauCeti.Topology.Sheaves.ExtensionByZero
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
modules on a paracompact Hausdorff space
(`TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtendByZero`): the colimit defining the
target also runs over the compact subsets of `X` that are not contained in `U`, but since the
stalks of `j_! F` vanish outside `U`, the classes supported in such a compact subset, and their
vanishing, already live on a compact subset of `U`
(`TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtend`).

## Main definitions

* `TopologicalSpace.Opens.supportedCechCohomologyExtendByZeroIso`:
  `Hⁿ_S(X; j_! F) ≅ Hⁿ_S'(U; F)` for a closed subset `S` of `X` contained in `U`, with trace `S'`
  on `U`.
* `TopologicalSpace.Opens.compactSupportCechCohomologyExtendByZero`: the map
  `Hⁿ_c(U; F) ⟶ Hⁿ_c(X; j_! F)`, natural in `F`.

## Main results

* `TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtendByZero`: Pardon's Lemma A.4.7,
  `Hⁿ_c(U; F) ≅ Hⁿ_c(X; j_! F)` for a sheaf of modules `F` on an open subset `U` of a paracompact
  Hausdorff space `X`.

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

variable [ParacompactSpace X] {R : Type u} [Ring R]

/-- **Pardon's Lemma A.4.7.** On a paracompact Hausdorff space `X`, for an open subset `U` and a
sheaf of modules `F` on `U`, the map `Hⁿ_c(U; F) ⟶ Hⁿ_c(X; j_! F)` is an isomorphism in every
degree. -/
theorem isIso_compactSupportCechCohomologyExtendByZero
    (F : Sheaf (Opens.grothendieckTopology U) (ModuleCat.{u} R)) :
    IsIso (U.compactSupportCechCohomologyExtendByZero n F) := by
  -- the stalks of `j_! F` vanish outside `U`
  have hext := U.isIso_compactSupportCechCohomologyExtend ((U.extendByZero _).obj F).obj n
    ((U.extendByZero _).obj F).property fun _ hx ↦ U.isZero_stalk_extendByZero_obj F hx
  -- the unit `F ≅ (j_! F)|_U` is an isomorphism. Instance search does not see this through
  -- `compactSupportCechCohomology`, whose site is that of `(Opens.toTopCat X).obj U` rather than
  -- of `U`, so the instance is passed explicitly
  have hunit : IsIso ((sheafToPresheaf _ (ModuleCat.{u} R)).map
      ((U.extendByZeroCompSheafRestrictIso (ModuleCat.{u} R)).inv.app F)) :=
    inferInstance
  rw [compactSupportCechCohomologyExtendByZero]
  exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _
    (compactSupportCechCohomology ((Opens.toTopCat X).obj U) (ModuleCat.{u} R) n) _ hunit) hext

end ModuleCat

end TopologicalSpace.Opens
