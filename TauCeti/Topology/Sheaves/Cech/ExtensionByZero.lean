/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Excision
public import TauCeti.Topology.Sheaves.ExtensionByZero

/-!
# Čech cohomology with supports of an extension by zero

Let `U` be an open subset of a Hausdorff space `X`, let `F` be a sheaf on `U`, and let `j_! F`
be its extension by zero to `X` (`TopologicalSpace.Opens.extendByZero`). For a compact subset
`K` of `U`, the Čech cohomology of `X` with supports in `K` of `j_! F` is the Čech cohomology of
`U` with supports in `K` of `F`:

`Hⁿ_K(X; j_! F) ≅ Hⁿ_K(U; F)`

(`TauCeti.Topology.supportedCechCohomologyExtendByZeroIso`), naturally in `K` and in `F`. By
excision (`TauCeti.Topology.supportedCechCohomologyRestrictIso`) the left side is the Čech
cohomology of `U` with supports in `K` of the restriction of `j_! F` to `U`, and that restriction
is `F` (`TopologicalSpace.Opens.extendByZeroCompSheafRestrictIso`).

These isomorphisms are compatible with the enlargements of supports, so they induce a map

`Hⁿ_c(U; F) ⟶ Hⁿ_c(X; j_! F)`

on Čech cohomology with compact supports
(`TauCeti.Topology.compactSupportCechCohomologyExtendByZero`). By Pardon's Lemma A.4.7 it is an
isomorphism; that statement is not proved in this file, since the colimit defining the target
also runs over the compact subsets of `X` that are not contained in `U`.

## Main definitions

* `TauCeti.Topology.supportedCechCohomologyExtendByZeroIso`: `Hⁿ_K(X; j_! F) ≅ Hⁿ_K(U; F)` for a
  compact subset `K` of `U`.
* `TauCeti.Topology.compactSupportCechCohomologyExtendByZero`: the induced map
  `Hⁿ_c(U; F) ⟶ Hⁿ_c(X; j_! F)`, natural in `F`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, arXiv:1309.2370v6, Appendix A,
  Definition A.4.3 and Lemma A.4.7.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u v w

namespace TauCeti.Topology

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasProducts.{u} A] [HasKernels A]
  [CategoryWithHomology A] [HasZeroObject A] {X : TopCat.{u}} [T2Space X] (U : Opens X)
  [HasSheafify (Opens.grothendieckTopology X) A]
  [HasColimitsOfShape (PointOpenCover X) A]
  [HasColimitsOfShape (PointOpenCover ((Opens.toTopCat X).obj U)) A] (n : ℕ)

/-- **Supports in `U` of an extension by zero.** For a compact subset `K` of an open subset `U`
of `X` and a sheaf `F` on `U`, the Čech cohomology of `X` with supports in `K` of the extension by
zero `j_! F` is the Čech cohomology of `U` with supports in `K` of `F`,
`Hⁿ_K(X; j_! F) ≅ Hⁿ_K(U; F)`. -/
def supportedCechCohomologyExtendByZeroIso (K : Compacts ((Opens.toTopCat X).obj U))
    (F : Sheaf (Opens.grothendieckTopology U) A) :
    ((supportedCechCohomology X A n).obj
        (K.map U.inclusion' U.inclusion'.hom.continuous).toCloseds).obj
          ((U.extendByZero A).obj F).obj ≅
      ((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).obj K.toCloseds).obj F.obj :=
  supportedCechCohomologyRestrictIso U n (Opens.compacts_map_inclusion'_subset K)
      (Opens.preimage_compacts_map_inclusion' K).symm _ ≪≫
    ((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).obj K.toCloseds).mapIso
      ((sheafToPresheaf _ A).mapIso ((U.extendByZeroCompSheafRestrictIso A).app F))

/-- `supportedCechCohomologyExtendByZeroIso` is excision onto `U`, followed by the identification
of the restriction of `j_! F` to `U` with `F`. -/
theorem supportedCechCohomologyExtendByZeroIso_hom (K : Compacts ((Opens.toTopCat X).obj U))
    (F : Sheaf (Opens.grothendieckTopology U) A) :
    (supportedCechCohomologyExtendByZeroIso U n K F).hom =
      (supportedCechCohomologyRestrictIso U n (Opens.compacts_map_inclusion'_subset K)
          (Opens.preimage_compacts_map_inclusion' K).symm _).hom ≫
        ((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).obj K.toCloseds).map
          ((sheafToPresheaf _ A).map ((U.extendByZeroCompSheafRestrictIso A).hom.app F)) :=
  (rfl)

/-- The isomorphisms `Hⁿ_K(X; j_! F) ≅ Hⁿ_K(U; F)` are compatible with the enlargements of
supports. -/
@[reassoc]
theorem supportedCechCohomology_map_app_comp_supportedCechCohomologyExtendByZeroIso_hom
    {K L : Compacts ((Opens.toTopCat X).obj U)} (hKL : K ≤ L)
    (F : Sheaf (Opens.grothendieckTopology U) A) :
    ((supportedCechCohomology X A n).map
          ((Compacts.toClosedsFunctor X).map (homOfLE (Compacts.map_mono _ _ hKL)))).app
          ((U.extendByZero A).obj F).obj ≫
        (supportedCechCohomologyExtendByZeroIso U n L F).hom =
      (supportedCechCohomologyExtendByZeroIso U n K F).hom ≫
        ((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).map
          ((Compacts.toClosedsFunctor _).map (homOfLE hKL))).app F.obj := by
  -- first enlarge the supports on `X` and restrict to `U`, then identify the restriction with `F`
  exact (supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrictIso_hom_assoc U n
      (Compacts.toCloseds_mono (Compacts.map_mono _ _ hKL)) (Compacts.toCloseds_mono hKL)
      (Opens.compacts_map_inclusion'_subset K) (Opens.compacts_map_inclusion'_subset L)
      (Opens.preimage_compacts_map_inclusion' K).symm
      (Opens.preimage_compacts_map_inclusion' L).symm _ _).trans
    ((_ ≫= (((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).map
      (homOfLE (Compacts.toCloseds_mono hKL))).naturality _).symm).trans
      (Category.assoc _ _ _).symm)

/-- The isomorphisms `Hⁿ_K(X; j_! F) ≅ Hⁿ_K(U; F)` are natural in the sheaf `F`. -/
@[reassoc]
theorem supportedCechCohomologyExtendByZeroIso_hom_naturality
    (K : Compacts ((Opens.toTopCat X).obj U)) {F G : Sheaf (Opens.grothendieckTopology U) A}
    (φ : F ⟶ G) :
    ((supportedCechCohomology X A n).obj
          (K.map U.inclusion' U.inclusion'.hom.continuous).toCloseds).map
          ((U.extendByZero A).map φ).hom ≫
        (supportedCechCohomologyExtendByZeroIso U n K G).hom =
      (supportedCechCohomologyExtendByZeroIso U n K F).hom ≫
        ((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).obj K.toCloseds).map φ.hom := by
  -- naturality of excision onto `U`, then of the identification of the restriction with `F`
  have h₂ := ((((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).obj K.toCloseds).map_comp
      _ _).symm.trans (congrArg
        (fun ψ ↦ ((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).obj K.toCloseds).map
          ((sheafToPresheaf _ A).map ψ))
        ((U.extendByZeroCompSheafRestrictIso A).hom.naturality φ))).trans
    (((supportedCechCohomology ((Opens.toTopCat X).obj U) A n).obj K.toCloseds).map_comp _ _)
  exact (supportedCechCohomologyRestrictIso_hom_naturality_assoc U n _ _
      ((U.extendByZero A).map φ).hom _).trans
    ((_ ≫= h₂).trans (Category.assoc _ _ _).symm)

variable [HasColimitsOfShape (Compacts X) A]
  [HasColimitsOfShape (Compacts ((Opens.toTopCat X).obj U)) A]

/-- The map `Hⁿ_c(U; F) ⟶ Hⁿ_c(X; j_! F)` from the Čech cohomology of `U` with compact supports
of a sheaf `F` to that of its extension by zero, induced by the isomorphisms
`Hⁿ_K(U; F) ≅ Hⁿ_K(X; j_! F)` for the compact subsets `K` of `U`. -/
def compactSupportCechCohomologyExtendByZero (F : Sheaf (Opens.grothendieckTopology U) A) :
    (compactSupportCechCohomology ((Opens.toTopCat X).obj U) A n).obj F.obj ⟶
      (compactSupportCechCohomology X A n).obj ((U.extendByZero A).obj F).obj :=
  compactSupportCechCohomologyDesc _ A n
    (fun K ↦ (supportedCechCohomologyExtendByZeroIso U n K F).inv ≫
      (compactSupportCechCohomologyι X A n
        (K.map U.inclusion' U.inclusion'.hom.continuous)).app _)
    fun K L h ↦ by
      -- move the isomorphism for `K` across, then use the compatibility with the enlargements of
      -- supports on `U` and on `X`
      rw [Iso.eq_inv_comp, show h = homOfLE (leOfHom h) from rfl,
        ← supportedCechCohomology_map_app_comp_supportedCechCohomologyExtendByZeroIso_hom_assoc U n
          (leOfHom h) F, Iso.hom_inv_id_assoc,
        supportedCechCohomology_map_app_comp_compactSupportCechCohomologyι_app]

@[reassoc (attr := simp)]
theorem compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtendByZero
    (K : Compacts ((Opens.toTopCat X).obj U)) (F : Sheaf (Opens.grothendieckTopology U) A) :
    (compactSupportCechCohomologyι ((Opens.toTopCat X).obj U) A n K).app F.obj ≫
        compactSupportCechCohomologyExtendByZero U n F =
      (supportedCechCohomologyExtendByZeroIso U n K F).inv ≫
        (compactSupportCechCohomologyι X A n
          (K.map U.inclusion' U.inclusion'.hom.continuous)).app _ :=
  compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyDesc _ _ _ _

/-- The map `Hⁿ_c(U; F) ⟶ Hⁿ_c(X; j_! F)` is natural in the sheaf `F`. -/
@[reassoc]
theorem compactSupportCechCohomologyExtendByZero_naturality
    {F G : Sheaf (Opens.grothendieckTopology U) A} (φ : F ⟶ G) :
    (compactSupportCechCohomology ((Opens.toTopCat X).obj U) A n).map φ.hom ≫
        compactSupportCechCohomologyExtendByZero U n G =
      compactSupportCechCohomologyExtendByZero U n F ≫
        (compactSupportCechCohomology X A n).map ((U.extendByZero A).map φ).hom := by
  refine compactSupportCechCohomology_hom_ext n fun K ↦ ?_
  -- the square on `Hⁿ_K`, with the isomorphisms inverted
  have h₁ := (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2
    (supportedCechCohomologyExtendByZeroIso_hom_naturality U n K φ).symm).trans
      (Category.assoc _ _ _).symm)
  -- move `φ` past the structure map on `U`, across the square, then past the one on `X`
  exact ((compactSupportCechCohomologyι _ A n K).naturality_assoc φ.hom _).symm.trans
    ((_ ≫= compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtendByZero
        U n K G).trans
      (((Category.assoc _ _ _).symm.trans ((h₁ =≫ _).trans (Category.assoc _ _ _))).trans
        ((_ ≫= (compactSupportCechCohomologyι X A n _).naturality
            ((U.extendByZero A).map φ).hom).trans
          (compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtendByZero_assoc
            U n K F _).symm)))

end TauCeti.Topology
