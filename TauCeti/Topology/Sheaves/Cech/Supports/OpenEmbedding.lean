/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.ExtensionByZero
public import TauCeti.Topology.Sheaves.Cech.Supports.Pullback
public import TauCeti.Topology.Sheaves.ExtensionByZero.OpenEmbedding
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Compactly supported Čech cohomology and open embeddings

Let `k : Y ⟶ Z` be an open embedding of Hausdorff spaces such that every compact subset of `Z` has a
paracompact open neighborhood; `Z` may be locally compact or paracompact
(`TopologicalSpace.Compacts.exists_paracompactSpace_superset_of_weaklyLocallyCompactSpace`,
`TopologicalSpace.Compacts.exists_paracompactSpace_superset_of_paracompactSpace`). A sheaf `P` of
modules on `Z` whose stalks vanish off the range of `k` has the same compactly supported Čech
cohomology as its restriction to `Y`:
`Hⁿ_c(Y; P|_Y) ≅ Hⁿ_c(Z; P)`
(`Topology.IsOpenEmbedding.compactSupportCechCohomologyIso`), naturally in `P`. For the inclusion
of an open subset this is extension of compactly supported classes by zero
(`TopologicalSpace.Opens.compactSupportCechCohomologyExtend`); in general `k` is a homeomorphism
onto an open subset followed by such an inclusion.

Every sheaf `F` on `Y` is the restriction of a sheaf of this kind, namely of its extension by zero
`k_! F` (`Topology.IsOpenEmbedding.extendByZero`). Hence `Hⁿ_c(Y; F) ≅ Hⁿ_c(Z; k_! F)`, naturally in
`F` (`Topology.IsOpenEmbedding.compactSupportCechCohomologyExtendByZeroIso`). With `Z` a
compactification of `Y`, this expresses compactly supported cohomology as cohomology of a compact
space.

## Main definitions

* `Topology.IsOpenEmbedding.compactSupportCechCohomologyIso`: the isomorphism
  `Hⁿ_c(Y; P|_Y) ≅ Hⁿ_c(Z; P)` for a sheaf `P` with zero stalks off the range of `k`.
* `Topology.IsOpenEmbedding.compactSupportCechCohomologyExtendByZeroIso`: the natural isomorphism
  `Hⁿ_c(Y; F) ≅ Hⁿ_c(Z; k_! F)`.

## Main results

* `Topology.IsOpenEmbedding.compactSupportCechCohomologyIso_hom`,
  `Topology.IsOpenEmbedding.compactSupportCechCohomologyExtendByZeroIso_hom_app`: the two
  isomorphisms as composites of transport, restriction and extension by zero.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Appendix A.4.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology TauCeti.Topology

universe u

namespace Topology.IsOpenEmbedding

variable {R : Type u} [Ring R] {Y Z : TopCat.{u}} {k : Y ⟶ Z} (hk : IsOpenEmbedding k)

variable [T2Space Y] [T2Space Z]
  (hZ : ∀ K : Compacts Z, ∃ W : Opens Z, (K : Set Z) ⊆ W ∧ ParacompactSpace W) (n : ℕ)

/-- **Compactly supported Čech cohomology of an open embedding.** Let `k : Y ⟶ Z` be an open
embedding of Hausdorff spaces such that every compact subset of `Z` has a paracompact open
neighborhood. If the stalks of a sheaf `P` on `Z` vanish off the range of `k`, then the compactly
supported Čech cohomology of the restriction of `P` to `Y` is that of `P`: transport along the
homeomorphism of `Y` onto the range of `k`, followed by extension of compactly supported classes by
zero. -/
def compactSupportCechCohomologyIso (P : Z.Sheaf (ModuleCat.{u} R))
    (hP : ∀ z ∉ Set.range k, IsZero (P.presheaf.stalk z)) :
    (compactSupportCechCohomology Y (ModuleCat.{u} R) n).obj ((hk.sheafPullback _).obj P).obj ≅
      (compactSupportCechCohomology Z (ModuleCat.{u} R) n).obj P.obj :=
  have := Opens.isIso_compactSupportCechCohomologyExtend_of_forall_exists_paracompactSpace_superset
    hk.opensRange n P.obj P.property hP hZ
  (compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers
      hk.isHomeomorph_toOpensRange.isProperMap
      (fun _ ↦ (Set.subsingleton_singleton.preimage
        hk.isHomeomorph_toOpensRange.injective).finite) n
      ((hk.sheafPullback _).obj P)).symm ≪≫
    (compactSupportCechCohomology _ _ n).mapIso (hk.restrictOpensRangeIso P.obj).symm ≪≫
    asIso (hk.opensRange.compactSupportCechCohomologyExtend n P.obj)

/-- `Topology.IsOpenEmbedding.compactSupportCechCohomologyIso` is the inverse of the isomorphism of
`TauCeti.Topology.compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers` for the
homeomorphism of `Y` onto the range of `k`, followed by the restriction isomorphism
`Topology.IsOpenEmbedding.restrictOpensRangeIso` and extension of compactly supported classes by
zero from the open range. -/
theorem compactSupportCechCohomologyIso_hom (P : Z.Sheaf (ModuleCat.{u} R))
    (hP : ∀ z ∉ Set.range k, IsZero (P.presheaf.stalk z)) :
    (hk.compactSupportCechCohomologyIso hZ n P hP).hom =
      (compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers
          hk.isHomeomorph_toOpensRange.isProperMap
          (fun _ ↦ (Set.subsingleton_singleton.preimage
            hk.isHomeomorph_toOpensRange.injective).finite) n
          ((hk.sheafPullback _).obj P)).inv ≫
        (compactSupportCechCohomology _ _ n).map (hk.restrictOpensRangeIso P.obj).inv ≫
        hk.opensRange.compactSupportCechCohomologyExtend n P.obj :=
  (rfl)

/-- `Topology.IsOpenEmbedding.compactSupportCechCohomologyIso` is natural in the sheaf. -/
@[reassoc]
theorem compactSupportCechCohomologyIso_hom_naturality {P Q : Z.Sheaf (ModuleCat.{u} R)}
    (hP : ∀ z ∉ Set.range k, IsZero (P.presheaf.stalk z))
    (hQ : ∀ z ∉ Set.range k, IsZero (Q.presheaf.stalk z)) (φ : P ⟶ Q) :
    (compactSupportCechCohomology Y (ModuleCat.{u} R) n).map ((hk.sheafPullback _).map φ).hom ≫
        (hk.compactSupportCechCohomologyIso hZ n Q hQ).hom =
      (hk.compactSupportCechCohomologyIso hZ n P hP).hom ≫
        (compactSupportCechCohomology Z (ModuleCat.{u} R) n).map φ.hom := by
  -- paste three commutative squares: the transport along the homeomorphism onto the range, the
  -- restriction isomorphism, and the extension of classes by zero
  have h₁ := (CommSq.vert_inv
    ⟨compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers_naturality
    hk.isHomeomorph_toOpensRange.isProperMap
    (fun _ ↦ (Set.subsingleton_singleton.preimage hk.isHomeomorph_toOpensRange.injective).finite) n
    ((hk.sheafPullback _).obj P) ((hk.sheafPullback _).map φ)⟩).w
  have h₂ : (TopCat.Presheaf.pushforward _ hk.toOpensRange).map ((hk.sheafPullback _).map φ).hom ≫
      (hk.restrictOpensRangeIso Q.obj).inv = (hk.restrictOpensRangeIso P.obj).inv ≫
        Functor.whiskerLeft hk.opensRange.isOpenEmbedding.isOpenMap.functor.op φ.hom := by
    ext V : 2
    -- the composites are formed in the category of presheaves, where `NatTrans.comp_app` does not
    -- rewrite, so the components are split by `change`
    change ((hk.sheafPullback _).map φ).hom.app _ ≫ (hk.restrictOpensRangeIso Q.obj).inv.app V =
      (hk.restrictOpensRangeIso P.obj).inv.app V ≫ φ.hom.app _
    -- both sides are the naturality square of `φ` for a restriction map
    rw [restrictOpensRangeIso_inv_app, restrictOpensRangeIso_inv_app]
    exact (φ.hom.naturality _).symm
  -- the image of `h₂` under cohomology; `Functor.map_comp` does not rewrite the presheaf composites
  have h₂' := ((compactSupportCechCohomology _ (ModuleCat.{u} R) n).map_comp _ _).symm.trans
    ((congrArg (compactSupportCechCohomology _ (ModuleCat.{u} R) n).map h₂).trans
      ((compactSupportCechCohomology _ (ModuleCat.{u} R) n).map_comp _ _))
  have h₃ := hk.opensRange.compactSupportCechCohomologyExtend_naturality n P.obj φ.hom
  rw [compactSupportCechCohomologyIso_hom, compactSupportCechCohomologyIso_hom, reassoc_of% h₁,
    reassoc_of% h₂', h₃]
  simp only [Category.assoc]

variable (R) in
/-- **Compactly supported Čech cohomology by extension by zero.** For an open embedding `k : Y ⟶ Z`
of Hausdorff spaces such that every compact subset of `Z` has a paracompact open neighborhood,
`Hⁿ_c(Y; F) ≅ Hⁿ_c(Z; k_! F)`, naturally in the sheaf `F` on `Y`. -/
def compactSupportCechCohomologyExtendByZeroIso :
    TopCat.Sheaf.forget (ModuleCat.{u} R) Y ⋙ compactSupportCechCohomology Y (ModuleCat.{u} R) n ≅
      hk.extendByZero (ModuleCat.{u} R) ⋙ TopCat.Sheaf.forget (ModuleCat.{u} R) Z ⋙
        compactSupportCechCohomology Z (ModuleCat.{u} R) n :=
  Functor.isoWhiskerRight (hk.extendByZeroCompSheafPullbackIso (ModuleCat.{u} R)).symm
      (TopCat.Sheaf.forget (ModuleCat.{u} R) Y ⋙
        compactSupportCechCohomology Y (ModuleCat.{u} R) n) ≪≫
    NatIso.ofComponents
      (fun F ↦ hk.compactSupportCechCohomologyIso hZ n ((hk.extendByZero (ModuleCat.{u} R)).obj F)
        fun _ ↦ hk.isZero_stalk_extendByZero_obj F)
      (fun φ ↦ hk.compactSupportCechCohomologyIso_hom_naturality hZ n _ _
        ((hk.extendByZero (ModuleCat.{u} R)).map φ))

/-- The component of `Topology.IsOpenEmbedding.compactSupportCechCohomologyExtendByZeroIso` at `F`
is the identification of `F` with the restriction of `k_! F`
(`Topology.IsOpenEmbedding.extendByZeroCompSheafPullbackIso`), followed by
`Topology.IsOpenEmbedding.compactSupportCechCohomologyIso` for `k_! F`. -/
theorem compactSupportCechCohomologyExtendByZeroIso_hom_app (F : Y.Sheaf (ModuleCat.{u} R)) :
    (hk.compactSupportCechCohomologyExtendByZeroIso R hZ n).hom.app F =
      (compactSupportCechCohomology Y (ModuleCat.{u} R) n).map
          ((hk.extendByZeroCompSheafPullbackIso (ModuleCat.{u} R)).inv.app F).hom ≫
        (hk.compactSupportCechCohomologyIso hZ n ((hk.extendByZero (ModuleCat.{u} R)).obj F)
          fun _ ↦ hk.isZero_stalk_extendByZero_obj F).hom :=
  (rfl)

end Topology.IsOpenEmbedding
