/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.DirectImage
public import Mathlib.Topology.Order.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Topology.Sheaves.ConnectedFibers
import TauCeti.Topology.Sheaves.Flasque.Stalks
import TauCeti.Topology.Sheaves.Godement.Basic
import TauCeti.Topology.Sheaves.Interval
import Mathlib.Topology.Order.T5
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Čech cohomology of a product with an interval

Let `L` be a compact connected linearly ordered space, for instance a closed interval of real
numbers, and let `p : Y × L ⟶ Y` be the projection. For a sheaf `F` of modules on a compact
Hausdorff space `Y`, pullback along `p` is an isomorphism `Hⁿ(Y, F) ≅ Hⁿ(Y × L, p⁻¹ F)` of
open-cover Čech cohomology in every degree (`TopCat.Sheaf.isIso_cechCohomologyPullback_fst`).

Consequently, for coefficients pulled back from `Y`, the map induced on Čech cohomology by a map
`g : Z ⟶ Y × L` depends only on its composite `h : Z ⟶ Y` with `p`: two lifts `g₀, g₁` of the same
`h`, such as the inclusions of two slices `Y × {t}`, induce the same map
`Hⁿ(Y × L, p⁻¹ F) ⟶ Hⁿ(Z, h⁻¹ F)` (`TopCat.Hom.cechCohomologyPullback_eq_of_comp_fst_eq`). For a
section `Y ⟶ Y × L` of `p` this map is an isomorphism
(`TopCat.Hom.isIso_cechCohomologyPullback_of_comp_fst_eq_id`).

## The argument

The unit `F ⟶ p_* p⁻¹ F` is an isomorphism, as `p` is closed with connected fibres. By dimension
shifting (`TopCat.Hom.isIso_cechCohomologyPullback_of_forall_shortExact`) it remains to see that
`p_*` preserves enough epimorphisms. Consider the sheaves `G` on `Y × L` such that every germ of `G`
at a point `(y, t)` extends to a section of `G` over `V × L` for a neighbourhood `V` of `y`; this
holds for `G = p⁻¹ F`. Embed `G` in its Godement sheaf `E`, with quotient `Q`. Then `p_* E ⟶ p_* Q`
is an epimorphism (`CategoryTheory.ShortComplex.ShortExact.epi_pushforward_fst_map`), and as `E` is
flasque, `Q` has the same extension property as `G`
(`TopCat.Hom.stalkPushforward_surjective_of_isFlasque`), so the argument can be repeated.

## Main results

* `TopCat.Sheaf.isIso_cechCohomologyPullback_fst`: pullback `Hⁿ(Y, F) ⟶ Hⁿ(Y × L, p⁻¹ F)` is an
  isomorphism.
* `TopCat.Hom.cechCohomologyPullback_eq_of_comp_fst_eq`: maps to `Y × L` which agree after
  projection to `Y` induce the same map on the cohomology of `p⁻¹ F`.
* `TopCat.Hom.isIso_cechCohomologyPullback_of_comp_fst_eq_id`: pullback along a section of `p` is
  an isomorphism.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Appendix A.4, for Čech cohomology
  of sheaves on compact spaces.
* The Stacks Project, Section 20.18 (tag 09V4), on proper base change in topology, of which the
  isomorphism `Hⁿ(Y, F) ≅ Hⁿ(Y × L, p⁻¹ F)` is a consequence for derived functor cohomology.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.Topology

universe u v

noncomputable section

variable {R : Type (max u v)} [Ring R] {Y : TopCat.{max u v}} [CompactSpace Y] [T2Space Y]
  {L : Type v} [LinearOrder L] [TopologicalSpace L] [OrderTopology L] [CompactSpace L]
  [ConnectedSpace L]

namespace TopCat.Sheaf

/-- **Čech cohomology of a product with an interval.** Let `L` be a compact connected linearly
ordered space, for instance a closed interval of real numbers. For a sheaf `F` of modules on a
compact Hausdorff space `Y`, pullback along the projection `p : Y × L ⟶ Y` is an isomorphism
`Hⁿ(Y, F) ≅ Hⁿ(Y × L, p⁻¹ F)`. -/
theorem isIso_cechCohomologyPullback_fst (F : Y.Sheaf (ModuleCat.{max u v} R)) (n : ℕ) :
    IsIso ((TopCat.ofHom (ContinuousMap.fst : C(Y × L, Y))).cechCohomologyPullback n
      ((pullbackPushforwardAdjunction (ModuleCat.{max u v} R)
        (TopCat.ofHom (ContinuousMap.fst : C(Y × L, Y)))).unit.app F).hom) := by
  let p : TopCat.of (Y × L) ⟶ Y := TopCat.ofHom (ContinuousMap.fst : C(Y × L, Y))
  have : CompactSpace (TopCat.of (Y × L)) := inferInstanceAs (CompactSpace (Y × L))
  have : NormalSpace (TopCat.of (Y × L)) := inferInstanceAs (NormalSpace (Y × L))
  -- the unit `F ⟶ p_* p⁻¹ F` is an isomorphism, as `p` is closed with fibres `L`
  have : IsIso ((pullbackPushforwardAdjunction (ModuleCat.{max u v} R) p).unit.app F) := by
    refine isIso_pullbackPushforwardAdjunction_unit_app_of_isClosedMap _ p
      isClosedMap_fst_of_compactSpace (fun y ↦ ?_) F
    change IsConnected (Prod.fst ⁻¹' ({y} : Set Y) : Set (Y × L))
    rw [← Set.prod_univ]
    exact isConnected_singleton.prod isConnected_univ
  let α : F.obj ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{max u v} R) p).obj
      ((pullback (ModuleCat.{max u v} R) p).obj F).obj :=
    ((pullbackPushforwardAdjunction (ModuleCat.{max u v} R) p).unit.app F).hom
  have : IsIso α := (sheafToPresheaf _ _).map_isIso
    ((pullbackPushforwardAdjunction (ModuleCat.{max u v} R) p).unit.app F)
  -- dimension shifting along Godement embeddings, for sheaves whose germs extend along `L`
  refine p.isIso_cechCohomologyPullback_of_forall_shortExact
    (fun G ↦ ∀ x, Function.Surjective
      (TopCat.Presheaf.stalkPushforward (ModuleCat.{max u v} R) p G.obj x))
    (fun G hG ↦ ?_) n _ (fun x ↦ ?_) α
  · let i := (toGodement (ModuleCat.{max u v} R) (TopCat.of (Y × L))).app G
    have : Mono i := mono_toGodement_app _ _ G
    have hS : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
      TauCeti.cokernelSequence_shortExact i
    have : CategoryTheory.Sheaf.IsLocallySurjective (cokernel.π i) :=
      (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' _ _).2 inferInstance
    exact ⟨_, _, i, cokernel.π i, cokernel.condition i, hS, isFlasque_godement_obj _ _ G,
      fun x ↦ p.stalkPushforward_surjective_of_isFlasque (cokernel.π i).hom x,
      hS.epi_pushforward_fst_map hG⟩
  · -- on stalks, the comparison map of `p⁻¹ F` is split by the map induced by the unit
    exact (ModuleCat.epi_iff_surjective _).1 (epi_of_epi_fac
      (stalkFunctor_map_unit_comp_stalkPushforward (ModuleCat.{max u v} R) p F x))

end TopCat.Sheaf

namespace TopCat.Hom

/-- **Maps over `Y` induce the same pullback.** Let `p : Y × L ⟶ Y` be the projection. If
`g₀, g₁ : Z ⟶ Y × L` have the same composite `h : Z ⟶ Y` with `p`, then they induce the same map
`Hⁿ(Y × L, p⁻¹ F) ⟶ Hⁿ(Z, h⁻¹ F)` on the cohomology of the inverse image of a sheaf `F` on `Y`. -/
theorem cechCohomologyPullback_eq_of_comp_fst_eq {Z : TopCat.{max u v}}
    {g₀ g₁ : Z ⟶ TopCat.of (Y × L)} {h : Z ⟶ Y}
    (w₀ : g₀ ≫ TopCat.ofHom (ContinuousMap.fst : C(Y × L, Y)) = h)
    (w₁ : g₁ ≫ TopCat.ofHom (ContinuousMap.fst : C(Y × L, Y)) = h)
    (F : Y.Sheaf (ModuleCat.{max u v} R)) (n : ℕ) :
    cechCohomologyPullback g₀ n (TopCat.Sheaf.pullbackToPushforwardOfCompEq w₀ F).hom =
      cechCohomologyPullback g₁ n (TopCat.Sheaf.pullbackToPushforwardOfCompEq w₁ F).hom := by
  have := TopCat.Sheaf.isIso_cechCohomologyPullback_fst (L := L) F n
  exact (cancel_epi _).1 ((cechCohomologyPullback_unit_comp w₀ F n).trans
    (cechCohomologyPullback_unit_comp w₁ F n).symm)

/-- Pullback `Hⁿ(Y × L, p⁻¹ F) ⟶ Hⁿ(Y, (𝟙 Y)⁻¹ F)` along a section `g` of the projection
`p : Y × L ⟶ Y`, for instance the inclusion of a slice `Y × {t}`, is an isomorphism. -/
theorem isIso_cechCohomologyPullback_of_comp_fst_eq_id {g : Y ⟶ TopCat.of (Y × L)}
    (w : g ≫ TopCat.ofHom (ContinuousMap.fst : C(Y × L, Y)) = 𝟙 Y)
    (F : Y.Sheaf (ModuleCat.{max u v} R)) (n : ℕ) :
    IsIso (cechCohomologyPullback g n (TopCat.Sheaf.pullbackToPushforwardOfCompEq w F).hom) := by
  have := TopCat.Sheaf.isIso_cechCohomologyPullback_fst (L := L) F n
  have := TopCat.Sheaf.isIso_cechCohomologyPullback_id_unit F n
  exact IsIso.of_isIso_fac_left (cechCohomologyPullback_unit_comp w F n)

end TopCat.Hom
