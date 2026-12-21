/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.SectionsSubring.Semilocal
public import TauCeti.Topology.Algebra.Localization
public import TauCeti.Topology.Algebra.Ring.SectionsSubring.Basic

/-!
# Topological semilocal decomposition of cofiltered limits of finite rings

Building on the algebraic decomposition in
`TauCeti.Algebra.Category.Ring.SectionsSubring.Semilocal`, let `F : J ⥤ CommRingCat.{v}` be a
cofiltered diagram of finite commutative rings with surjective transitions, equipped with a
compatible family of homomorphisms `q : F ⟶ const J A₀` into a base ring `A₀` that is surjective at
a base index `j₀` and whose kernels lie in the Jacobson radicals of the coordinate rings `F.obj j`.
Writing `T := TauCeti.SectionsSubring.commSectionsSubring F`, this file proves the topological
properties of the semilocal decomposition:

* `TauCeti.SectionsSubring.isOpen_asIdeal`: every maximal ideal of `T` is open when `F.obj j₀` is
  discrete.
* `TauCeti.SectionsSubring.toPiLocalizationHomeomorph`: the canonical ring isomorphism
  `T ≃+* MaximalSpectrum.PiLocalization T` is a homeomorphism when each factor
  `Localization.AtPrime m.asIdeal` carries Mathlib's `Localization.ringTopology`.
* `TauCeti.SectionsSubring.compactSpace_localizationAtPrime` and
  `TauCeti.SectionsSubring.t2Space_localizationAtPrime`: each localization factor is compact
  Hausdorff under the corresponding hypotheses on the coordinate rings.
* `TauCeti.SectionsSubring.residualCornerHomeomorphLocalizationAtPrime`: the residual corner
  equivalence `residualCornerEquivLocalizationAtPrime` is a homeomorphism.

## References

* T. Gee and J. Newton, *Patching and the completed homology of locally symmetric spaces*,
  Definition 2.1.11 and Lemma 2.1.14, pp. 10–11. The topological product decomposition is proved
  directly for the inverse-limit topology, without asserting the source's stronger `J`-adic
  conclusion.
-/

public section

open CategoryTheory

namespace TauCeti.SectionsSubring

universe u v w

section MaximalSpectrum

variable {J : Type u} [Category.{w} J] (F : J ⥤ CommRingCat.{v}) {A₀ : CommRingCat.{v}}
  (q : F ⟶ (Functor.const J).obj A₀) [IsCofilteredOrEmpty J] [∀ j, Finite (F.obj j)]
  (j₀ : J) (hs : ∀ {i j} (g : i ⟶ j), Function.Surjective (F.map g).hom)
  (hq₀ : Function.Surjective (q.app j₀).hom)
  (hr : ∀ j, RingHom.ker (q.app j).hom ≤ Ideal.jacobson (⊥ : Ideal (F.obj j)))

include hs hq₀ hr in
/-- Every maximal ideal of the inverse-limit ring is open when `F.obj j₀` is discrete. -/
theorem isOpen_asIdeal [∀ j, TopologicalSpace (F.obj j)] [DiscreteTopology (F.obj j₀)]
    (M : MaximalSpectrum (commSectionsSubring F)) :
    IsOpen (M.asIdeal : Set (commSectionsSubring F)) := by
  obtain ⟨m, rfl⟩ := (maximalSpectrumEquiv F q j₀ hs hq₀ hr).surjective M
  have heq : ((maximalSpectrumEquiv F q j₀ hs hq₀ hr m).asIdeal : Set (commSectionsSubring F)) =
      ((Pi.evalRingHom (fun j ↦ F.obj j) j₀).comp (commSectionsSubring F).subtype) ⁻¹'
        ((q.app j₀).hom ⁻¹' (m.asIdeal : Set A₀)) := by
    rw [maximalSpectrumEquiv_apply_asIdeal]
    ext x
    simp [baseMap_apply]
  rw [heq]
  exact (isOpen_discrete _).preimage ((continuous_apply j₀).comp continuous_subtypeVal)

end MaximalSpectrum

section Decomposition

variable {J : Type u} [Category.{w} J] (F : J ⥤ CommRingCat.{v}) {A₀ : CommRingCat.{v}}
  (q : F ⟶ (Functor.const J).obj A₀) [IsCofilteredOrEmpty J] [∀ j, Finite (F.obj j)]
  (j₀ : J) (hs : ∀ {i j} (g : i ⟶ j), Function.Surjective (F.map g).hom)
  (hq₀ : Function.Surjective (q.app j₀).hom)
  (hr : ∀ j, RingHom.ker (q.app j).hom ≤ Ideal.jacobson (⊥ : Ideal (F.obj j)))

private theorem toPiLocalizationEquiv_eq
    [Fintype (MaximalSpectrum (commSectionsSubring F))] :
    toPiLocalizationEquiv F q j₀ hs hq₀ hr =
      ((completeOrthogonalIdempotents_limitLocalIdempotent F q j₀ hs hq₀ hr).toPiLocalizationEquiv
        (limitLocalIdempotent_notMem F q j₀ hs hq₀ hr)).toRingEquiv := by
  ext x m
  rw [toPiLocalizationEquiv_apply, AlgEquiv.coe_toRingEquiv,
    CompleteOrthogonalIdempotents.toPiLocalizationEquiv_apply]

/-- `toPiLocalizationEquiv` is continuous when each localization factor carries Mathlib's
`Localization.ringTopology`. -/
theorem continuous_toPiLocalizationEquiv [∀ j, TopologicalSpace (F.obj j)] :
    Continuous (toPiLocalizationEquiv F q j₀ hs hq₀ hr) := by
  let := fintypeMaximalSpectrum F q j₀ hs hq₀ hr
  rw [toPiLocalizationEquiv_eq, AlgEquiv.coe_toRingEquiv]
  exact (completeOrthogonalIdempotents_limitLocalIdempotent F q j₀ hs hq₀
    hr).continuous_toPiLocalizationEquiv (limitLocalIdempotent_notMem F q j₀ hs hq₀ hr)

/-- The inverse of `toPiLocalizationEquiv` is continuous when each coordinate ring is a
topological ring and each localization carries `Localization.ringTopology`. -/
theorem continuous_toPiLocalizationEquiv_symm [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)] :
    Continuous (toPiLocalizationEquiv F q j₀ hs hq₀ hr).symm := by
  let := fintypeMaximalSpectrum F q j₀ hs hq₀ hr
  rw [toPiLocalizationEquiv_eq, AlgEquiv.toRingEquiv_symm, AlgEquiv.coe_toRingEquiv]
  exact (completeOrthogonalIdempotents_limitLocalIdempotent F q j₀ hs hq₀
    hr).continuous_toPiLocalizationEquiv_symm (limitLocalIdempotent_notMem F q j₀ hs hq₀ hr)

/-- The canonical homeomorphism between the inverse-limit ring and the product of its
localizations at maximal ideals, each carrying `Localization.ringTopology`. -/
noncomputable def toPiLocalizationHomeomorph [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)] :
    commSectionsSubring F ≃ₜ MaximalSpectrum.PiLocalization (commSectionsSubring F) :=
  letI := fintypeMaximalSpectrum F q j₀ hs hq₀ hr
  (completeOrthogonalIdempotents_limitLocalIdempotent F q j₀ hs hq₀
    hr).toPiLocalizationHomeomorph (limitLocalIdempotent_notMem F q j₀ hs hq₀ hr)

@[simp]
theorem toPiLocalizationHomeomorph_apply [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)] (x : commSectionsSubring F) :
    toPiLocalizationHomeomorph F q j₀ hs hq₀ hr x =
      toPiLocalizationEquiv F q j₀ hs hq₀ hr x := by
  let := fintypeMaximalSpectrum F q j₀ hs hq₀ hr
  rw [toPiLocalizationHomeomorph, toPiLocalizationEquiv_eq,
    CompleteOrthogonalIdempotents.toPiLocalizationHomeomorph_apply, AlgEquiv.coe_toRingEquiv]

@[simp]
theorem toPiLocalizationHomeomorph_symm_apply [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)]
    (y : MaximalSpectrum.PiLocalization (commSectionsSubring F)) :
    (toPiLocalizationHomeomorph F q j₀ hs hq₀ hr).symm y =
      (toPiLocalizationEquiv F q j₀ hs hq₀ hr).symm y := by
  let := fintypeMaximalSpectrum F q j₀ hs hq₀ hr
  rw [toPiLocalizationHomeomorph, toPiLocalizationEquiv_eq,
    CompleteOrthogonalIdempotents.toPiLocalizationHomeomorph_symm_apply,
    AlgEquiv.toRingEquiv_symm, AlgEquiv.coe_toRingEquiv]

include hs hq₀ hr in
/-- Each localization factor `Localization.AtPrime m.asIdeal` of the inverse-limit ring is compact
for `Localization.ringTopology` when the coordinate rings are compact Hausdorff with continuous
transition maps. -/
theorem compactSpace_localizationAtPrime [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, CompactSpace (F.obj j)] [∀ j, T2Space (F.obj j)]
    (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom)
    (m : MaximalSpectrum (commSectionsSubring F)) :
    CompactSpace (Localization.AtPrime m.asIdeal) := by
  let := fintypeMaximalSpectrum F q j₀ hs hq₀ hr
  have : CompactSpace (commSectionsSubring F) :=
    compactSpace (F ⋙ forget₂ CommRingCat RingCat) fun {_ _} g ↦ hcont g
  exact (completeOrthogonalIdempotents_limitLocalIdempotent F q j₀ hs hq₀
    hr).toOrthogonalIdempotents.compactSpace_localizationAtPrime
    (limitLocalIdempotent_notMem F q j₀ hs hq₀ hr) m

include hs hq₀ hr in
/-- Each localization factor `Localization.AtPrime m.asIdeal` of the inverse-limit ring is
Hausdorff for `Localization.ringTopology` when the coordinate rings are Hausdorff topological
rings. -/
theorem t2Space_localizationAtPrime [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)] [∀ j, T2Space (F.obj j)]
    (m : MaximalSpectrum (commSectionsSubring F)) :
    T2Space (Localization.AtPrime m.asIdeal) := by
  let := fintypeMaximalSpectrum F q j₀ hs hq₀ hr
  exact (completeOrthogonalIdempotents_limitLocalIdempotent F q j₀ hs hq₀
    hr).toOrthogonalIdempotents.t2Space_localizationAtPrime
    (limitLocalIdempotent_notMem F q j₀ hs hq₀ hr) m

private theorem residualCornerEquivLocalizationAtPrime_eq
    (m : MaximalSpectrum A₀)
    (ho : OrthogonalIdempotents (limitLocalIdempotent F q j₀ hs hq₀ hr)) :
    residualCornerEquivLocalizationAtPrime F q j₀ hs hq₀ hr m =
      ((isIdempotentElem_residualIdempotent F q hs
          (surjective_app_of_surjective_app F q hs hq₀) m).cornerEquiv
        (ho.idem (maximalSpectrumEquiv F q j₀ hs hq₀ hr m))
        (RingEquiv.refl (commSectionsSubring F))
        ((RingEquiv.refl_apply (commSectionsSubring F) _).trans
          (limitLocalIdempotent_maximalSpectrumEquiv F q j₀ hs hq₀ hr m).symm)).trans
        (ho.cornerAlgEquivLocalizationAtPrime
          (limitLocalIdempotent_notMem F q j₀ hs hq₀ hr)
          (maximalSpectrumEquiv F q j₀ hs hq₀ hr m)).toRingEquiv := by
  ext y
  rw [residualCornerEquivLocalizationAtPrime_apply, RingEquiv.trans_apply,
    AlgEquiv.coe_toRingEquiv, OrthogonalIdempotents.cornerAlgEquivLocalizationAtPrime_apply,
    IsIdempotentElem.val_cornerEquiv_apply, RingEquiv.refl_apply]

/-- `residualCornerEquivLocalizationAtPrime` is continuous when the localization carries
`Localization.ringTopology`. -/
theorem continuous_residualCornerEquivLocalizationAtPrime
    [∀ j, TopologicalSpace (F.obj j)] (m : MaximalSpectrum A₀) :
    Continuous (residualCornerEquivLocalizationAtPrime F q j₀ hs hq₀ hr m) := by
  let := fintypeMaximalSpectrum F q j₀ hs hq₀ hr
  have ho := (completeOrthogonalIdempotents_limitLocalIdempotent F q j₀ hs hq₀
    hr).toOrthogonalIdempotents
  rw [residualCornerEquivLocalizationAtPrime_eq F q j₀ hs hq₀ hr m ho]
  have hcont : Continuous (⇑((isIdempotentElem_residualIdempotent F q hs
        (surjective_app_of_surjective_app F q hs hq₀) m).cornerEquiv
      (ho.idem (maximalSpectrumEquiv F q j₀ hs hq₀ hr m))
      (RingEquiv.refl (commSectionsSubring F))
      ((RingEquiv.refl_apply (commSectionsSubring F) _).trans
        (limitLocalIdempotent_maximalSpectrumEquiv F q j₀ hs hq₀ hr m).symm))) := by
    rw [show (⇑((isIdempotentElem_residualIdempotent F q hs
          (surjective_app_of_surjective_app F q hs hq₀) m).cornerEquiv
        (ho.idem (maximalSpectrumEquiv F q j₀ hs hq₀ hr m))
        (RingEquiv.refl (commSectionsSubring F))
        ((RingEquiv.refl_apply (commSectionsSubring F) _).trans
          (limitLocalIdempotent_maximalSpectrumEquiv F q j₀ hs hq₀ hr m).symm))) =
        ⇑((isIdempotentElem_residualIdempotent F q hs
            (surjective_app_of_surjective_app F q hs hq₀) m).cornerMap
          (ho.idem (maximalSpectrumEquiv F q j₀ hs hq₀ hr m))
          (NonUnitalRingHom.id (commSectionsSubring F))
          (limitLocalIdempotent_maximalSpectrumEquiv F q j₀ hs hq₀ hr m).symm) from
      funext fun y ↦ Subtype.ext (by simp)]
    exact IsIdempotentElem.continuous_cornerMap _ _ _ _ continuous_id
  exact (ho.continuous_cornerAlgEquivLocalizationAtPrime
      (limitLocalIdempotent_notMem F q j₀ hs hq₀ hr)
      (maximalSpectrumEquiv F q j₀ hs hq₀ hr m)).comp hcont

/-- The inverse of `residualCornerEquivLocalizationAtPrime` is continuous when the coordinate rings
are topological rings and the localization carries `Localization.ringTopology`. -/
theorem continuous_residualCornerEquivLocalizationAtPrime_symm
    [∀ j, TopologicalSpace (F.obj j)] [∀ j, IsTopologicalRing (F.obj j)]
    (m : MaximalSpectrum A₀) :
    Continuous (residualCornerEquivLocalizationAtPrime F q j₀ hs hq₀ hr m).symm := by
  let := fintypeMaximalSpectrum F q j₀ hs hq₀ hr
  have ho := (completeOrthogonalIdempotents_limitLocalIdempotent F q j₀ hs hq₀
    hr).toOrthogonalIdempotents
  rw [residualCornerEquivLocalizationAtPrime_eq F q j₀ hs hq₀ hr m ho]
  have hcont : Continuous (⇑(((isIdempotentElem_residualIdempotent F q hs
        (surjective_app_of_surjective_app F q hs hq₀) m).cornerEquiv
      (ho.idem (maximalSpectrumEquiv F q j₀ hs hq₀ hr m))
      (RingEquiv.refl (commSectionsSubring F))
      ((RingEquiv.refl_apply (commSectionsSubring F) _).trans
        (limitLocalIdempotent_maximalSpectrumEquiv F q j₀ hs hq₀ hr m).symm)).symm)) := by
    rw [show (⇑(((isIdempotentElem_residualIdempotent F q hs
          (surjective_app_of_surjective_app F q hs hq₀) m).cornerEquiv
        (ho.idem (maximalSpectrumEquiv F q j₀ hs hq₀ hr m))
        (RingEquiv.refl (commSectionsSubring F))
        ((RingEquiv.refl_apply (commSectionsSubring F) _).trans
          (limitLocalIdempotent_maximalSpectrumEquiv F q j₀ hs hq₀ hr m).symm)).symm)) =
        ⇑((ho.idem (maximalSpectrumEquiv F q j₀ hs hq₀ hr m)).cornerMap
          (isIdempotentElem_residualIdempotent F q hs
            (surjective_app_of_surjective_app F q hs hq₀) m)
          (NonUnitalRingHom.id (commSectionsSubring F))
          (limitLocalIdempotent_maximalSpectrumEquiv F q j₀ hs hq₀ hr m)) from
      funext fun y ↦ Subtype.ext (by simp)]
    exact IsIdempotentElem.continuous_cornerMap _ _ _ _ continuous_id
  exact hcont.comp (ho.continuous_cornerAlgEquivLocalizationAtPrime_symm
      (limitLocalIdempotent_notMem F q j₀ hs hq₀ hr)
      (maximalSpectrumEquiv F q j₀ hs hq₀ hr m))

/-- The equivalence `residualCornerEquivLocalizationAtPrime` is a homeomorphism when the coordinate
rings are topological rings and each localization carries `Localization.ringTopology`. -/
noncomputable def residualCornerHomeomorphLocalizationAtPrime
    [∀ j, TopologicalSpace (F.obj j)] [∀ j, IsTopologicalRing (F.obj j)]
    (m : MaximalSpectrum A₀) :
    (isIdempotentElem_residualIdempotent F q hs
        (surjective_app_of_surjective_app F q hs hq₀) m).Corner ≃ₜ
      Localization.AtPrime (maximalSpectrumEquiv F q j₀ hs hq₀ hr m).asIdeal where
  toEquiv := (residualCornerEquivLocalizationAtPrime F q j₀ hs hq₀ hr m).toEquiv
  continuous_toFun := continuous_residualCornerEquivLocalizationAtPrime F q j₀ hs hq₀ hr m
  continuous_invFun := continuous_residualCornerEquivLocalizationAtPrime_symm F q j₀ hs hq₀ hr m

@[simp]
theorem residualCornerHomeomorphLocalizationAtPrime_apply
    [∀ j, TopologicalSpace (F.obj j)] [∀ j, IsTopologicalRing (F.obj j)]
    (m : MaximalSpectrum A₀)
    (y : (isIdempotentElem_residualIdempotent F q hs
        (surjective_app_of_surjective_app F q hs hq₀) m).Corner) :
    residualCornerHomeomorphLocalizationAtPrime F q j₀ hs hq₀ hr m y =
      residualCornerEquivLocalizationAtPrime F q j₀ hs hq₀ hr m y := by
  rw [residualCornerHomeomorphLocalizationAtPrime]
  rfl

@[simp]
theorem residualCornerHomeomorphLocalizationAtPrime_symm_apply
    [∀ j, TopologicalSpace (F.obj j)] [∀ j, IsTopologicalRing (F.obj j)]
    (m : MaximalSpectrum A₀)
    (z : Localization.AtPrime (maximalSpectrumEquiv F q j₀ hs hq₀ hr m).asIdeal) :
    (residualCornerHomeomorphLocalizationAtPrime F q j₀ hs hq₀ hr m).symm z =
      (residualCornerEquivLocalizationAtPrime F q j₀ hs hq₀ hr m).symm z := by
  rw [residualCornerHomeomorphLocalizationAtPrime]
  rfl

end Decomposition

end TauCeti.SectionsSubring
