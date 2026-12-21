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
* `TauCeti.SectionsSubring.localizationPiHomeomorph`: the canonical ring isomorphism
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

private noncomputable abbrev fintypeMaximalSpectrum :
    Fintype (MaximalSpectrum (commSectionsSubring F)) :=
  haveI := finite_maximalSpectrum F q j₀ hs hq₀ hr
  Fintype.ofFinite _

/-- `localizationPiEquiv` is continuous when each localization factor carries Mathlib's
`Localization.ringTopology`. -/
theorem continuous_localizationPiEquiv [∀ j, TopologicalSpace (F.obj j)] :
    Continuous (localizationPiEquiv F q j₀ hs hq₀ hr) := by
  refine continuous_pi fun m ↦ ?_
  have hfun : (fun x : commSectionsSubring F ↦ localizationPiEquiv F q j₀ hs hq₀ hr x m) =
      algebraMap _ (Localization.AtPrime m.asIdeal) :=
    funext fun x ↦ localizationPiEquiv_apply F q j₀ hs hq₀ hr x m
  rw [hfun]
  exact Localization.continuous_algebraMap m.asIdeal.primeCompl

/-- The inverse of `localizationPiEquiv` is continuous when each coordinate ring is a
topological ring and each localization carries `Localization.ringTopology`. -/
theorem continuous_localizationPiEquiv_symm [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)] :
    Continuous (localizationPiEquiv F q j₀ hs hq₀ hr).symm := by
  let := fintypeMaximalSpectrum F q j₀ hs hq₀ hr
  let hc := completeOrthogonalIdempotents_limitLocalIdempotent F q j₀ hs hq₀ hr
  let hmem := limitLocalIdempotent_notMem F q j₀ hs hq₀ hr
  have hfun : ((localizationPiEquiv F q j₀ hs hq₀ hr).symm :
      MaximalSpectrum.PiLocalization (commSectionsSubring F) → commSectionsSubring F) =
      (hc.toPiLocalizationEquiv hmem).symm := by
    funext y
    apply (localizationPiEquiv F q j₀ hs hq₀ hr).injective
    ext m
    rw [RingEquiv.apply_symm_apply, localizationPiEquiv_apply,
      ← CompleteOrthogonalIdempotents.toPiLocalizationEquiv_apply hc hmem _ m,
      AlgEquiv.apply_symm_apply]
  rw [hfun]
  exact hc.continuous_toPiLocalizationEquiv_symm hmem

/-- The canonical homeomorphism between the inverse-limit ring and the product of its
localizations at maximal ideals, each carrying `Localization.ringTopology`. -/
noncomputable def localizationPiHomeomorph [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)] :
    commSectionsSubring F ≃ₜ MaximalSpectrum.PiLocalization (commSectionsSubring F) where
  toEquiv := (localizationPiEquiv F q j₀ hs hq₀ hr).toEquiv
  continuous_toFun := continuous_localizationPiEquiv F q j₀ hs hq₀ hr
  continuous_invFun := continuous_localizationPiEquiv_symm F q j₀ hs hq₀ hr

@[simp]
theorem localizationPiHomeomorph_apply [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)] (x : commSectionsSubring F) :
    localizationPiHomeomorph F q j₀ hs hq₀ hr x = localizationPiEquiv F q j₀ hs hq₀ hr x := by
  rw [localizationPiHomeomorph]
  rfl

@[simp]
theorem localizationPiHomeomorph_symm_apply [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)]
    (y : MaximalSpectrum.PiLocalization (commSectionsSubring F)) :
    (localizationPiHomeomorph F q j₀ hs hq₀ hr).symm y =
      (localizationPiEquiv F q j₀ hs hq₀ hr).symm y := by
  rw [localizationPiHomeomorph]
  rfl

include hs hq₀ hr in
/-- Each localization factor `Localization.AtPrime m.asIdeal` of the inverse-limit ring is compact
for `Localization.ringTopology` when the coordinate rings are compact Hausdorff with continuous
transition maps. -/
theorem compactSpace_localizationAtPrime [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)] [∀ j, CompactSpace (F.obj j)] [∀ j, T2Space (F.obj j)]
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

/-- `residualCornerEquivLocalizationAtPrime` is continuous when the localization carries
`Localization.ringTopology`. -/
theorem continuous_residualCornerEquivLocalizationAtPrime
    [∀ j, TopologicalSpace (F.obj j)] (m : MaximalSpectrum A₀) :
    Continuous (residualCornerEquivLocalizationAtPrime F q j₀ hs hq₀ hr m) := by
  let := fintypeMaximalSpectrum F q j₀ hs hq₀ hr
  let hc := completeOrthogonalIdempotents_limitLocalIdempotent F q j₀ hs hq₀ hr
  let hmem := limitLocalIdempotent_notMem F q j₀ hs hq₀ hr
  let he := isIdempotentElem_residualIdempotent F q hs
    (surjective_app_of_surjective_app F q hs hq₀) m
  let he' := hc.idem (maximalSpectrumEquiv F q j₀ hs hq₀ hr m)
  let idHom := NonUnitalRingHom.id (commSectionsSubring F)
  let h : idHom (residualIdempotent F q hs
      (surjective_app_of_surjective_app F q hs hq₀) m) =
      limitLocalIdempotent F q j₀ hs hq₀ hr (maximalSpectrumEquiv F q j₀ hs hq₀ hr m) :=
    (limitLocalIdempotent_maximalSpectrumEquiv F q j₀ hs hq₀ hr m).symm
  have hfun : (residualCornerEquivLocalizationAtPrime F q j₀ hs hq₀ hr m :
      he.Corner → Localization.AtPrime (maximalSpectrumEquiv F q j₀ hs hq₀ hr m).asIdeal) =
      (hc.toOrthogonalIdempotents.cornerAlgEquivLocalizationAtPrime hmem
        (maximalSpectrumEquiv F q j₀ hs hq₀ hr m)) ∘ (he.cornerMap he' idHom h) := by
    funext y
    simp only [Function.comp_apply, residualCornerEquivLocalizationAtPrime_apply,
      OrthogonalIdempotents.cornerAlgEquivLocalizationAtPrime_apply,
      IsIdempotentElem.val_cornerMap, idHom, NonUnitalRingHom.id_apply]
  rw [hfun]
  exact (hc.toOrthogonalIdempotents.continuous_cornerAlgEquivLocalizationAtPrime hmem
    (maximalSpectrumEquiv F q j₀ hs hq₀ hr m)).comp
      (he.continuous_cornerMap he' idHom h continuous_id)

/-- The inverse of `residualCornerEquivLocalizationAtPrime` is continuous when the coordinate rings
are topological rings and the localization carries `Localization.ringTopology`. -/
theorem continuous_residualCornerEquivLocalizationAtPrime_symm
    [∀ j, TopologicalSpace (F.obj j)] [∀ j, IsTopologicalRing (F.obj j)]
    (m : MaximalSpectrum A₀) :
    Continuous (residualCornerEquivLocalizationAtPrime F q j₀ hs hq₀ hr m).symm := by
  let := fintypeMaximalSpectrum F q j₀ hs hq₀ hr
  let hc := completeOrthogonalIdempotents_limitLocalIdempotent F q j₀ hs hq₀ hr
  let hmem := limitLocalIdempotent_notMem F q j₀ hs hq₀ hr
  let he := isIdempotentElem_residualIdempotent F q hs
    (surjective_app_of_surjective_app F q hs hq₀) m
  let he' := hc.idem (maximalSpectrumEquiv F q j₀ hs hq₀ hr m)
  let idHom := NonUnitalRingHom.id (commSectionsSubring F)
  let h : idHom (residualIdempotent F q hs
      (surjective_app_of_surjective_app F q hs hq₀) m) =
      limitLocalIdempotent F q j₀ hs hq₀ hr (maximalSpectrumEquiv F q j₀ hs hq₀ hr m) :=
    (limitLocalIdempotent_maximalSpectrumEquiv F q j₀ hs hq₀ hr m).symm
  have hfun : ((residualCornerEquivLocalizationAtPrime F q j₀ hs hq₀ hr m).symm :
      Localization.AtPrime (maximalSpectrumEquiv F q j₀ hs hq₀ hr m).asIdeal → he.Corner) =
      (he'.cornerMap he idHom h.symm) ∘
        (hc.toOrthogonalIdempotents.cornerAlgEquivLocalizationAtPrime hmem
          (maximalSpectrumEquiv F q j₀ hs hq₀ hr m)).symm := by
    funext z
    apply (residualCornerEquivLocalizationAtPrime F q j₀ hs hq₀ hr m).injective
    simp only [Function.comp_apply, RingEquiv.apply_symm_apply,
      residualCornerEquivLocalizationAtPrime_apply, IsIdempotentElem.val_cornerMap,
      idHom, NonUnitalRingHom.id_apply]
    rw [← OrthogonalIdempotents.cornerAlgEquivLocalizationAtPrime_apply
        hc.toOrthogonalIdempotents hmem (maximalSpectrumEquiv F q j₀ hs hq₀ hr m),
      AlgEquiv.apply_symm_apply]
  rw [hfun]
  exact (he'.continuous_cornerMap he idHom h.symm continuous_id).comp
    (hc.toOrthogonalIdempotents.continuous_cornerAlgEquivLocalizationAtPrime_symm hmem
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
