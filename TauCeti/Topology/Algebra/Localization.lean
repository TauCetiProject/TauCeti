/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Localization
public import TauCeti.RingTheory.Idempotents.Corner.Localization

/-!
# Topology of localizations via orthogonal idempotents

For a topological commutative ring `R` and a submonoid `M : Submonoid R`, Mathlib endows
`Localization M` with `Localization.ringTopology`, the coinduced ring topology making
`algebraMap R (Localization M)` continuous (`Localization.continuous_algebraMap`).

When `R` carries an orthogonal family of idempotents `e : MaximalSpectrum R → R` with
`e m ∉ m.asIdeal`, each corner `(he.idem m).Corner` inherits the subspace topology from `R`,
making it a topological ring (`IsIdempotentElem.Corner.instIsTopologicalRing`), and the algebraic
equivalence with `Localization.AtPrime m.asIdeal` is a homeomorphism
(`OrthogonalIdempotents.cornerHomeomorphLocalizationAtPrime`). When `MaximalSpectrum R` is
finite and `e` is complete, `CompleteOrthogonalIdempotents.toPiLocalizationHomeomorph` upgrades
the product decomposition `R ≃ₐ[R] MaximalSpectrum.PiLocalization R` to a homeomorphism; in
particular, compactness and Hausdorffness pass from `R` to each localization
`Localization.AtPrime m.asIdeal`.
-/

public section

namespace Localization

/-- The canonical map from a topological commutative ring to any localization is continuous for
`Localization.ringTopology`. -/
theorem continuous_algebraMap {R : Type*} [CommRing R] [TopologicalSpace R] (M : Submonoid R) :
    Continuous (algebraMap R (Localization M)) :=
  RingTopology.coinduced_continuous (Localization.monoidOf M).toFun

end Localization

namespace IsIdempotentElem.Corner

section Ring

variable {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e)

instance instTopologicalSpace [TopologicalSpace R] : TopologicalSpace he.Corner :=
  TopologicalSpace.induced (fun y : he.Corner ↦ y.val) inferInstance

theorem continuous_val [TopologicalSpace R] : Continuous (fun y : he.Corner ↦ y.val) :=
  continuous_induced_dom

instance instT2Space [TopologicalSpace R] [T2Space R] : T2Space he.Corner :=
  T2Space.of_injective_continuous Subtype.val_injective (continuous_val he)

instance instIsTopologicalRing [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalRing he.Corner where
  continuous_add := continuous_induced_rng.mpr
    ((continuous_val he).fst'.add (continuous_val he).snd')
  continuous_mul := continuous_induced_rng.mpr
    ((continuous_val he).fst'.mul (continuous_val he).snd')
  continuous_neg := continuous_induced_rng.mpr (continuous_val he).neg

instance instCompactSpace [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] :
    CompactSpace he.Corner := by
  have hcomp : Continuous (he.compress : R → he.Corner) :=
    continuous_induced_rng.mpr <| by
      simp only [Function.comp_def, he.val_compress]
      exact (continuous_const.mul continuous_id).mul continuous_const
  have hsurj : Function.Surjective (he.compress : R → he.Corner) :=
    fun y ↦ ⟨y.val, he.compress_val y⟩
  exact ⟨hsurj.range_eq ▸ isCompact_range hcomp⟩

end Ring

end IsIdempotentElem.Corner

namespace OrthogonalIdempotents

private def ringTopologyInduced {A B : Type*} [Ring A] [Ring B] [TopologicalSpace B]
    [IsTopologicalRing B] (f : A →+* B) : RingTopology A :=
  letI : TopologicalSpace A := TopologicalSpace.induced f inferInstance
  { continuous_add := continuous_induced_rng.mpr (by
      have h : Continuous fun p : A × A ↦ f p.1 + f p.2 :=
        continuous_induced_dom.fst'.add continuous_induced_dom.snd'
      simpa [Function.comp_def] using h)
    continuous_mul := continuous_induced_rng.mpr (by
      have h : Continuous fun p : A × A ↦ f p.1 * f p.2 :=
        continuous_induced_dom.fst'.mul continuous_induced_dom.snd'
      simpa [Function.comp_def] using h)
    continuous_neg := continuous_induced_rng.mpr (by
      have h : Continuous fun x : A ↦ -f x := continuous_induced_dom.neg
      simpa [Function.comp_def] using h) }

private theorem continuous_ringTopologyInduced {A B C : Type*} [Ring A] [Ring B]
    [TopologicalSpace B] [IsTopologicalRing B] [TopologicalSpace C] (f : A →+* B) (g : C → A)
    (h : Continuous (f ∘ g)) :
    @Continuous C A inferInstance (ringTopologyInduced f).toTopologicalSpace g :=
  continuous_induced_rng.mpr h

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {e : MaximalSpectrum R → R} (he : OrthogonalIdempotents e) (hmem : ∀ m, e m ∉ m.asIdeal)

omit [IsTopologicalRing R] in
/-- The equivalence between the corner `(he.idem m).Corner` and `Localization.AtPrime m.asIdeal`
is continuous. -/
theorem continuous_cornerAlgEquivLocalizationAtPrime (m : MaximalSpectrum R) :
    Continuous (he.cornerAlgEquivLocalizationAtPrime hmem m) := by
  have hfun : (he.cornerAlgEquivLocalizationAtPrime hmem m : (he.idem m).Corner →
      Localization.AtPrime m.asIdeal) =
      (algebraMap R (Localization.AtPrime m.asIdeal)) ∘ (fun y : (he.idem m).Corner ↦ y.val) :=
    funext fun y ↦ he.cornerAlgEquivLocalizationAtPrime_apply hmem m y
  rw [hfun]
  exact (Localization.continuous_algebraMap m.asIdeal.primeCompl).comp
    (IsIdempotentElem.Corner.continuous_val (he.idem m))

/-- The inverse map from `Localization.AtPrime m.asIdeal` (with `Localization.ringTopology`) to the
corner `(he.idem m).Corner` is continuous. -/
theorem continuous_cornerAlgEquivLocalizationAtPrime_symm (m : MaximalSpectrum R) :
    Continuous (he.cornerAlgEquivLocalizationAtPrime hmem m).symm := by
  let ψ := (he.cornerAlgEquivLocalizationAtPrime hmem m).symm
  let b : RingTopology (Localization.AtPrime m.asIdeal) := ringTopologyInduced ψ.toRingHom
  have hcomp : Continuous (ψ ∘ algebraMap R (Localization.AtPrime m.asIdeal)) := by
    have heq : (ψ ∘ algebraMap R (Localization.AtPrime m.asIdeal)) =
        fun x : R ↦ algebraMap R (he.idem m).Corner x :=
      funext fun x ↦ he.cornerAlgEquivLocalizationAtPrime_symm_algebraMap hmem m x
    rw [heq]
    refine continuous_induced_rng.mpr ?_
    simp only [Function.comp_def, IsIdempotentElem.Corner.val_algebraMap, smul_eq_mul]
    exact continuous_id.mul continuous_const
  have hcont : @Continuous _ _ inferInstance b.toTopologicalSpace
      (Localization.monoidOf m.asIdeal.primeCompl).toFun :=
    continuous_ringTopologyInduced ψ.toRingHom _ hcomp
  have hle : Localization.ringTopology (M := m.asIdeal.primeCompl) ≤ b :=
    sInf_le (continuous_iff_coinduced_le.mp hcont)
  exact continuous_iff_le_induced.mpr hle

/-- The canonical homeomorphism between the corner `(he.idem m).Corner` and
`Localization.AtPrime m.asIdeal` equipped with `Localization.ringTopology`. -/
noncomputable def cornerHomeomorphLocalizationAtPrime (m : MaximalSpectrum R) :
    (he.idem m).Corner ≃ₜ Localization.AtPrime m.asIdeal where
  toEquiv := (he.cornerAlgEquivLocalizationAtPrime hmem m).toEquiv
  continuous_toFun := he.continuous_cornerAlgEquivLocalizationAtPrime hmem m
  continuous_invFun := he.continuous_cornerAlgEquivLocalizationAtPrime_symm hmem m

@[simp]
theorem cornerHomeomorphLocalizationAtPrime_apply (m : MaximalSpectrum R)
    (y : (he.idem m).Corner) :
    he.cornerHomeomorphLocalizationAtPrime hmem m y =
      he.cornerAlgEquivLocalizationAtPrime hmem m y := by
  rw [cornerHomeomorphLocalizationAtPrime]
  rfl

@[simp]
theorem cornerHomeomorphLocalizationAtPrime_symm_apply (m : MaximalSpectrum R)
    (z : Localization.AtPrime m.asIdeal) :
    (he.cornerHomeomorphLocalizationAtPrime hmem m).symm z =
      (he.cornerAlgEquivLocalizationAtPrime hmem m).symm z := by
  rw [cornerHomeomorphLocalizationAtPrime]
  rfl

include he hmem in
/-- When `R` is compact, each localization `Localization.AtPrime m.asIdeal` is compact for
`Localization.ringTopology`. -/
theorem compactSpace_localizationAtPrime [CompactSpace R] (m : MaximalSpectrum R) :
    CompactSpace (Localization.AtPrime m.asIdeal) :=
  (he.cornerHomeomorphLocalizationAtPrime hmem m).compactSpace

include he hmem in
/-- When `R` is Hausdorff, each localization `Localization.AtPrime m.asIdeal` is Hausdorff for
`Localization.ringTopology`. -/
theorem t2Space_localizationAtPrime [T2Space R] (m : MaximalSpectrum R) :
    T2Space (Localization.AtPrime m.asIdeal) :=
  (he.cornerHomeomorphLocalizationAtPrime hmem m).t2Space

end OrthogonalIdempotents

namespace CompleteOrthogonalIdempotents

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Fintype (MaximalSpectrum R)] {e : MaximalSpectrum R → R} (he : CompleteOrthogonalIdempotents e)
  (hmem : ∀ m, e m ∉ m.asIdeal)

omit [IsTopologicalRing R] in
/-- The canonical map `toPiLocalizationEquiv` is continuous when each localization carries
`Localization.ringTopology`. -/
theorem continuous_toPiLocalizationEquiv : Continuous (he.toPiLocalizationEquiv hmem) := by
  refine continuous_pi fun m ↦ ?_
  have hfun : (fun x : R ↦ he.toPiLocalizationEquiv hmem x m) =
      algebraMap R (Localization.AtPrime m.asIdeal) :=
    funext fun x ↦ he.toPiLocalizationEquiv_apply hmem x m
  rw [hfun]
  exact Localization.continuous_algebraMap m.asIdeal.primeCompl

/-- The inverse of `toPiLocalizationEquiv` is continuous. -/
theorem continuous_toPiLocalizationEquiv_symm :
    Continuous (he.toPiLocalizationEquiv hmem).symm := by
  have hfun : (he.toPiLocalizationEquiv hmem).symm = fun y : MaximalSpectrum.PiLocalization R ↦
      ∑ m : MaximalSpectrum R,
        ((he.toOrthogonalIdempotents.cornerAlgEquivLocalizationAtPrime hmem m).symm (y m)).val :=
    funext fun y ↦ he.toPiLocalizationEquiv_symm_apply hmem y
  rw [hfun]
  refine continuous_finsetSum Finset.univ fun m _ ↦ ?_
  exact (IsIdempotentElem.Corner.continuous_val (he.idem m)).comp
    ((he.toOrthogonalIdempotents.continuous_cornerAlgEquivLocalizationAtPrime_symm hmem m).comp
      (continuous_apply m))

/-- The canonical homeomorphism between `R` and the product of its localizations
`MaximalSpectrum.PiLocalization R`, where each factor carries `Localization.ringTopology`. -/
noncomputable def toPiLocalizationHomeomorph : R ≃ₜ MaximalSpectrum.PiLocalization R where
  toEquiv := (he.toPiLocalizationEquiv hmem).toEquiv
  continuous_toFun := he.continuous_toPiLocalizationEquiv hmem
  continuous_invFun := he.continuous_toPiLocalizationEquiv_symm hmem

@[simp]
theorem toPiLocalizationHomeomorph_apply (x : R) :
    he.toPiLocalizationHomeomorph hmem x = he.toPiLocalizationEquiv hmem x := by
  rw [toPiLocalizationHomeomorph]
  rfl

@[simp]
theorem toPiLocalizationHomeomorph_symm_apply (y : MaximalSpectrum.PiLocalization R) :
    (he.toPiLocalizationHomeomorph hmem).symm y = (he.toPiLocalizationEquiv hmem).symm y := by
  rw [toPiLocalizationHomeomorph]
  rfl

end CompleteOrthogonalIdempotents
