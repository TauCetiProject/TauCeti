/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Localization
public import TauCeti.RingTheory.Idempotents.Corner.Localization
public import TauCeti.Topology.Algebra.Ring.Basic
public import TauCeti.Topology.Algebra.Ring.Corner

/-!
# Topology of localizations via orthogonal idempotents

For a topological commutative ring `R` and a submonoid `M : Submonoid R`, Mathlib defines
`Localization.ringTopology`, the coinduced ring topology on `Localization M`. This file proves
that `algebraMap R (Localization M)` is continuous (`Localization.continuous_algebraMap`), records
its universal property (`Localization.ringTopology_le_iff`), and deduces that any ring homomorphism
`f : Localization M →+* B` into a topological ring is continuous once `f ∘ algebraMap` is
(`Localization.continuous_of_continuous_comp_algebraMap`).

The subspace topology on `IsIdempotentElem.Corner` is provided by
`TauCeti.Topology.Algebra.Ring.Corner`.
When an idempotent `e` satisfies `e ∉ m.asIdeal` and `e ∈ n.asIdeal` for every maximal ideal
`n ≠ m`, the algebraic equivalence between `he.Corner` and `Localization.AtPrime m.asIdeal` is a
homeomorphism (`IsIdempotentElem.cornerHomeomorphLocalizationAtPrime`), transferring compactness and
Hausdorffness to `Localization.AtPrime m.asIdeal`. When `R` carries an orthogonal family of
idempotents `e : MaximalSpectrum R → R` with `e m ∉ m.asIdeal`, these specialize to
`OrthogonalIdempotents.cornerHomeomorphLocalizationAtPrime`,
`OrthogonalIdempotents.compactSpace_localizationAtPrime`, and
`OrthogonalIdempotents.t2Space_localizationAtPrime`. When `MaximalSpectrum R` is finite and `e` is
complete, `CompleteOrthogonalIdempotents.toPiLocalizationHomeomorph` upgrades the product
decomposition `R ≃ₐ[R] MaximalSpectrum.PiLocalization R` to a homeomorphism.
-/

public section

namespace Localization

/-- The canonical map from a topological commutative ring to any localization is continuous for
`Localization.ringTopology`. -/
theorem continuous_algebraMap {R : Type*} [CommRing R] [TopologicalSpace R] (M : Submonoid R) :
    Continuous (algebraMap R (Localization M)) := by
  have heq : (algebraMap R (Localization M) : R → Localization M) =
      (Localization.monoidOf M).toFun :=
    funext fun x ↦ (Localization.monoidOf_eq_algebraMap x).symm
  rw [heq]
  exact RingTopology.coinduced_continuous (Localization.monoidOf M).toFun

/-- Universal property of `Localization.ringTopology`: it is `≤ b` if and only if
`algebraMap R (Localization M)` is continuous into `b`. -/
theorem ringTopology_le_iff {R : Type*} [CommRing R] [TopologicalSpace R] {M : Submonoid R}
    {b : RingTopology (Localization M)} :
    Localization.ringTopology ≤ b ↔
      @Continuous R (Localization M) inferInstance b.toTopologicalSpace
        (algebraMap R (Localization M)) := by
  have heq : (algebraMap R (Localization M) : R → Localization M) =
      (Localization.monoidOf M).toFun :=
    funext fun x ↦ (Localization.monoidOf_eq_algebraMap x).symm
  rw [Localization.ringTopology, heq]
  exact RingTopology.coinduced_le_iff

/-- A ring homomorphism out of `Localization M` (with `Localization.ringTopology`) into a
topological ring is continuous once its composition with `algebraMap` is continuous. -/
theorem continuous_of_continuous_comp_algebraMap {R B : Type*} [CommRing R] [TopologicalSpace R]
    [NonAssocRing B] [TopologicalSpace B] [IsTopologicalRing B] {M : Submonoid R}
    (f : Localization M →+* B) (h : Continuous (f ∘ algebraMap R (Localization M))) :
    Continuous f := by
  have hcont :
      @Continuous R (Localization M) inferInstance (RingTopology.induced f).toTopologicalSpace
        (algebraMap R (Localization M)) := by
    rw [RingTopology.toTopologicalSpace_induced]
    exact continuous_induced_rng.mpr h
  have hle : Localization.ringTopology.toTopologicalSpace ≤
      (RingTopology.induced f).toTopologicalSpace :=
    Localization.ringTopology_le_iff.mpr hcont
  rw [RingTopology.toTopologicalSpace_induced] at hle
  exact continuous_iff_le_induced.mpr hle

end Localization

namespace IsIdempotentElem

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {e : R} (he : IsIdempotentElem e)

omit [IsTopologicalRing R] in
/-- The equivalence between the corner `he.Corner` and `Localization.AtPrime m.asIdeal` is
continuous. -/
theorem continuous_cornerAlgEquivLocalizationAtPrime (m : MaximalSpectrum R) (hm : e ∉ m.asIdeal)
    (hn : ∀ n : MaximalSpectrum R, n ≠ m → e ∈ n.asIdeal) :
    Continuous (he.cornerAlgEquivLocalizationAtPrime m hm hn) := by
  have hfun : (he.cornerAlgEquivLocalizationAtPrime m hm hn : he.Corner →
      Localization.AtPrime m.asIdeal) =
      (algebraMap R (Localization.AtPrime m.asIdeal)) ∘ (fun y : he.Corner ↦ y.val) :=
    funext fun y ↦ he.cornerAlgEquivLocalizationAtPrime_apply m hm hn y
  rw [hfun]
  exact (Localization.continuous_algebraMap m.asIdeal.primeCompl).comp
    (Corner.continuous_val he)

/-- The inverse map from `Localization.AtPrime m.asIdeal` (with `Localization.ringTopology`) to the
corner `he.Corner` is continuous. -/
theorem continuous_cornerAlgEquivLocalizationAtPrime_symm (m : MaximalSpectrum R)
    (hm : e ∉ m.asIdeal) (hn : ∀ n : MaximalSpectrum R, n ≠ m → e ∈ n.asIdeal) :
    Continuous (he.cornerAlgEquivLocalizationAtPrime m hm hn).symm := by
  refine Localization.continuous_of_continuous_comp_algebraMap
    (he.cornerAlgEquivLocalizationAtPrime m hm hn).symm.toRingHom ?_
  have heq :
      ((he.cornerAlgEquivLocalizationAtPrime m hm hn).symm.toRingHom ∘
        algebraMap R (Localization.AtPrime m.asIdeal)) =
        fun x : R ↦ algebraMap R he.Corner x :=
    funext fun x ↦ he.cornerAlgEquivLocalizationAtPrime_symm_algebraMap m hm hn x
  rw [heq]
  refine (Corner.continuous_iff he).mpr ?_
  simp only [Corner.val_algebraMap, smul_eq_mul]
  exact continuous_id.mul continuous_const

/-- The canonical homeomorphism between the corner `he.Corner` and
`Localization.AtPrime m.asIdeal` equipped with `Localization.ringTopology`. -/
noncomputable def cornerHomeomorphLocalizationAtPrime (m : MaximalSpectrum R) (hm : e ∉ m.asIdeal)
    (hn : ∀ n : MaximalSpectrum R, n ≠ m → e ∈ n.asIdeal) :
    he.Corner ≃ₜ Localization.AtPrime m.asIdeal where
  toEquiv := (he.cornerAlgEquivLocalizationAtPrime m hm hn).toEquiv
  continuous_toFun := he.continuous_cornerAlgEquivLocalizationAtPrime m hm hn
  continuous_invFun := he.continuous_cornerAlgEquivLocalizationAtPrime_symm m hm hn

@[simp]
theorem cornerHomeomorphLocalizationAtPrime_apply (m : MaximalSpectrum R) (hm : e ∉ m.asIdeal)
    (hn : ∀ n : MaximalSpectrum R, n ≠ m → e ∈ n.asIdeal) (y : he.Corner) :
    he.cornerHomeomorphLocalizationAtPrime m hm hn y =
      he.cornerAlgEquivLocalizationAtPrime m hm hn y := by
  rw [cornerHomeomorphLocalizationAtPrime]
  rfl

@[simp]
theorem cornerHomeomorphLocalizationAtPrime_symm_apply (m : MaximalSpectrum R) (hm : e ∉ m.asIdeal)
    (hn : ∀ n : MaximalSpectrum R, n ≠ m → e ∈ n.asIdeal) (z : Localization.AtPrime m.asIdeal) :
    (he.cornerHomeomorphLocalizationAtPrime m hm hn).symm z =
      (he.cornerAlgEquivLocalizationAtPrime m hm hn).symm z := by
  rw [cornerHomeomorphLocalizationAtPrime]
  rfl

omit [IsTopologicalRing R] in
include he in
/-- When `R` is compact, `Localization.AtPrime m.asIdeal` is compact for
`Localization.ringTopology`. -/
theorem compactSpace_localizationAtPrime [CompactSpace R] (m : MaximalSpectrum R)
    (hm : e ∉ m.asIdeal) (hn : ∀ n : MaximalSpectrum R, n ≠ m → e ∈ n.asIdeal) :
    CompactSpace (Localization.AtPrime m.asIdeal) := by
  have hsurj : Function.Surjective (algebraMap R (Localization.AtPrime m.asIdeal)) := fun z ↦
    ⟨((he.cornerAlgEquivLocalizationAtPrime m hm hn).symm z).val, by
      rw [← he.cornerAlgEquivLocalizationAtPrime_apply m hm hn, AlgEquiv.apply_symm_apply]⟩
  exact ⟨hsurj.range_eq ▸ isCompact_range (Localization.continuous_algebraMap m.asIdeal.primeCompl)⟩

include he in
/-- When `R` is Hausdorff, `Localization.AtPrime m.asIdeal` is Hausdorff for
`Localization.ringTopology`. -/
theorem t2Space_localizationAtPrime [T2Space R] (m : MaximalSpectrum R) (hm : e ∉ m.asIdeal)
    (hn : ∀ n : MaximalSpectrum R, n ≠ m → e ∈ n.asIdeal) :
    T2Space (Localization.AtPrime m.asIdeal) :=
  (he.cornerHomeomorphLocalizationAtPrime m hm hn).t2Space

end IsIdempotentElem

namespace OrthogonalIdempotents

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {e : MaximalSpectrum R → R} (he : OrthogonalIdempotents e) (hmem : ∀ m, e m ∉ m.asIdeal)

omit [IsTopologicalRing R] in
/-- The equivalence between the corner `(he.idem m).Corner` and `Localization.AtPrime m.asIdeal`
is continuous. -/
theorem continuous_cornerAlgEquivLocalizationAtPrime (m : MaximalSpectrum R) :
    Continuous (he.cornerAlgEquivLocalizationAtPrime hmem m) := by
  rw [cornerAlgEquivLocalizationAtPrime_eq]
  exact (he.idem m).continuous_cornerAlgEquivLocalizationAtPrime m (hmem m)
    fun _ hnm ↦ he.mem_asIdeal_of_ne hmem hnm.symm

/-- The inverse map from `Localization.AtPrime m.asIdeal` (with `Localization.ringTopology`) to the
corner `(he.idem m).Corner` is continuous. -/
theorem continuous_cornerAlgEquivLocalizationAtPrime_symm (m : MaximalSpectrum R) :
    Continuous (he.cornerAlgEquivLocalizationAtPrime hmem m).symm := by
  rw [cornerAlgEquivLocalizationAtPrime_eq]
  exact (he.idem m).continuous_cornerAlgEquivLocalizationAtPrime_symm m (hmem m)
    fun _ hnm ↦ he.mem_asIdeal_of_ne hmem hnm.symm

/-- The canonical homeomorphism between the corner `(he.idem m).Corner` and
`Localization.AtPrime m.asIdeal` equipped with `Localization.ringTopology`. -/
noncomputable def cornerHomeomorphLocalizationAtPrime (m : MaximalSpectrum R) :
    (he.idem m).Corner ≃ₜ Localization.AtPrime m.asIdeal :=
  (he.idem m).cornerHomeomorphLocalizationAtPrime m (hmem m)
    fun _ hnm ↦ he.mem_asIdeal_of_ne hmem hnm.symm

@[simp]
theorem cornerHomeomorphLocalizationAtPrime_apply (m : MaximalSpectrum R)
    (y : (he.idem m).Corner) :
    he.cornerHomeomorphLocalizationAtPrime hmem m y =
      he.cornerAlgEquivLocalizationAtPrime hmem m y := by
  rw [cornerAlgEquivLocalizationAtPrime_eq]
  exact (he.idem m).cornerHomeomorphLocalizationAtPrime_apply m (hmem m)
    (fun _ hnm ↦ he.mem_asIdeal_of_ne hmem hnm.symm) y

@[simp]
theorem cornerHomeomorphLocalizationAtPrime_symm_apply (m : MaximalSpectrum R)
    (z : Localization.AtPrime m.asIdeal) :
    (he.cornerHomeomorphLocalizationAtPrime hmem m).symm z =
      (he.cornerAlgEquivLocalizationAtPrime hmem m).symm z := by
  rw [cornerAlgEquivLocalizationAtPrime_eq]
  exact (he.idem m).cornerHomeomorphLocalizationAtPrime_symm_apply m (hmem m)
    (fun _ hnm ↦ he.mem_asIdeal_of_ne hmem hnm.symm) z

omit [IsTopologicalRing R] in
include he hmem in
/-- When `R` is compact, each localization `Localization.AtPrime m.asIdeal` is compact for
`Localization.ringTopology`. -/
theorem compactSpace_localizationAtPrime [CompactSpace R] (m : MaximalSpectrum R) :
    CompactSpace (Localization.AtPrime m.asIdeal) :=
  (he.idem m).compactSpace_localizationAtPrime m (hmem m)
    fun _ hnm ↦ he.mem_asIdeal_of_ne hmem hnm.symm

include he hmem in
/-- When `R` is Hausdorff, each localization `Localization.AtPrime m.asIdeal` is Hausdorff for
`Localization.ringTopology`. -/
theorem t2Space_localizationAtPrime [T2Space R] (m : MaximalSpectrum R) :
    T2Space (Localization.AtPrime m.asIdeal) :=
  (he.idem m).t2Space_localizationAtPrime m (hmem m)
    fun _ hnm ↦ he.mem_asIdeal_of_ne hmem hnm.symm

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
    funext fun x ↦ he.toPiLocalizationEquiv_apply_apply hmem x m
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
