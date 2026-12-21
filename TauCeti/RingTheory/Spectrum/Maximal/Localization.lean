/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Spectrum.Maximal.Localization
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Local idempotents for rings with discrete prime spectrum

Whenever a commutative ring `R` has discrete `PrimeSpectrum R` (for example when `R` is finite or
Artinian; `PrimeSpectrum.instDiscreteTopologyOfFinite` supplies the instance for finite rings),
pulling back `Pi.single m 1` along Mathlib's `MaximalSpectrum.toPiLocalizationEquiv R` produces the
canonical family of local idempotents `MaximalSpectrum.localIdempotent m` separating the maximal
ideals (`MaximalSpectrum.completeOrthogonalIdempotents_localIdempotent`,
`MaximalSpectrum.localIdempotent_notMem`, `MaximalSpectrum.localIdempotent_mem_of_ne`), and every
surjective ring homomorphism preserves these idempotents under pullback of maximal ideals
(`RingHom.map_localIdempotent_comap`).
-/

public section

namespace PrimeSpectrum

/-- Every finite commutative ring has discrete prime spectrum (since it is Artinian). -/
instance (priority := low) instDiscreteTopologyOfFinite (R : Type*) [CommRing R] [Finite R] :
    DiscreteTopology (PrimeSpectrum R) :=
  haveI : IsArtinianRing R := isArtinian_of_finite
  inferInstance

end PrimeSpectrum

namespace MaximalSpectrum

variable {R : Type*} [CommRing R] [DiscreteTopology (PrimeSpectrum R)]

/-- The canonical idempotent of `R` (with discrete `PrimeSpectrum R`) supported at the maximal
ideal `m` and vanishing in all other localizations `Localization.AtPrime n.asIdeal`. -/
noncomputable def localIdempotent (m : MaximalSpectrum R) : R :=
  letI := Classical.decEq (MaximalSpectrum R)
  (MaximalSpectrum.toPiLocalizationEquiv R).symm (Pi.single m 1)

@[simp]
theorem algebraMap_localIdempotent_self (m : MaximalSpectrum R) :
    algebraMap R (Localization.AtPrime m.asIdeal) (localIdempotent m) = 1 := by
  classical
  have h := congr_fun
    ((MaximalSpectrum.toPiLocalizationEquiv R).apply_symm_apply
      (Pi.single m (1 : Localization.AtPrime m.asIdeal))) m
  simpa [localIdempotent] using h

@[simp]
theorem algebraMap_localIdempotent_of_ne {m n : MaximalSpectrum R} (h : n ≠ m) :
    algebraMap R (Localization.AtPrime n.asIdeal) (localIdempotent m) = 0 := by
  classical
  have h' := congr_fun
    ((MaximalSpectrum.toPiLocalizationEquiv R).apply_symm_apply
      (Pi.single m (1 : Localization.AtPrime m.asIdeal))) n
  simpa [localIdempotent, h] using h'

/-- In a ring with discrete `PrimeSpectrum R` and finite `MaximalSpectrum R`, the local
idempotents form a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_localIdempotent [Fintype (MaximalSpectrum R)] :
    CompleteOrthogonalIdempotents (localIdempotent (R := R)) := by
  let := Classical.decEq (MaximalSpectrum R)
  exact (CompleteOrthogonalIdempotents.single
    fun m : MaximalSpectrum R ↦ Localization.AtPrime m.asIdeal).map
    (MaximalSpectrum.toPiLocalizationEquiv R).symm.toRingHom

/-- Each `MaximalSpectrum.localIdempotent m` is idempotent. -/
theorem isIdempotentElem_localIdempotent (m : MaximalSpectrum R) :
    IsIdempotentElem (localIdempotent m) := by
  have : Finite (MaximalSpectrum R) :=
    finite_of_toPiLocalization_surjective
      (PrimeSpectrum.maximalSpectrumToPiLocalization_surjective_of_discreteTopology R)
  let : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  exact (completeOrthogonalIdempotents_localIdempotent (R := R)).idem m

/-- Distinct local idempotents are orthogonal. -/
theorem localIdempotent_mul_of_ne {m n : MaximalSpectrum R} (h : m ≠ n) :
    localIdempotent m * localIdempotent n = 0 := by
  have : Finite (MaximalSpectrum R) :=
    finite_of_toPiLocalization_surjective
      (PrimeSpectrum.maximalSpectrumToPiLocalization_surjective_of_discreteTopology R)
  let : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  exact (completeOrthogonalIdempotents_localIdempotent (R := R)).ortho h

/-- The local idempotents sum to `1` when `MaximalSpectrum R` is finite. -/
theorem sum_localIdempotent [Fintype (MaximalSpectrum R)] :
    ∑ m : MaximalSpectrum R, localIdempotent m = 1 :=
  (completeOrthogonalIdempotents_localIdempotent (R := R)).complete

/-- The local idempotent `localIdempotent m` does not lie in `m.asIdeal`. -/
theorem localIdempotent_notMem (m : MaximalSpectrum R) : localIdempotent m ∉ m.asIdeal := by
  intro hm
  have h := (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (Localization.AtPrime m.asIdeal) m.asIdeal (localIdempotent m)).2 hm
  rw [algebraMap_localIdempotent_self] at h
  exact (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime m.asIdeal)).ne_top
    ((Ideal.eq_top_iff_one _).mpr h)

/-- For `m ≠ n`, the local idempotent `localIdempotent m` lies in `n.asIdeal`. -/
theorem localIdempotent_mem_of_ne {m n : MaximalSpectrum R} (h : m ≠ n) :
    localIdempotent m ∈ n.asIdeal := by
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime n.asIdeal) n.asIdeal,
    algebraMap_localIdempotent_of_ne h.symm]
  exact Ideal.zero_mem _

end MaximalSpectrum

namespace RingHom

/-- A surjective ring homomorphism between rings with discrete prime spectra maps the local
idempotent at `m.asIdeal.comap f` to the local idempotent at `m`. -/
theorem map_localIdempotent_comap {R S : Type*} [CommRing R] [CommRing S]
    [DiscreteTopology (PrimeSpectrum R)] [DiscreteTopology (PrimeSpectrum S)]
    (f : R →+* S) (hf : Function.Surjective f) (m : MaximalSpectrum S) :
    f (MaximalSpectrum.localIdempotent
        ⟨m.asIdeal.comap f, Ideal.comap_isMaximal_of_surjective f hf⟩) =
      MaximalSpectrum.localIdempotent m := by
  apply MaximalSpectrum.toPiLocalization_injective S
  ext n
  let m' : MaximalSpectrum R := ⟨m.asIdeal.comap f, Ideal.comap_isMaximal_of_surjective f hf⟩
  let n' : MaximalSpectrum R := ⟨n.asIdeal.comap f, Ideal.comap_isMaximal_of_surjective f hf⟩
  have hloc : algebraMap S (Localization.AtPrime n.asIdeal)
      (f (MaximalSpectrum.localIdempotent m')) =
      Localization.localRingHom n'.asIdeal n.asIdeal f rfl
        (algebraMap R (Localization.AtPrime n'.asIdeal) (MaximalSpectrum.localIdempotent m')) :=
    (Localization.localRingHom_to_map n'.asIdeal n.asIdeal f rfl _).symm
  simp only [MaximalSpectrum.toPiLocalization_apply_apply]
  rw [hloc]
  by_cases hnm : n = m
  · subst hnm
    rw [MaximalSpectrum.algebraMap_localIdempotent_self,
      MaximalSpectrum.algebraMap_localIdempotent_self, map_one]
  · have hne : n' ≠ m' := fun h ↦ hnm <| MaximalSpectrum.ext <|
      (Ideal.comap_injective_of_surjective f hf) (congrArg MaximalSpectrum.asIdeal h)
    rw [MaximalSpectrum.algebraMap_localIdempotent_of_ne hne,
      MaximalSpectrum.algebraMap_localIdempotent_of_ne hnm, map_zero]

end RingHom
