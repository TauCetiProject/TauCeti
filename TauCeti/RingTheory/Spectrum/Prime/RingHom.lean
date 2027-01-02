/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.Maps

/-!
# Contraction along surjections on prime spectra

`RingHom.primeSpectrumOrderIsoZeroLocusOfSurj_apply_coe` computes Mathlib's
`Ideal.primeSpectrumOrderIsoZeroLocusOfSurj` as contraction.
`Ideal.primeSpectrumQuotientOrderIsoZeroLocus_apply_coe` specializes this rule to quotients.
`Ideal.map_eq_top_iff_forall_comap_notMem_zeroLocus` characterizes when the extension of an ideal
along a ring map is the unit ideal in terms of contracted primes.
Surjectivity of contraction along the induced maps of quotients `R ⧸ I → B ⧸ IB` is preserved
by composing with a map `B → D` whose contraction is surjective
(`PrimeSpectrum.comap_quotientMap_comp_surjective`).
`PrimeSpectrum.iUnion_range_comap_eq_univ` says that a family of ring maps is jointly surjective on
spectra if every prime is the kernel of a member of the family.
`PrimeSpectrum.image_comap_zeroLocus_eq_of_comap_map_sup_le` gives a criterion for the image of the
zero locus of an ideal to be closed.
`PrimeSpectrum.comap_asIdeal_eq_ker` says that the point defined by a map to a field is the kernel
of the map.
`PrimeSpectrum.comap_bot_mem_zeroLocus_iff` says that the point defined by a map to a domain lies in
the zero locus of an ideal exactly when the map kills the ideal.
-/

public section

/-- For a surjective ring homomorphism `f` with kernel `I`, the order isomorphism onto the
zero locus of `I` sends each prime to its contraction along `f`. -/
@[simp]
theorem RingHom.primeSpectrumOrderIsoZeroLocusOfSurj_apply_coe
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Surjective f)
    {I : Ideal R} (hI : RingHom.ker f = I) (r : PrimeSpectrum S) :
    (Ideal.primeSpectrumOrderIsoZeroLocusOfSurj f hf hI r : PrimeSpectrum R) = r.comap f := by
  simp only [Ideal.primeSpectrumOrderIsoZeroLocusOfSurj.eq_1, RelIso.coe_fn_mk, Equiv.coe_fn_mk]

/-- The quotient spectrum order isomorphism sends a prime to its contraction along
`Ideal.Quotient.mk`. -/
@[simp]
theorem Ideal.primeSpectrumQuotientOrderIsoZeroLocus_apply_coe {R : Type*} [CommRing R]
    (I : Ideal R) (r : PrimeSpectrum (R ⧸ I)) :
    (I.primeSpectrumQuotientOrderIsoZeroLocus r : PrimeSpectrum R) =
      r.comap (Ideal.Quotient.mk I) := by
  simp only [Ideal.primeSpectrumQuotientOrderIsoZeroLocus.eq_1,
    RingHom.primeSpectrumOrderIsoZeroLocusOfSurj_apply_coe]

/-- If every prime of `R` is the kernel of some member of a family of ring maps `φ x : R → K x`,
then the family is jointly surjective on spectra. -/
theorem PrimeSpectrum.iUnion_range_comap_eq_univ {R X : Type*} [CommRing R] {K : X → Type*}
    [∀ x, CommRing (K x)] (φ : ∀ x, R →+* K x)
    (hφ : ∀ q : PrimeSpectrum R, ∃ x, RingHom.ker (φ x) = q.asIdeal) :
    ⋃ x, Set.range (PrimeSpectrum.comap (φ x)) = Set.univ := by
  refine Set.eq_univ_of_forall fun q ↦ ?_
  obtain ⟨x, hx⟩ := hφ q
  -- As `q` is minimal over the kernel of `φ x`, it is the preimage of a prime of `K x`.
  obtain ⟨P, hP, -, hPq⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes (I := ⊥) (φ x) q.asIdeal
    (by rw [← RingHom.ker_eq_comap_bot, hx, Ideal.minimalPrimes_eq_subsingleton_self,
      Set.mem_singleton_iff])
  exact Set.mem_iUnion.2 ⟨x, ⟨P, hP⟩, PrimeSpectrum.ext hPq⟩

/-- The point of `Spec B` defined by a map `φ` from `B` to a field is the kernel of `φ`. -/
theorem PrimeSpectrum.comap_asIdeal_eq_ker {B K : Type*} [CommSemiring B] [Semifield K]
    (φ : B →+* K) (s : PrimeSpectrum K) : (s.comap φ).asIdeal = RingHom.ker φ := by
  rw [PrimeSpectrum.comap_asIdeal, Ideal.eq_bot_of_prime s.asIdeal, RingHom.ker_eq_comap_bot]

/-- The point of `Spec B` defined by a map `φ` from `B` to a domain, for instance to a field, lies
in the closed set `V(I)` exactly when `φ` kills `I`. -/
theorem PrimeSpectrum.comap_bot_mem_zeroLocus_iff {B K : Type*} [CommRing B] [CommRing K]
    [IsDomain K] (φ : B →+* K) (I : Ideal B) :
    PrimeSpectrum.comap φ ⊥ ∈ PrimeSpectrum.zeroLocus (I : Set B) ↔ I ≤ RingHom.ker φ := by
  rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, PrimeSpectrum.comap_asIdeal,
    PrimeSpectrum.asIdeal_bot, RingHom.ker_eq_comap_bot]

/-- The image of an ideal `I` along a ring map `f` is the unit ideal iff no prime of the target
pulls back into the zero locus of `I`. -/
theorem Ideal.map_eq_top_iff_forall_comap_notMem_zeroLocus {A B : Type*} [CommRing A]
    [CommRing B] (f : A →+* B) (I : Ideal A) :
    I.map f = ⊤ ↔ ∀ q : PrimeSpectrum B,
      PrimeSpectrum.comap f q ∉ PrimeSpectrum.zeroLocus (I : Set A) := by
  rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, Ideal.map, PrimeSpectrum.zeroLocus_span,
    ← PrimeSpectrum.preimage_comap_zeroLocus, Set.eq_empty_iff_forall_notMem]
  rfl

open PrimeSpectrum in
/-- Let `i : R →+* B` and `j : B →+* D`, and let `I` be an ideal of `R`. If `comap j` is surjective
on prime spectra, and so is `comap` of the induced map `R ⧸ I → B ⧸ IB`, then so is `comap` of the
induced map `R ⧸ I → D ⧸ ID`. -/
theorem PrimeSpectrum.comap_quotientMap_comp_surjective {R B D : Type*} [CommRing R]
    [CommRing B] [CommRing D] (i : R →+* B) (j : B →+* D) (I : Ideal R)
    (hj : Function.Surjective (comap j))
    (hi : Function.Surjective (comap (Ideal.quotientMap (I.map i) i Ideal.le_comap_map))) :
    Function.Surjective
      (comap (Ideal.quotientMap (I.map (j.comp i)) (j.comp i) Ideal.le_comap_map)) := by
  intro P
  obtain ⟨Q, rfl⟩ := hi P
  obtain ⟨T, hT⟩ := hj (comap (Ideal.Quotient.mk _) Q)
  have he : T ∈ Set.range (comap (Ideal.Quotient.mk (I.map (j.comp i)))) := by
    simp only [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      mem_zeroLocus, SetLike.coe_subset_coe, ← Ideal.map_map, Ideal.map_le_iff_le_comap,
      ← comap_asIdeal, hT]
    intro x hx
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem i hx)]
  obtain ⟨T, rfl⟩ := he
  refine ⟨T, comap_injective_of_surjective _ Ideal.Quotient.mk_surjective ?_⟩
  simp only [← comap_comp_apply, Ideal.quotientMap_comp_mk]
  simp only [comap_comp_apply, hT]

/-- **A criterion for the image of a closed set to be closed.** Let `f : R →+* S` be a ring map and
`I` an ideal of `S`. If each prime `p` of `R` that contains the contraction of `I` also contains the
contraction of the sum of `I` and the extension of `p`, then the image of the zero locus of `I` in
the spectrum of `R` is the zero locus of the contraction of `I`. -/
theorem PrimeSpectrum.image_comap_zeroLocus_eq_of_comap_map_sup_le {R S : Type*} [CommSemiring R]
    [CommSemiring S] {f : R →+* S} {I : Ideal S}
    (h : ∀ p : Ideal R, p.IsPrime → I.comap f ≤ p → (p.map f ⊔ I).comap f ≤ p) :
    PrimeSpectrum.comap f '' PrimeSpectrum.zeroLocus (I : Set S) =
      PrimeSpectrum.zeroLocus (I.comap f : Set R) := by
  ext p
  simp only [Set.mem_image, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨q, hq, rfl⟩
    rw [PrimeSpectrum.comap_asIdeal]
    exact Ideal.comap_mono hq
  · obtain ⟨q, hq, hIq, hqp⟩ :=
      Ideal.exists_isPrime_le_comap_eq_of_comap_map_sup_le (h p.asIdeal p.isPrime hp)
    exact ⟨⟨q, hq⟩, hIq, PrimeSpectrum.ext ((PrimeSpectrum.comap_asIdeal f _).trans hqp)⟩
