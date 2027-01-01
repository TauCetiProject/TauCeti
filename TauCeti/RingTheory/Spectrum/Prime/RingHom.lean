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
`PrimeSpectrum.iUnion_range_comap_eq_univ` says that a family of ring maps is jointly surjective on
spectra if every prime is the kernel of a member of the family.
`PrimeSpectrum.image_comap_zeroLocus_eq_of_comap_map_sup_le` gives a criterion for the image of the
zero locus of an ideal to be closed.
`PrimeSpectrum.comap_asIdeal_eq_ker` says that the point defined by a map to a field is the kernel
of the map.
`PrimeSpectrum.comap_bot_mem_zeroLocus_iff` says that the point defined by a map to a domain lies in
the zero locus of an ideal exactly when the map kills the ideal.
`Ideal.eq_top_of_comap_jointly_surjective_of_forall_map_eq_top` says that a family of ring maps
jointly surjective on spectra detects the unit ideal.

## References

* `Ideal.eq_top_of_comap_jointly_surjective_of_forall_map_eq_top` generalizes a result of the W2
  drafts in `dadaurs/TauCeti`, file `RingTheory/RingHom/VCover/Ideal.lean` of
  `drafts/W2/final/TauCeti`
  at commit `1818de12c886526fc8e7164b51a314b9d85dab2b`.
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

/-- Joint surjectivity on spectra detects the unit ideal, even for infinite families. -/
theorem Ideal.eq_top_of_comap_jointly_surjective_of_forall_map_eq_top {κ : Type*} {A : Type*}
    [CommSemiring A] {B : κ → Type*} [∀ i, CommSemiring (B i)] {f : ∀ i, A →+* B i}
    (h : ∀ p : PrimeSpectrum A, ∃ i, ∃ q : PrimeSpectrum (B i), PrimeSpectrum.comap (f i) q = p)
    {I : Ideal A} (hI : ∀ i, I.map (f i) = ⊤) : I = ⊤ := by
  by_contra hn
  obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal hn
  obtain ⟨i, q, hq⟩ := h ⟨m, hm.isPrime⟩
  have hi : I ≤ q.asIdeal.comap (f i) :=
    hIm.trans (congrArg PrimeSpectrum.asIdeal hq).ge
  exact q.isPrime.ne_top (top_unique ((hI i).ge.trans (Ideal.map_le_iff_le_comap.mpr hi)))
