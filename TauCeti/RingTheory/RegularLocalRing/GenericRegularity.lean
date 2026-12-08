/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.RegularLocalRing.Locus

import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Localization.AtPrime.RegularParameters
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.RegularLocalRing.OfQuotient
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.Topology.NoetherianSpace.OpenCriterion

/-!
# Openness of the regular locus from generic regularity

Near a regular prime `p` of a Noetherian ring `R`, regularity of a localization of `R ⧸ p`
implies regularity of the corresponding localization of `R`. If the quotient at each such
prime has a nonempty open subset of regular points, the regular locus of `R` is open.

This is the prime-quotient step in the J-2 criterion of the Stacks Project, Lemma 15.48.6
(Tag 07PC). See Lemmas 15.48.2 and 15.48.3 (Tags 07P8 and 07P9). The proof uses
the lower bound on local dimension from concatenating prime chains and the upper bound on
the number of generators of the localized prime from spreading out local parameters.
-/

public section

open Set Topology PrimeSpectrum

namespace TauCeti.Excellence

variable {R : Type*} [CommRing R]

/-- The regular locus is stable under generalization because further localization preserves
regularity. -/
theorem stableUnderGeneralization_regularLocus : StableUnderGeneralization (regularLocus R) := by
  intro q p hpq hq
  let S := Localization.AtPrime q.asIdeal
  let : IsRegularLocalRing S := mem_regularLocus.mp hq
  have hpq' : p ≤ q := (PrimeSpectrum.le_iff_specializes p q).mpr hpq
  obtain ⟨z, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) := by
    rw [PrimeSpectrum.localization_comap_range S q.asIdeal.primeCompl]
    exact Set.disjoint_left.mpr fun _ hq' hp' ↦ hq' (hpq' hp')
  rw [← Set.mem_preimage, Submonoid.preimage_comap_regularLocus q.asIdeal.primeCompl]
  exact mem_regularLocus.mpr inferInstance

variable [IsNoetherianRing R]

/-- Near a prime `p` with regular local ring, regular points of `Spec (R ⧸ p)` are regular
points of `Spec R`. The neighborhood is the basic open of some element outside `p`. -/
theorem exists_notMem_forall_comap_mem_regularLocus {p : Ideal R} [p.IsPrime]
    (hp : IsRegularLocalRing (Localization.AtPrime p)) :
    ∃ r ∉ p, ∀ Q : PrimeSpectrum (R ⧸ p), Ideal.Quotient.mk p r ∉ Q.asIdeal →
      Q ∈ regularLocus (R ⧸ p) → PrimeSpectrum.comap (Ideal.Quotient.mk p) Q ∈ regularLocus R := by
  -- Spread out generators of the maximal ideal of the regular local ring at `p`.
  let S := Localization.AtPrime p
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp p.height_ne_top_of_isPrime
  have hdim : ringKrullDim S = n := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p S, ← hn]
    norm_cast
  obtain ⟨rs, hlen, hrs, hspan, -⟩ :=
    p.exists_isRegular_ofList_map_eq_maximalIdeal S hdim
  obtain ⟨r, hr, hmap⟩ := Ideal.exists_mem_map_le_of_map_le (M := p.primeCompl)
    p.fg_of_isNoetherianRing S (J := Ideal.ofList rs) (by
      rw [Ideal.map_ofList, hspan, IsLocalization.AtPrime.map_eq_maximalIdeal p S])
  refine ⟨r, hr, fun Q hrQ hQ ↦ ?_⟩
  let q := Q.asIdeal.comap (Ideal.Quotient.mk p)
  let B := Localization.AtPrime q
  let I := p.map (algebraMap R B)
  have hle : Ideal.ofList rs ≤ p := Ideal.span_le.mpr hrs
  have hgen : I = Ideal.ofList (rs.map (algebraMap R B)) := by
    rw [← Ideal.map_ofList]
    exact (hmap _ ((IsLocalization.AtPrime.isUnit_to_map_iff B q r).mpr hrQ)).antisymm
      (Ideal.map_mono hle)
  have hcount : I.spanFinrank ≤ n := by
    simpa only [hgen, List.length_map, hlen] using
      Submodule.spanFinrank_span_list_le_length (rs.map (algebraMap R B))
  -- The localized quotient is regular, and the height of `I` bounds the number of generators.
  have hloc : IsLocalization Q.asIdeal.primeCompl (B ⧸ I) := by
    rw [← Q.asIdeal.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ p) q.primeCompl)
      (B ⧸ I))
  have : IsRegularLocalRing (B ⧸ I) :=
    (mem_regularLocus_iff_of_isLocalization (B ⧸ I)).mp hQ
  have hpq : p ≤ q := by
    intro x hx
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Q.asIdeal.zero_mem
  have hheight : I.height = n := by
    rw [IsLocalization.height_map_of_disjoint q.primeCompl p
      (Set.disjoint_left.mpr fun _ hq hp' ↦ hq (hpq hp')), ← hn]
  exact mem_regularLocus.mpr <| I.isRegularLocalRing_of_quotient_of_spanFinrank_le hcount <| by
    have hdim' := I.height_add_ringKrullDim_quotient_le
    rw [hheight, add_comm] at hdim'
    exact_mod_cast hdim'

/-- The regular locus of a Noetherian ring is open if every quotient by a regular prime
has a nonempty open set of regular points. Here a regular prime is one at which the ring
has a regular local ring. -/
@[stacks 07P9 "only at regular primes"]
theorem isOpen_regularLocus_of_prime_quotients
    (h : ∀ p ∈ regularLocus R, ∃ U : Set (PrimeSpectrum (R ⧸ p.asIdeal)),
      IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus (R ⧸ p.asIdeal)) :
    IsOpen (regularLocus R) := by
  refine isOpen_iff_nonempty_open_inter_of_isIrreducible.mpr fun Z hZ hirr hnonempty ↦ ?_
  obtain ⟨p, hp⟩ := QuasiSober.sober hirr hZ
  obtain ⟨q, hqZ, hq⟩ := hnonempty
  have hpreg : p ∈ regularLocus R := stableUnderGeneralization_regularLocus
    (specializes_iff_mem_closure.mpr (hp.def.symm ▸ hqZ)) hq
  obtain ⟨r, hr, hspread⟩ := exists_notMem_forall_comap_mem_regularLocus (mem_regularLocus.mp hpreg)
  obtain ⟨U, hU, hUne, hUreg⟩ := h p hpreg
  let f := PrimeSpectrum.comap (Ideal.Quotient.mk p.asIdeal)
  have hZf : Set.range f = Z := by
    rw [← hp.def, PrimeSpectrum.closure_singleton]
    exact (range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).trans
      (by rw [Ideal.mk_ker])
  have hf := isClosedEmbedding_comap_of_surjective _ _
    (Ideal.Quotient.mk_surjective (I := p.asIdeal))
  obtain ⟨V, hV, hVU⟩ := hf.isInducing.isOpen_iff.mp hU
  have hpV : p ∈ V := (hp.mem_open_set_iff hV).mpr <| by
    obtain ⟨x, hx⟩ := hUne
    have hxV : x ∈ f ⁻¹' V := hVU.symm ▸ hx
    exact ⟨f x, hZf ▸ Set.mem_range_self x, mem_preimage.mp hxV⟩
  refine ⟨V ∩ (basicOpen r : Set (PrimeSpectrum R)), hV.inter (basicOpen r).isOpen,
    ⟨p, hp.mem, hpV, hr⟩, ?_⟩
  rintro _ ⟨hx, hxV, hxr⟩
  obtain ⟨x, rfl⟩ := hZf.symm ▸ hx
  exact hspread x hxr (hUreg (hVU ▸ hxV))

end TauCeti.Excellence
