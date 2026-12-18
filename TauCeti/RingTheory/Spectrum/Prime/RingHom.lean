/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Contraction along surjections on prime spectra

`RingHom.primeSpectrumOrderIsoZeroLocusOfSurj_apply_coe` computes Mathlib's
`Ideal.primeSpectrumOrderIsoZeroLocusOfSurj` as contraction.
`Ideal.primeSpectrumQuotientOrderIsoZeroLocus_apply_coe` specializes this rule to quotients.
Surjectivity of contraction along the induced maps of quotients `R ⧸ I → B ⧸ IB` is preserved
by composing with a map `B → D` whose contraction is surjective
(`PrimeSpectrum.comap_quotientMap_comp_surjective`).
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
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      mem_zeroLocus, SetLike.coe_subset_coe, ← Ideal.map_map, Ideal.map_le_iff_le_comap,
      ← comap_asIdeal, hT, comap_asIdeal]
    intro x hx
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Ideal.zero_mem _
  obtain ⟨T, rfl⟩ := he
  refine ⟨T, comap_injective_of_surjective _ Ideal.Quotient.mk_surjective ?_⟩
  rw [← comap_comp_apply, ← comap_comp_apply, Ideal.quotientMap_comp_mk,
    Ideal.quotientMap_comp_mk, comap_comp_apply, comap_comp_apply, comap_comp_apply, hT]
