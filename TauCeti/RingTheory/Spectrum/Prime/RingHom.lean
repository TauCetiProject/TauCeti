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
`Ideal.map_eq_top_iff_forall_comap_notMem_zeroLocus` characterizes when the extension of an ideal
along a ring map is the unit ideal in terms of contracted primes. For a map to a division ring,
`Ideal.map_eq_top_iff_exists_ne_zero` asks for an element of the ideal with nonzero image.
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

/-- The image of an ideal `I` along a ring map `f` is the unit ideal iff no prime of the target
pulls back into the zero locus of `I`. -/
theorem Ideal.map_eq_top_iff_forall_comap_notMem_zeroLocus {A B : Type*} [CommRing A]
    [CommRing B] (f : A →+* B) (I : Ideal A) :
    I.map f = ⊤ ↔ ∀ q : PrimeSpectrum B,
      PrimeSpectrum.comap f q ∉ PrimeSpectrum.zeroLocus (I : Set A) := by
  rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, Ideal.map, PrimeSpectrum.zeroLocus_span,
    ← PrimeSpectrum.preimage_comap_zeroLocus, Set.eq_empty_iff_forall_notMem]
  rfl

/-- The image of an ideal `I` along a ring map `f` to a division ring generates the unit ideal iff
`f` does not vanish on `I`. -/
theorem Ideal.map_eq_top_iff_exists_ne_zero {A K : Type*} [Semiring A] [DivisionSemiring K]
    (f : A →+* K) {I : Ideal A} : I.map f = ⊤ ↔ ∃ a ∈ I, f a ≠ 0 := by
  constructor
  · intro h
    by_contra! h0
    exact bot_ne_top (((Ideal.map_eq_bot_iff_le_ker f).2 h0).symm.trans h)
  · rintro ⟨a, ha, h0⟩
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f ha) h0.isUnit
