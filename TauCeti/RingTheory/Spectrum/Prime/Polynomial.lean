/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.Polynomial.Ideal

/-!
# The prime spectrum of a polynomial ring

The map on prime spectra induced by evaluation at zero identifies the spectrum of the
coefficient ring with the vanishing locus of the polynomial coordinate.

In several variables the spectrum is irreducible over an irreducible base.
For a principal open admitting a section, irreducibility and the domain property
are each equivalent to the corresponding property of the base.

## Main results

* `Polynomial.range_comap_evalRingHom_zero`: the image of evaluation at zero on prime spectra
  consists of the prime ideals containing `X`.
* `MvPolynomial.irreducibleSpace_primeSpectrum`: affine space over an irreducible
  base is irreducible.
* `MvPolynomial.isDomain_localizationAway_iff`: the coordinate ring of a principal
  open with a section is a domain precisely when the base ring is.
* `MvPolynomial.irreducibleSpace_localizationAway_iff`: a principal open with a
  section is irreducible precisely when its base is.
-/

public section

namespace Polynomial

/-- Evaluation at zero induces a map on prime spectra whose image is the vanishing locus of
the polynomial coordinate. -/
theorem range_comap_evalRingHom_zero (R : Type*) [CommRing R] :
    Set.range (PrimeSpectrum.comap (evalRingHom (0 : R))) =
      {q : PrimeSpectrum R[X] | X ∈ q.asIdeal} := by
  rw [range_comap_of_surjective _ _ (eval_surjective (0 : R)), ker_evalRingHom]
  ext q
  simp [PrimeSpectrum.mem_zeroLocus]

end Polynomial

namespace MvPolynomial

variable {R ι : Type*} [CommRing R]

/-- Affine space over an irreducible ring spectrum is irreducible, even if the
base is nonreduced. -/
theorem irreducibleSpace_primeSpectrum (ι : Type*) (R : Type*) [CommRing R]
    [h : IrreducibleSpace (PrimeSpectrum R)] :
    IrreducibleSpace (PrimeSpectrum (MvPolynomial ι R)) := by
  have : (nilradical R).IsPrime := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp h
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  have he : nilradical (MvPolynomial ι R) =
      RingHom.ker (MvPolynomial.map (σ := ι) (Ideal.Quotient.mk (nilradical R))) := by
    ext p
    simp [RingHom.mem_ker, MvPolynomial.ext_iff, MvPolynomial.coeff_map,
      Ideal.Quotient.eq_zero_iff_mem, mem_nilradical, MvPolynomial.isNilpotent_iff]
  rw [he]
  exact RingHom.ker_isPrime _

variable (p : MvPolynomial ι R) (f : MvPolynomial ι R →ₐ[R] R) (hf : IsUnit (f p))

include hf

/-- A principal open of affine space admitting a section has a domain as its
coordinate ring precisely when the base is a domain. -/
theorem isDomain_localizationAway_iff :
    IsDomain (Localization.Away p) ↔ IsDomain R := by
  constructor
  · intro h
    let g : Localization.Away p →ₐ[R] R := IsLocalization.Away.liftAlgHom p hf
    have hl : Function.LeftInverse g (algebraMap R (Localization.Away p)) := g.commutes
    exact hl.injective.isDomain (algebraMap R (Localization.Away p))
  · intro h
    exact Localization.Away.isDomain (fun he ↦ hf.ne_zero (he ▸ map_zero f))

/-- A principal open admitting a section is irreducible precisely when the base is. -/
theorem irreducibleSpace_localizationAway_iff :
    IrreducibleSpace (PrimeSpectrum (Localization.Away p)) ↔
      IrreducibleSpace (PrimeSpectrum R) := by
  let g : Localization.Away p →ₐ[R] R := IsLocalization.Away.liftAlgHom p hf
  constructor
  · intro h
    refine Function.Surjective.irreducibleSpace
      (PrimeSpectrum.continuous_comap (algebraMap R (Localization.Away p))) fun q ↦ ?_
    refine ⟨PrimeSpectrum.comap g.toRingHom q, ?_⟩
    have e : g.toRingHom.comp (algebraMap R (Localization.Away p)) = RingHom.id R :=
      RingHom.ext g.commutes
    rw [← PrimeSpectrum.comap_comp_apply, e, PrimeSpectrum.comap_id]
  · intro h
    have := irreducibleSpace_primeSpectrum ι R
    have : Nonempty (PrimeSpectrum (Localization.Away p)) :=
      Nonempty.map (PrimeSpectrum.comap g.toRingHom) inferInstance
    exact (PrimeSpectrum.localization_away_isOpenEmbedding (Localization.Away p) p).irreducibleSpace

end MvPolynomial
