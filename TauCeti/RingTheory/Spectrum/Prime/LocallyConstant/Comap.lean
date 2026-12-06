/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.RingTheory.Idempotents.Lifting
import TauCeti.RingTheory.Spectrum.Prime.Idempotent
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.LocallyConstant.Comap

/-!
# Pullback of locally constant functions on prime spectra

For a ring homomorphism `f : R →+* S`, pullback along `PrimeSpectrum.comap f` on locally constant
functions is controlled by whether `f` lifts idempotents:

* `PrimeSpectrum.locallyConstant_comap_injective_of_ker_le_nilradical` and
  `PrimeSpectrum.locallyConstant_comap_injective_of_injective`: if `ker f ≤ nilradical R` (in
  particular, if `f` is injective), `Spec f` has dense range and pullback of locally constant
  functions along `Spec f` is injective.
* `PrimeSpectrum.locallyConstant_comap_surjective_of_surjOn_isIdempotentElem` and
  `PrimeSpectrum.locallyConstant_comap_surjective_iff`: idempotent lifting implies surjectivity of
  `LocallyConstant.comap` along `Spec f` for any nonempty target `α`, and is equivalent to it for
  any nontrivial target `α`.
* `PrimeSpectrum.locallyConstant_comap_surjective_of_dvd_partition`: the divisibility-partition
  consequence for locally constant functions.

## Provenance

Adapted and generalized from `New.Variety.comapAddMonoidHom_surjective_of_isComparableRing` in
`src/Lib/PadicComparison/Descent/TestCategory.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace PrimeSpectrum

variable {R S : Type*}

/-- If `RingHom.ker f ≤ nilradical R`, then `PrimeSpectrum.comap f` has dense range, so pullback
along `PrimeSpectrum.comap f` is injective on locally constant functions valued in any type `α`. -/
theorem locallyConstant_comap_injective_of_ker_le_nilradical [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (hf : RingHom.ker f ≤ nilradical R) {α : Type*} :
    Function.Injective
      (LocallyConstant.comap (⟨comap f, continuous_comap f⟩ :
          C(PrimeSpectrum S, PrimeSpectrum R)) :
        LocallyConstant (PrimeSpectrum R) α → LocallyConstant (PrimeSpectrum S) α) :=
  LocallyConstant.comap_injective_of_denseRange _
    ((denseRange_comap_iff_ker_le_nilRadical f).mpr hf)

/-- If `f : R →+* S` is injective, then `PrimeSpectrum.comap f` has dense range, so pullback along
`PrimeSpectrum.comap f` is injective on locally constant functions valued in any type `α`. -/
theorem locallyConstant_comap_injective_of_injective [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (hf : Function.Injective f) {α : Type*} :
    Function.Injective
      (LocallyConstant.comap (⟨comap f, continuous_comap f⟩ :
          C(PrimeSpectrum S, PrimeSpectrum R)) :
        LocallyConstant (PrimeSpectrum R) α → LocallyConstant (PrimeSpectrum S) α) :=
  LocallyConstant.comap_injective_of_denseRange _
    (RingHom.denseRange_comap_of_injective f hf)

/-- If `f : R →+* S` lifts idempotents, then pullback along `PrimeSpectrum.comap f` is surjective
on locally constant functions valued in any nonempty type `α`. -/
theorem locallyConstant_comap_surjective_of_surjOn_isIdempotentElem [CommRing R] [CommSemiring S]
    (f : R →+* S) {α : Type*} [Nonempty α]
    (hf : Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e}) :
    Function.Surjective
      (LocallyConstant.comap (⟨comap f, continuous_comap f⟩ :
          C(PrimeSpectrum S, PrimeSpectrum R)) :
        LocallyConstant (PrimeSpectrum R) α → LocallyConstant (PrimeSpectrum S) α) :=
  LocallyConstant.comap_surjective_of_forall_isClopen_preimage _
    ((exists_isClopen_preimage_comap_iff f).mpr hf)

/-- For any nontrivial type `α`, pullback of `α`-valued locally constant functions along
`PrimeSpectrum.comap f` is surjective if and only if `f` maps the idempotents of `R` onto the
idempotents of `S`. -/
theorem locallyConstant_comap_surjective_iff [CommRing R] [CommSemiring S] (f : R →+* S)
    {α : Type*} [Nontrivial α] :
    Function.Surjective
      (LocallyConstant.comap (⟨comap f, continuous_comap f⟩ :
          C(PrimeSpectrum S, PrimeSpectrum R)) :
        LocallyConstant (PrimeSpectrum R) α → LocallyConstant (PrimeSpectrum S) α) ↔
      Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e} :=
  (LocallyConstant.comap_surjective_iff_forall_isClopen_preimage _).trans
    (exists_isClopen_preimage_comap_iff f)

/-- If any two elements `a, b : S` admit an idempotent `e : R` with `a ∣ f e * b` and
`b ∣ (1 - f e) * a`, then pullback along `PrimeSpectrum.comap f` is surjective on locally constant
functions valued in any nonempty type `α`. -/
theorem locallyConstant_comap_surjective_of_dvd_partition [CommRing R] [CommRing S] (f : R →+* S)
    {α : Type*} [Nonempty α]
    (h : ∀ a b : S, ∃ e : R, IsIdempotentElem e ∧ a ∣ f e * b ∧ b ∣ (1 - f e) * a) :
    Function.Surjective
      (LocallyConstant.comap (⟨comap f, continuous_comap f⟩ :
          C(PrimeSpectrum S, PrimeSpectrum R)) :
        LocallyConstant (PrimeSpectrum R) α → LocallyConstant (PrimeSpectrum S) α) :=
  locallyConstant_comap_surjective_of_surjOn_isIdempotentElem f
    (f.surjOn_isIdempotentElem_of_dvd_partition h)

end PrimeSpectrum
