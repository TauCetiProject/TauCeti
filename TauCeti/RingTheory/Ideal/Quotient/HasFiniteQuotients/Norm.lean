/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm
import TauCeti.Order.Northcott.Enumeration

/-!
# Northcott absolute norm on nonzero ideals

In a Dedekind domain with finite quotients, only finitely many nonzero ideals have
absolute norm at most any bound. The resulting Northcott instance supplies finite cutoff carriers
for counting nonzero ideals over any such domain.

The same finiteness for the height-one primes allows one to enumerate them by nondecreasing norm, if
there are infinitely many
(`IsDedekindDomain.HeightOneSpectrum.exists_equiv_monotone_absNorm`), and likewise those outside a
finite set (`IsDedekindDomain.HeightOneSpectrum.exists_equiv_compl_monotone_absNorm`).
-/

public section

namespace TauCeti

open scoped nonZeroDivisors

/-- The absolute norm on nonzero ideals of a Dedekind domain with finite quotients is Northcott:
for every bound, only finitely many nonzero ideals have absolute norm at most that bound. -/
instance instNorthcottAbsNormNonZeroDivisors {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] :
    Northcott (fun I : (Ideal R)⁰ ↦ Ideal.absNorm (I : Ideal R)) :=
  ⟨Ring.HasFiniteQuotients.finite_absNorm_le₀⟩

end TauCeti

namespace IsDedekindDomain.HeightOneSpectrum

/-- **Enumeration by nondecreasing norm.** If a Dedekind domain `R` has finite quotients and
infinitely many height-one primes, then these can be enumerated by nondecreasing absolute norm. The
primes of norm less than that of `e m` are among `e 0, …, e (m - 1)`. -/
theorem exists_equiv_monotone_absNorm (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] [Infinite (HeightOneSpectrum R)] :
    ∃ e : ℕ ≃ HeightOneSpectrum R, Monotone (fun m ↦ Ideal.absNorm (e m).asIdeal) ∧
      ∀ m w, Ideal.absNorm w.asIdeal < Ideal.absNorm (e m).asIdeal → w ∈ e '' Set.Iio m := by
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
    (fun v : HeightOneSpectrum R ↦ Ideal.absNorm v.asIdeal)
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le
  exact ⟨e, he, fun m w hw ↦ ⟨e.symm w, he.reflect_lt (by simpa using hw), by simp⟩⟩

/-- **Enumeration away from a finite set.** If a Dedekind domain `R` has finite quotients and
infinitely many height-one primes, then the height-one primes outside any finite set `S` can be
enumerated by nondecreasing absolute norm, each exactly once. -/
theorem exists_equiv_compl_monotone_absNorm (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] [Infinite (HeightOneSpectrum R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ e : ℕ ≃ {v : HeightOneSpectrum R // v ∉ S},
      Monotone (fun m ↦ Ideal.absNorm (e m).val.asIdeal) := by
  have : Infinite {v : HeightOneSpectrum R // v ∉ S} := S.finite_toSet.infinite_compl.to_subtype
  exact TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
    (fun v : {v : HeightOneSpectrum R // v ∉ S} ↦ Ideal.absNorm v.val.asIdeal) fun n ↦
      (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n).preimage
        Subtype.val_injective.injOn

end IsDedekindDomain.HeightOneSpectrum
