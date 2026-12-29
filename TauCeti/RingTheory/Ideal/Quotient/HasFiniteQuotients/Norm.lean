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
(`IsDedekindDomain.HeightOneSpectrum.exists_equiv_monotone_absNorm`).
-/

public section

namespace TauCeti

open scoped nonZeroDivisors

/-- The absolute norm on nonzero ideals of a Dedekind domain with finite quotients is Northcott.
For nonzero ideals it equals quotient cardinality, whose sublevel sets are finite by
`Ring.HasFiniteQuotients.finite_cardQuot_le`. -/
instance instNorthcottAbsNormNonZeroDivisors {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] :
    Northcott (fun I : (Ideal R)⁰ ↦ Ideal.absNorm (I : Ideal R)) := by
  constructor
  intro B
  have hfinite : {I : (Ideal R)⁰ | (I : Ideal R).cardQuot ≤ B}.Finite :=
    (Ring.HasFiniteQuotients.finite_cardQuot_le (S := R) B).preimage
      Subtype.val_injective.injOn
  refine hfinite.subset fun I hI ↦ ?_
  simpa only [Set.mem_ofPred_eq,
    Ideal.absNorm_of_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp I.property)] using hI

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

end IsDedekindDomain.HeightOneSpectrum
