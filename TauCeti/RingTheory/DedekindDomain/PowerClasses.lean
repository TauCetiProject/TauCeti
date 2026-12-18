/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.SelmerGroup

/-!
# Power classes over fraction fields

A class in `Kˣ/(Kˣ)ⁿ` has nontrivial valuation modulo `n` at only finitely many primes.
For `n ≠ 1`, every height-one prime occurs in such a support. Thus infinitely many primes
force infinitely many classes, even though imposing the Selmer condition outside a fixed
finite set can leave a finite group.

This uses Mathlib's `HeightOneSpectrum.valuationOfNeZeroMod` and the finite support
argument of `IsDedekindDomain.not_fg_units_of_infinite_heightOneSpectrum`.
-/

public section

namespace IsDedekindDomain

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

variable {K} in
/-- Only finitely many height-one primes detect a given power class by valuation modulo `n`. -/
theorem HeightOneSpectrum.finite_setOf_valuationOfNeZeroMod_ne_one {n : ℕ}
    (x : Units.ModPow K n) :
    {v : HeightOneSpectrum R | v.valuationOfNeZeroMod n x ≠ 1}.Finite := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    refine (finite_setOfPred_valuation_ne_one (R := R) u.ne_zero).subset fun v hv hu ↦ ?_
    exact hv (v.valuationOfNeZeroMod_mk_eq_one_iff.mpr (by simp [hu]))

/-- For a Dedekind domain with infinitely many height-one primes, the fraction field has
infinitely many `n`th power classes unless `n = 1`. This includes `n = 0`. -/
theorem infinite_unitsModPow_of_infinite_heightOneSpectrum [Infinite (HeightOneSpectrum R)]
    {n : ℕ} (hn : n ≠ 1) : Infinite (Units.ModPow K n) := by
  have := ZMod.nontrivial_iff.mpr hn
  refine ⟨fun hfin ↦ ?_⟩
  have h := Set.finite_iUnion fun x : Units.ModPow K n ↦
    HeightOneSpectrum.finite_setOf_valuationOfNeZeroMod_ne_one R x
  obtain ⟨v, hv⟩ := h.infinite_compl.nonempty
  obtain ⟨u, hu⟩ := v.valuationOfNeZero_surjective K (Multiplicative.ofAdd 1)
  apply hv
  refine Set.mem_iUnion.mpr ⟨(u : Units.ModPow K n), ?_⟩
  rw [Set.mem_ofPred_eq, v.valuationOfNeZeroMod_mk, hu]
  simp

end IsDedekindDomain
