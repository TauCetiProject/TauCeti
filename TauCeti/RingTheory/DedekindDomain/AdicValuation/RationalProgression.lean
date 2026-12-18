/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# Rational integers near one at finitely many places

For a Dedekind domain with finite quotients, prescribed neighborhoods of one at finitely many
finite places contain the images of one common arithmetic progression of natural numbers.
In particular, one can choose an integer above any prescribed bound for a number field.

## Main results

* `exists_natCast_progression_mem_finite_place_nhds_one` gives a common progression.
* `exists_natCast_gt_mem_finite_place_nhds_one` provides arbitrarily large integer witnesses.
-/

public section

open scoped Topology
open NumberField IsDedekindDomain HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private theorem exists_progression_at_finite_place
    (v : HeightOneSpectrum R) {U : Set (v.adicCompletion K)} (hU : U ∈ 𝓝 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, ((1 + k * m : ℕ) : v.adicCompletion K) ∈ U := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let := Fintype.ofFinite (R ⧸ v.asIdeal)
  let q := Fintype.card (R ⧸ v.asIdeal)
  have hq : 0 < q := Fintype.card_pos
  have hmem : (q : R) ∈ v.asIdeal := by
    -- The size of the residue field annihilates its additive group.
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast, ← nsmul_one]
    exact card_nsmul_eq_zero
  have hqnorm : ‖(q : v.adicCompletion K)‖ < 1 := by
    simpa only [map_natCast] using (FinitePlace.norm_lt_one_iff_mem K v _).mpr hmem
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one hε hqnorm
  refine ⟨q ^ e, pow_pos hq e, fun k ↦ hball ?_⟩
  have hk : ‖(k : v.adicCompletion K)‖ ≤ 1 := by
    simpa only [map_natCast] using FinitePlace.norm_le_one K v (k : R)
  rw [Metric.mem_ball, dist_eq_norm, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
    Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) hk).trans_lt he

/-- Neighborhoods of one at finitely many finite places contain a common arithmetic progression
of rational integers starting at one. -/
theorem exists_natCast_progression_mem_finite_place_nhds_one
    (S : Finset (HeightOneSpectrum R)) (U : ∀ v : S, Set (v.val.adicCompletion K))
    (hU : ∀ v : S, U v ∈ 𝓝 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, ∀ v : S, ((1 + k * m : ℕ) : v.val.adicCompletion K) ∈ U v := by
  classical
  choose m hm hmem using fun v : S ↦ exists_progression_at_finite_place v.val (hU v)
  refine ⟨∏ v ∈ S.attach, m v, Finset.prod_pos (fun v _ ↦ hm v), ?_⟩
  intro k v
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_attach S v)
  rw [hc, show k * (m v * c) = (k * c) * m v by ac_rfl]
  exact hmem v (k * c)

/-- A rational integer above any prescribed bound can be chosen in the neighborhoods of one at
all the given finite places simultaneously. -/
theorem exists_natCast_gt_mem_finite_place_nhds_one
    (S : Finset (HeightOneSpectrum R)) (U : ∀ v : S, Set (v.val.adicCompletion K))
    (hU : ∀ v : S, U v ∈ 𝓝 1) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∀ v : S, (n : v.val.adicCompletion K) ∈ U v := by
  obtain ⟨m, hm, hmem⟩ := exists_natCast_progression_mem_finite_place_nhds_one S U hU
  have hle : N ≤ N * m := by
    simpa using Nat.mul_le_mul_left N hm
  exact ⟨1 + N * m, by omega, hmem N⟩

end IsDedekindDomain.HeightOneSpectrum
