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
In particular, one can choose such an integer above any prescribed bound.

## Main results

* `exists_pos_forall_natCast_one_add_mul_mem_adicCompletion` gives a common progression.
* `exists_natCast_gt_mem_adicCompletion` provides arbitrarily large integer witnesses.
-/

public section

open scoped Topology
open NumberField IsDedekindDomain HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private theorem exists_pos_forall_natCast_one_add_mul_mem
    (v : HeightOneSpectrum R) {U : Set (v.adicCompletion K)} (hU : U ∈ 𝓝 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, ((1 + k * m : ℕ) : v.adicCompletion K) ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let q := Ideal.absNorm v.asIdeal
  have hq : 0 < q := zero_lt_one.trans (Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top)
  have hmem : (q : R) ∈ v.asIdeal := Ideal.absNorm_mem _
  have hqnorm : ‖(q : v.adicCompletion K)‖ < 1 := by
    simpa only [map_natCast] using (FinitePlace.norm_lt_one_iff_mem K v _).mpr hmem
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one hε hqnorm
  refine ⟨q ^ e, pow_pos hq e, fun k ↦ hball ?_⟩
  have hk : ‖(k : v.adicCompletion K)‖ ≤ 1 := by
    simpa only [map_natCast] using FinitePlace.norm_le_one K v (k : R)
  rw [Metric.mem_ball, dist_eq_norm]
  push_cast
  simpa only [add_sub_cancel_left, norm_mul, norm_pow] using
    (mul_le_of_le_one_left (by positivity : 0 ≤ ‖(q : v.adicCompletion K)‖ ^ e) hk).trans_lt he

/-- Neighborhoods of one at finitely many finite places contain a common arithmetic progression
of rational integers starting at one. -/
theorem exists_pos_forall_natCast_one_add_mul_mem_adicCompletion
    (S : Finset (HeightOneSpectrum R)) (U : ∀ v : S, Set (v.val.adicCompletion K))
    (hU : ∀ v : S, U v ∈ 𝓝 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, ∀ v : S, ((1 + k * m : ℕ) : v.val.adicCompletion K) ∈ U v := by
  classical
  choose m hm hmem using fun v : S ↦ exists_pos_forall_natCast_one_add_mul_mem v.val (hU v)
  refine ⟨∏ v ∈ S.attach, m v, Finset.prod_pos (fun v _ ↦ hm v), ?_⟩
  intro k v
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_attach S v)
  rw [hc, show k * (m v * c) = (k * c) * m v by ac_rfl]
  exact hmem v (k * c)

/-- A rational integer above any prescribed bound can be chosen in the neighborhoods of one at
all the given finite places simultaneously. -/
theorem exists_natCast_gt_mem_adicCompletion
    (S : Finset (HeightOneSpectrum R)) (U : ∀ v : S, Set (v.val.adicCompletion K))
    (hU : ∀ v : S, U v ∈ 𝓝 1) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∀ v : S, (n : v.val.adicCompletion K) ∈ U v := by
  obtain ⟨m, hm, hmem⟩ := exists_pos_forall_natCast_one_add_mul_mem_adicCompletion S U hU
  have hle : N ≤ N * m := by
    simpa using Nat.mul_le_mul_left N hm
  exact ⟨1 + N * m, by omega, hmem N⟩

end IsDedekindDomain.HeightOneSpectrum
