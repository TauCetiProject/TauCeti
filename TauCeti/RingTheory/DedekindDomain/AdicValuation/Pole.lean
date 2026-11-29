/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt

/-!
# Reducing a finite family to a simple pole

A nonintegral vector over an adic completion can be multiplied by an integral scalar so that
it remains nonintegral, but becomes integral after one further multiplication by a uniformizer.
This supplies the local vector used in the neighbour method for adelic lattices.
-/

public section

open Filter
open scoped Topology

namespace IsDedekindDomain.HeightOneSpectrum

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Finite ι] (w : HeightOneSpectrum R)

/-- A finite family of elements of a completion becomes integral after multiplication by a
sufficiently large power of any element of valuation less than one. -/
theorem exists_pow_mul_mem_adicCompletionIntegers {π : w.adicCompletion K}
    (hπ : Valued.v π < 1) (x : ι → w.adicCompletion K) :
    ∃ n : ℕ, ∀ i, π ^ n * x i ∈ w.adicCompletionIntegers K := by
  have ht := Valued.tendsto_zero_pow_of_v_lt_one hπ
  have hi (i : ι) : ∀ᶠ n : ℕ in atTop, π ^ n * x i ∈ w.adicCompletionIntegers K := by
    have hm := ht.mul_const (x i)
    rw [zero_mul] at hm
    simpa only [mem_adicCompletionIntegers] using
      hm.eventually ((w.isOpen_setOf_valued_le (γ := 1) one_ne_zero).mem_nhds
        (by simp))
  exact (Filter.eventually_all.mpr hi).exists

/-- For a contracting `π`, a nonintegral finite vector has a multiple by a nonnegative power
of `π` which is still nonintegral, but becomes integral after one more multiplication by `π`. -/
theorem exists_pow_mul_mem_notMem_adicCompletionIntegers {π : w.adicCompletion K}
    (hπ : Valued.v π < 1)
    (x : ι → w.adicCompletion K) (hx : ¬ ∀ i, x i ∈ w.adicCompletionIntegers K) :
    ∃ n : ℕ, (∀ i, π * (π ^ n * x i) ∈ w.adicCompletionIntegers K) ∧
      ¬ ∀ i, π ^ n * x i ∈ w.adicCompletionIntegers K := by
  classical
  have he := w.exists_pow_mul_mem_adicCompletionIntegers hπ x
  have hn : Nat.find he ≠ 0 := by
    intro h
    have := Nat.find_spec he
    rw [h] at this
    exact hx (by simpa using this)
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨n, ?_, Nat.find_min he (by omega)⟩
  simpa only [hn', pow_succ', mul_assoc] using Nat.find_spec he

end IsDedekindDomain.HeightOneSpectrum
