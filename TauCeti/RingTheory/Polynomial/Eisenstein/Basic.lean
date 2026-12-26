/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# Eisenstein binomials and trinomials

For an ideal `𝓟` of a commutative ring, `X ^ n - C ϖ` is Eisenstein at `𝓟` when `ϖ` lies in `𝓟`
but not in `𝓟 ^ 2`. Likewise `X ^ n + C a * X + C ϖ` is Eisenstein at `𝓟` when moreover `a ∈ 𝓟`
and `2 ≤ n`.

## Main results

* `TauCeti.isEisensteinAt_X_pow_sub_C` constructs Eisenstein binomials from ideal membership.
* `TauCeti.isEisensteinAt_X_pow_add_C_mul_X_add_C` constructs Eisenstein trinomials from ideal
  membership.
* `TauCeti.irreducible_X_pow_sub_C_of_squarefree`: over a unique factorization domain,
  `X ^ n - C m` is irreducible for a squarefree non-unit `m` and positive `n`, being Eisenstein at
  every prime factor of `m`.
* `TauCeti.irreducible_X_pow_sub_C_one_sub_X_pow`: over `D[z]` for a domain `D` in which `n ≠ 0`,
  `xⁿ - (1 - zⁿ)` is irreducible, being Eisenstein at `z - 1`.
-/

public section

namespace TauCeti

open Polynomial

/-- `X ^ n - C ϖ` is Eisenstein at an ideal `𝓟` when `ϖ ∈ 𝓟` but `ϖ ∉ 𝓟 ^ 2`. For `n = 0` it is the
constant polynomial `1 - ϖ`, and `1 - ϖ ∉ 𝓟`. -/
theorem isEisensteinAt_X_pow_sub_C {R : Type*} [CommRing R] {𝓟 : Ideal R}
    {ϖ : R} (hmem : ϖ ∈ 𝓟) (hnotmem : ϖ ∉ 𝓟 ^ 2)
    (n : ℕ) : (X ^ n - C ϖ).IsEisensteinAt 𝓟 := by
  have : Nontrivial R := nontrivial_of_ne ϖ 0 (by
    rintro rfl
    exact hnotmem (Ideal.zero_mem _))
  have h𝓟 : 𝓟 ≠ ⊤ := by
    rintro rfl
    exact hnotmem (by simp [Ideal.top_pow])
  rcases eq_or_ne n 0 with rfl | hn
  · have h1 : 1 - ϖ ∉ 𝓟 := fun h ↦ h𝓟 ((Ideal.eq_top_iff_one _).2 (by simpa using 𝓟.add_mem h hmem))
    rw [pow_zero, ← C_1, ← C_sub]
    exact ⟨by rwa [leadingCoeff_C], fun h ↦ by simp at h,
      by simpa using fun h ↦ h1 (Ideal.pow_le_self two_ne_zero h)⟩
  refine (monic_X_pow_sub_C ϖ hn).isEisensteinAt_of_mem_of_notMem h𝓟 ?_ ?_
  · intro i hi
    rw [natDegree_X_pow_sub_C] at hi
    by_cases hi0 : i = 0
    · subst i
      simpa [hn.symm] using 𝓟.neg_mem hmem
    · simp [coeff_X_pow, coeff_C, hi.ne, hi0]
  · simpa [coeff_sub, coeff_X_pow, hn.symm, Ideal.neg_mem_iff] using hnotmem

/-- `X ^ n + C a * X + C ϖ` is Eisenstein at an ideal `𝓟` when `a ∈ 𝓟`, `ϖ ∈ 𝓟` but
`ϖ ∉ 𝓟 ^ 2`, for `2 ≤ n`. -/
theorem isEisensteinAt_X_pow_add_C_mul_X_add_C {R : Type*} [CommSemiring R] {𝓟 : Ideal R}
    {a ϖ : R} (ha : a ∈ 𝓟) (hmem : ϖ ∈ 𝓟) (hnotmem : ϖ ∉ 𝓟 ^ 2) {n : ℕ} (hn : 2 ≤ n) :
    (X ^ n + C a * X + C ϖ).IsEisensteinAt 𝓟 := by
  have : Nontrivial R := nontrivial_of_ne ϖ 0 (by
    rintro rfl
    exact hnotmem (Ideal.zero_mem _))
  have h𝓟 : 𝓟 ≠ ⊤ := by
    rintro rfl
    exact hnotmem (by simp [Ideal.top_pow])
  have hmonic : (X ^ n + C a * X + C ϖ).Monic := by
    rw [add_assoc]
    exact monic_X_pow_add (degree_linear_le.trans_lt (by exact_mod_cast (by omega : 1 < n)))
  refine hmonic.isEisensteinAt_of_mem_of_notMem h𝓟 (fun {i} hi ↦ ?_) ?_ <;>
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
  · rw [natDegree_X_pow_add_C_mul_X_add_C a ϖ hn] at hi
    obtain rfl | rfl | hi2 : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
    · simp [hi.ne, hmem]
    · simp [hi.ne, ha]
    · rw [ite_eq_right hi.ne, ite_eq_right (by omega), ite_eq_right (by omega), zero_add,
        zero_add]
      exact 𝓟.zero_mem
  · rw [ite_eq_right (by omega), zero_add]
    simpa using hnotmem

/-- Over a unique factorization domain, `X ^ n - C m` is irreducible when `m` is squarefree and
not a unit and `n` is positive: it is Eisenstein at every prime factor of `m`. -/
theorem irreducible_X_pow_sub_C_of_squarefree {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {m : R} (hm : Squarefree m) (hu : ¬ IsUnit m) {n : ℕ}
    (hn : n ≠ 0) : Irreducible (X ^ n - C m) := by
  obtain ⟨q, hq, hqm⟩ := WfDvdMonoid.exists_irreducible_factor hu hm.ne_zero
  have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  have hnotmem : m ∉ Ideal.span {q} ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq]
    exact fun h ↦ hq.not_isUnit (hm q h)
  exact (isEisensteinAt_X_pow_sub_C (Ideal.mem_span_singleton.mpr hqm) hnotmem n).irreducible
    ((Ideal.span_singleton_prime hqp.ne_zero).mpr hqp)
    (monic_X_pow_sub_C m hn).isPrimitive (by rw [natDegree_X_pow_sub_C]; omega)

/-- Over `D[z]`, the polynomial `xⁿ - (1 - zⁿ)` is irreducible when `n ≠ 0` in the domain `D`: it
is Eisenstein at `z - 1`, since `1 - zⁿ` has a simple zero at `z = 1`. -/
theorem irreducible_X_pow_sub_C_one_sub_X_pow {D : Type*} [CommRing D] [IsDomain D]
    {n : ℕ} (hn : (n : D) ≠ 0) : Irreducible (X ^ n - C (1 - X ^ n) : D[X][X]) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hP := (Ideal.span_singleton_prime (X_sub_C_ne_zero (1 : D))).mpr (prime_X_sub_C 1)
  have hmem : (1 - X ^ n : D[X]) ∈ Ideal.span {X - C 1} := by
    rw [Ideal.mem_span_singleton, ← dvd_neg, neg_sub, C_1]
    simpa using sub_dvd_pow_sub_pow (X : D[X]) 1 n
  have hnotmem : (1 - X ^ n : D[X]) ∉ Ideal.span {X - C 1} ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    -- A double zero of `1 - zⁿ` at `z = 1` would make its derivative `-n zⁿ⁻¹` vanish there.
    rintro ⟨h, hh⟩
    have := congrArg (fun p : D[X] ↦ (derivative p).eval 1) hh
    simp [derivative_mul, derivative_pow, hn] at this
  exact (isEisensteinAt_X_pow_sub_C hmem hnotmem n).irreducible hP
    (monic_X_pow_sub_C _ hn0.ne').isPrimitive (by rw [natDegree_X_pow_sub_C]; omega)

end TauCeti
