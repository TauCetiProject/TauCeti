/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.RingTheory.WittVector.Units
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The Witt vectors of a local ring of characteristic `p`

Let `R` be a ring of characteristic `p`. A Witt vector `x ∈ 𝕎 R` is a unit exactly when its zeroth
coordinate `x₀` is (`WittVector.isUnit_iff_isUnit_coeff_zero`), so if `R` is local then so is `𝕎 R`,
and its maximal ideal consists of the `x` with `x₀` in the maximal ideal of `R`.

If `R` is moreover perfect, then `𝕎 R ⧸ (p) ≅ R`. When `R` is a local domain of Krull dimension at
most one, such as a valuation ring of rank at most one, its only primes are `0` and the maximal
ideal, so the only primes of `𝕎 R` containing `p` are `(p)` and the maximal ideal. For
`R = O_C♭`, this describes the locus `p = 0` in the spectrum of `A_inf = 𝕎 O_C♭`.

## Main results

* `WittVector.isLocalRing`: `𝕎 R` is local if `R` is.
* `WittVector.mem_maximalIdeal_iff`: `x` lies in the maximal ideal of `𝕎 R` iff `x₀` lies in that
  of `R`.
* `WittVector.natCast_mem_maximalIdeal`: `p` lies in the maximal ideal of `𝕎 R`.
* `WittVector.eq_span_p_or_eq_maximalIdeal`: for a perfect local domain `R` of dimension at most
  one, a prime of `𝕎 R` containing `p` is `(p)` or the maximal ideal.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Section 4.2.
-/

public section

open IsLocalRing

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

local notation "𝕎" => WittVector p

section IsLocalRing

variable [IsLocalRing R]

/-- The Witt vectors of a local ring of characteristic `p` form a local ring. -/
instance isLocalRing : IsLocalRing (𝕎 R) :=
  have : IsLocalHom (constantCoeff (p := p) (R := R)) := ⟨fun _ ↦ isUnit_iff_isUnit_coeff_zero.mpr⟩
  RingHom.domain_isLocalRing (constantCoeff (p := p) (R := R))

/-- A Witt vector lies in the maximal ideal of `𝕎 R` exactly when its zeroth coordinate lies in the
maximal ideal of `R`. -/
theorem mem_maximalIdeal_iff {x : 𝕎 R} : x ∈ maximalIdeal (𝕎 R) ↔ x.coeff 0 ∈ maximalIdeal R := by
  simp_rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_coeff_zero]

variable (p R) in
/-- The prime `p` lies in the maximal ideal of `𝕎 R`. -/
theorem natCast_mem_maximalIdeal : (p : 𝕎 R) ∈ maximalIdeal (𝕎 R) :=
  IsLocalRing.ringJacobson_eq_maximalIdeal (𝕎 R) ▸ p_mem_jacobson

end IsLocalRing

variable [PerfectRing R p] [IsDomain R]

variable (p R) in
/-- Over a perfect domain of characteristic `p`, the ideal `(p)` of `𝕎 R` is prime. -/
instance isPrime_span_p : (Ideal.span {(p : 𝕎 R)}).IsPrime :=
  (Ideal.span_singleton_prime (p_ne_zero p R)).mpr (prime_p_iff_isDomain.mpr inferInstance)

/-- **Primes of the Witt vectors containing `p`.** Let `R` be a perfect local domain of
characteristic `p` and Krull dimension at most one, for instance a perfect valuation ring of rank at
most one. A prime ideal of `𝕎 R` containing `p` is either `(p)` or the maximal ideal. -/
theorem eq_span_p_or_eq_maximalIdeal [IsLocalRing R] [Ring.KrullDimLE 1 R] {P : Ideal (𝕎 R)}
    [hP : P.IsPrime] (hpP : (p : 𝕎 R) ∈ P) :
    P = Ideal.span {(p : 𝕎 R)} ∨ P = maximalIdeal (𝕎 R) := by
  have hle : Ideal.span {(p : 𝕎 R)} ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hpP
  refine or_iff_not_imp_left.mpr fun hne ↦ ?_
  -- Take `x ∈ P` with `x₀ ≠ 0`, and let `y` be in the maximal ideal. A power of `y₀` is divisible
  -- by `x₀`, because the radical of `(x₀)` is the maximal ideal of `R`.
  obtain ⟨x, hxP, hx⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hle (Ne.symm hne))
  rw [mem_span_p_iff_coeff_zero_eq_zero] at hx
  refine le_antisymm (le_maximalIdeal hP.ne_top) fun y hy ↦ ?_
  have hrad : y.coeff 0 ∈ (Ideal.span {x.coeff 0}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro Q ⟨hxQ, hQ⟩
    have hQ0 : Q ≠ ⊥ := by
      rintro rfl
      exact hx (hxQ (Ideal.mem_span_singleton_self _))
    rw [eq_maximalIdeal (hQ.isMaximal_of_ne_bot hQ0)]
    exact mem_maximalIdeal_iff.mp hy
  obtain ⟨n, hn⟩ := hrad
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hn
  refine hP.mem_of_pow_mem n ?_
  have : y ^ n - x * teichmuller p a ∈ Ideal.span {(p : 𝕎 R)} := by
    rw [mem_span_p_iff_coeff_zero_eq_zero, ← constantCoeff_apply, map_sub, map_mul, map_pow]
    simp only [constantCoeff_apply, teichmuller_coeff_zero, ha, sub_self]
  simpa using P.add_mem (hle this) (P.mul_mem_right (teichmuller p a) hxP)

end WittVector

end
