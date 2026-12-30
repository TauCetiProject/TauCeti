/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.Regular.Basic

/-!
# Dividing by a regular element in powers of an ideal with two generators

Let `d` be a regular element of a commutative ring and suppose that the `r`-power torsion of the
quotient by `d` is bounded. If `d * a` lies in a high power of `(r, d)`, then `a` lies in a given
power of `(r, d)`, with an explicit bound on the exponent.

## Main results

* `IsRegular.mem_pow_of_mul_mem_pow`: if `d * a ∈ (r, d) ^ (n + k + (n + 1))`, then
  `a ∈ (r, d) ^ n`, where `r ^ k` kills the `r ^ (n + k)`-torsion modulo `d`.
-/

public section

variable {A : Type*} [CommRing A] {r d : A}

/-- If `d` is regular and `r ^ k` kills the `r ^ (n+k)`-torsion modulo `d`,
then `d * a ∈ (r,d) ^ (n+k+(n+1))` implies `a ∈ (r,d) ^ n`. -/
theorem IsRegular.mem_pow_of_mul_mem_pow {k : ℕ} (hd : IsRegular d) (n : ℕ)
    (hb : ∀ x : A, d ∣ r ^ (n + k) * x → d ∣ r ^ k * x) (a : A)
    (ha : d * a ∈ (Ideal.span {r} ⊔ Ideal.span {d}) ^ (n + k + (n + 1))) :
    a ∈ (Ideal.span {r} ⊔ Ideal.span {d}) ^ n := by
  obtain ⟨b, hb', c, hc, hbc⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow ha)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb' hc
  obtain ⟨b, rfl⟩ := hb'
  obtain ⟨c, rfl⟩ := hc
  have hdiv : d ∣ r ^ (n + k) * b := by
    rw [eq_sub_of_add_eq hbc]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero n)) _)
  obtain ⟨z, hz⟩ := hb _ hdiv
  have he : a = r ^ n * z + d ^ n * c := by
    apply hd.left
    dsimp only
    rw [← hbc, pow_add, mul_assoc, hz, pow_succ', mul_add, mul_left_comm (r ^ n), mul_assoc]
  rw [he]
  refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · exact Ideal.pow_mem_pow (Submodule.mem_sup_left (Ideal.mem_span_singleton_self r)) n
  · exact Ideal.pow_mem_pow (Submodule.mem_sup_right (Ideal.mem_span_singleton_self d)) n
