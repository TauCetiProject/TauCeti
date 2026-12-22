/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence

import TauCeti.Algebra.Divisibility.PowCancel

/-!
# Weakly regular pairs from a prime

`[f, g]` is a weakly regular sequence when `f` is a non-zero-divisor and `f ∣ g x` always forces
`f ∣ x` (`RingTheory.Sequence.isWeaklyRegular_pair_of_dvd_mul_left`): the second condition
says that `g` is regular on `R ⧸ (f)`. In a domain this applies when `f` is prime and
does not divide `g` (`RingTheory.Sequence.isWeaklyRegular_pair_of_prime`).

Conversely, if `r` is left-regular and `x` is regular on `R ⧸ (r)`, then `x ∣ r c` forces `x ∣ c`
(`TauCeti.dvd_of_dvd_mul_of_isSMulRegular_quotient`), and so does `x ∣ r ^ k c`
(`TauCeti.dvd_of_dvd_pow_mul_of_isSMulRegular_quotient`); moreover `r ^ k ∣ x c` forces
`r ^ k ∣ c` (`TauCeti.pow_dvd_of_pow_dvd_mul_of_isSMulRegular_quotient`).
-/

public section

open Pointwise

namespace RingTheory.Sequence

variable {R : Type*} [CommRing R]

/-- If `f` is a non-zero-divisor and `f ∣ g x` always forces `f ∣ x`, then `[f, g]` is weakly
regular. -/
theorem isWeaklyRegular_pair_of_dvd_mul_left {f g : R} (hf : IsSMulRegular R f)
    (hfg : ∀ x, f ∣ g * x → f ∣ x) : IsWeaklyRegular R [f, g] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨hf, ?_⟩
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro x hx
  -- Membership in `f • ⊤` is divisibility by `f`.
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨z, hz⟩ := hfg x ⟨y, hy.symm⟩
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, trivial, hz.symm⟩

/-- In a domain, if `f` is prime and does not divide `g`, then `[f, g]` is weakly regular. -/
theorem isWeaklyRegular_pair_of_prime [IsDomain R] {f g : R} (hf : Prime f) (hfg : ¬ f ∣ g) :
    IsWeaklyRegular R [f, g] :=
  isWeaklyRegular_pair_of_dvd_mul_left (IsSMulRegular.of_ne_zero hf.ne_zero) fun _ h ↦
    (hf.dvd_or_dvd h).resolve_left hfg

end RingTheory.Sequence

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- If `r` is left-regular and `x` is regular on `R ⧸ (r)`, then `x ∣ r c` implies `x ∣ c`. -/
theorem dvd_of_dvd_mul_of_isSMulRegular_quotient {r x c : R} (hr : IsLeftRegular r)
    (hx : IsSMulRegular (R ⧸ Ideal.span {r}) x) (h : x ∣ r * c) : x ∣ c := by
  obtain ⟨d, hd⟩ := h
  -- `x d ∈ (r)`, so `d = r d'` by `hx`, and `r` cancels
  have hd₀ : Ideal.Quotient.mk (Ideal.span {r}) d = 0 := hx (by
    dsimp only
    rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, ← hd,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  obtain ⟨d', rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hd₀)
  rw [mul_left_comm] at hd
  exact ⟨d', hr hd⟩

/-- If `r` is left-regular and `x` is regular on `R ⧸ (r)`, then `x ∣ r ^ k c` implies `x ∣ c`. -/
theorem dvd_of_dvd_pow_mul_of_isSMulRegular_quotient {r x c : R} {k : ℕ} (hr : IsLeftRegular r)
    (hx : IsSMulRegular (R ⧸ Ideal.span {r}) x) (h : x ∣ r ^ k * c) : x ∣ c :=
  dvd_of_dvd_pow_mul (fun _ ↦ dvd_of_dvd_mul_of_isSMulRegular_quotient hr hx) h

/-- If `r` is left-regular and `x` is regular on `R ⧸ (r)`, then `r ^ k ∣ x c` implies
`r ^ k ∣ c`. -/
theorem pow_dvd_of_pow_dvd_mul_of_isSMulRegular_quotient {r x c : R} {k : ℕ}
    (hr : IsLeftRegular r) (hx : IsSMulRegular (R ⧸ Ideal.span {r}) x) (h : r ^ k ∣ x * c) :
    r ^ k ∣ c := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    -- `r ∣ x c`, so `c = r c'` by `hx`, and `r` cancels
    have hc : Ideal.Quotient.mk (Ideal.span {r}) c = 0 := hx (by
      dsimp only
      rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact (dvd_pow_self r k.succ_ne_zero).trans h)
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc)
    obtain ⟨d, hd⟩ := h
    rw [mul_left_comm, pow_succ', mul_assoc] at hd
    rw [pow_succ']
    exact mul_dvd_mul_left r (ih ⟨d, hr hd⟩)

end TauCeti
