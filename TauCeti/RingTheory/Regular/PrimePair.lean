/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence

import TauCeti.Algebra.Divisibility.PowCancel
import TauCeti.RingTheory.Regular.Pair

/-!
# Weakly regular pairs from a prime

`[f, g]` is a weakly regular sequence when `f` is a non-zero-divisor and `f ∣ g x` always forces
`f ∣ x` (`RingTheory.Sequence.isWeaklyRegular_pair_of_dvd_mul_left`): the second condition
says that `g` is regular on `R ⧸ (f)`. In a domain this applies when `f` is prime and
does not divide `g` (`RingTheory.Sequence.isWeaklyRegular_pair_of_prime`).

Conversely, if `x` is regular on `R ⧸ (r)`, then `r ∣ x c` forces `r ∣ c`
(`TauCeti.dvd_of_dvd_mul_left_of_isSMulRegular_quotient`). If moreover `r` is left-regular, then
`x ∣ r c` forces `x ∣ c`
(`TauCeti.dvd_of_dvd_mul_of_isSMulRegular_quotient`), and so does `x ∣ r ^ k c`
(`TauCeti.dvd_of_dvd_pow_mul_of_isSMulRegular_quotient`); moreover `r ^ k ∣ x c` forces
`r ^ k ∣ c` (`TauCeti.pow_dvd_of_pow_dvd_mul_left_of_isSMulRegular_quotient`).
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

/-- If `x` is regular on `R ⧸ (r)`, then `r ∣ x c` implies `r ∣ c`. -/
theorem dvd_of_dvd_mul_left_of_isSMulRegular_quotient {r x c : R}
    (hx : IsSMulRegular (R ⧸ Ideal.span {r}) x) (h : r ∣ x * c) : r ∣ c := by
  rw [← Ideal.mem_span_singleton] at h ⊢
  exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hx c h

/-- If `r` is left-regular and `x` is regular on `R ⧸ (r)`, then `x ∣ r c` implies `x ∣ c`. -/
theorem dvd_of_dvd_mul_of_isSMulRegular_quotient {r x c : R} (hr : IsLeftRegular r)
    (hx : IsSMulRegular (R ⧸ Ideal.span {r}) x) (h : x ∣ r * c) : x ∣ c := by
  obtain ⟨d, hd⟩ := h
  -- `r ∣ x d`, so `d = r d'` by `hx`, and `r` cancels
  obtain ⟨d', rfl⟩ := dvd_of_dvd_mul_left_of_isSMulRegular_quotient hx ⟨c, hd.symm⟩
  rw [mul_left_comm] at hd
  exact ⟨d', hr hd⟩

/-- If `r` is left-regular and `x` is regular on `R ⧸ (r)`, then `x ∣ r ^ k c` implies `x ∣ c`. -/
theorem dvd_of_dvd_pow_mul_of_isSMulRegular_quotient {r x c : R} {k : ℕ} (hr : IsLeftRegular r)
    (hx : IsSMulRegular (R ⧸ Ideal.span {r}) x) (h : x ∣ r ^ k * c) : x ∣ c :=
  dvd_of_dvd_pow_mul (fun _ ↦ dvd_of_dvd_mul_of_isSMulRegular_quotient hr hx) h

/-- If `r` is left-regular and `x` is regular on `R ⧸ (r)`, then `r ^ k ∣ x c` implies
`r ^ k ∣ c`. -/
theorem pow_dvd_of_pow_dvd_mul_left_of_isSMulRegular_quotient {r x c : R} {k : ℕ}
    (hr : IsLeftRegular r) (hx : IsSMulRegular (R ⧸ Ideal.span {r}) x) (h : r ^ k ∣ x * c) :
    r ^ k ∣ c := by
  have hpair := RingTheory.Sequence.isWeaklyRegular_pair_of_dvd_mul_left hr.isSMulRegular
    fun _ ↦ dvd_of_dvd_mul_left_of_isSMulRegular_quotient hx
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, -, he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    (isSMulRegular_quotSMulTop_iff.mp (hpair.isSMulRegular_quotSMulTop_pow k 1) c d
      (by simpa using hd.symm))
  exact ⟨e, he.symm⟩

end TauCeti
