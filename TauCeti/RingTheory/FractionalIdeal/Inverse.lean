/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.FractionalIdeal.Inverse
-- Non-public: fractional ideals as additive subgroups, and multiplication by elements of `1`.
import TauCeti.RingTheory.FractionalIdeal.Basic

/-!
# Inversion of fractional ideals

`FractionalIdeal.mul_inv_of_isUnit` states that `(J * I)⁻¹ = J⁻¹ * I⁻¹`
for invertible `J` and arbitrary `I`. This describes how inversion changes
when a fractional ideal is rescaled by an invertible factor.

Mathlib's `FractionalIdeal.mul_one_div_le_one` says `I (1 / I) ≤ 1` for every fractional ideal `I`
of a domain. This file also records its elementwise form: the product of an element of `I⁻¹` and
an element of `I` is integral (`FractionalIdeal.mul_mem_one_of_mem_inv`). No invertibility of `I`
is needed. Consequently a `2 × 2` matrix `(a b; c d)` with `a, d ∈ R`, `b ∈ I⁻¹` and `c ∈ I` has
integral determinant `ad - bc` (`Matrix.det_fin_two_mem_one_of_mem_inv`).

Invertibility of a fractional ideal `I` can be checked locally: it suffices that, for every
maximal ideal `M` of `R`, the product `I * I⁻¹` contains an element of `R` outside `M`
(`FractionalIdeal.isUnit_of_forall_isMaximal_exists_notMem_mem_mul_inv`).
For an ideal `I` of `R`, such an element of `I * I⁻¹` arises from a nonzero `a ∈ I` with
`a ∣ s * x` for every `x ∈ I` (`Ideal.algebraMap_mem_coeIdeal_mul_inv_of_dvd`).

For a nonzero ideal `I` and an element `a` of an ideal `C` with `a` coprime to `I`, the inverse
of `I` is `1 + a (I C)⁻¹` (`Ideal.inv_coeIdeal_eq_one_add_spanSingleton_mul_inv`), again without
invertibility of `I`.

Finally, a nonzero fractional ideal `I` contains a nonzero element `s` of `R` with `s ∈ I⁻¹`, so
that `s I ⊆ R` (`FractionalIdeal.exists_ne_zero_algebraMap_mem_and_mem_inv`).
-/

public section

open scoped nonZeroDivisors

namespace FractionalIdeal

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Multiplication by an invertible fractional ideal `J` transforms the inverse of `I` by
multiplication by `J⁻¹`, even when `I` is not invertible. -/
theorem mul_inv_of_isUnit (I : FractionalIdeal R⁰ K) {J : FractionalIdeal R⁰ K}
    (hJ : IsUnit J) : (J * I)⁻¹ = J⁻¹ * I⁻¹ := by
  have hcancel : J * J⁻¹ = 1 := (mul_inv_cancel_iff_isUnit K).mpr hJ
  have hrecover (L : FractionalIdeal R⁰ K) : J⁻¹ * (J * L) = L := by
    rw [← mul_assoc, mul_comm J⁻¹ J, hcancel, one_mul]
  by_cases hI : I = 0
  · rw [hI, mul_zero, inv_zero', mul_zero]
  have hJI : J * I ≠ 0 := by
    intro h
    apply hI
    rw [← hrecover I, h, mul_zero]
  apply le_antisymm
  · have hle : J * (J * I)⁻¹ ≤ I⁻¹ := by
      rw [inv_eq (I := I), le_div_iff_mul_le hI, mul_right_comm, inv_eq (I := J * I)]
      exact mul_one_div_le_one
    calc
      (J * I)⁻¹ = J⁻¹ * (J * (J * I)⁻¹) := (hrecover _).symm
      _ ≤ J⁻¹ * I⁻¹ := by gcongr
  · rw [inv_eq (I := J * I), le_div_iff_mul_le hJI]
    calc
      (J⁻¹ * I⁻¹) * (J * I) = (J * J⁻¹) * (I * I⁻¹) := by ac_rfl
      _ = I * I⁻¹ := by rw [hcancel, one_mul]
      _ ≤ 1 := mul_one_div_le_one

/-- The product of an element of `I⁻¹` and an element of `I` lies in the unit fractional ideal
`1`. -/
theorem mul_mem_one_of_mem_inv {I : FractionalIdeal R⁰ K} {x y : K} (hx : x ∈ I⁻¹) (hy : y ∈ I) :
    x * y ∈ (1 : FractionalIdeal R⁰ K) := by
  have h : I⁻¹ * I ≤ 1 := by
    rw [mul_comm, inv_eq]
    exact mul_one_div_le_one
  exact h (mul_mem_mul hx hy)

/-- Local criterion for invertibility: a fractional ideal `I` is a unit when, for every maximal
ideal `M` of `R`, the product `I * I⁻¹` contains the image of some `s ∉ M`. -/
theorem isUnit_of_forall_isMaximal_exists_notMem_mem_mul_inv (I : FractionalIdeal R⁰ K)
    (h : ∀ M : Ideal R, M.IsMaximal → ∃ s ∉ M, algebraMap R K s ∈ I * I⁻¹) : IsUnit I := by
  obtain ⟨J, hJ⟩ := le_one_iff_exists_coeIdeal.1 (mul_one_div_le_one (I := I))
  rw [← inv_eq] at hJ
  rw [← mul_inv_cancel_iff_isUnit K, ← hJ, coeIdeal_eq_one, Ideal.one_eq_top]
  by_contra hne
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hne
  obtain ⟨s, hs, hsJ⟩ := h M hM
  rw [← hJ, mem_coeIdeal] at hsJ
  obtain ⟨t, ht, hts⟩ := hsJ
  exact hs (hJM (IsFractionRing.injective R K hts ▸ ht))

/-- A nonzero fractional ideal `I` contains a nonzero element `s` of `R` that also lies in `I⁻¹`,
that is, with `s I ⊆ R`. -/
theorem exists_ne_zero_algebraMap_mem_and_mem_inv {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ∃ s : R, s ≠ 0 ∧ algebraMap R K s ∈ I ∧ algebraMap R K s ∈ I⁻¹ := by
  obtain ⟨a, ha0, ha⟩ := exists_ne_zero_mem_isInteger hI
  obtain ⟨d, hd, hdint⟩ := I.isFractional
  refine ⟨d * a, mul_ne_zero (nonZeroDivisors.ne_zero hd) ha0, ?_, (mem_inv_iff hI).mpr ?_⟩
  · rw [map_mul]
    exact mul_mem_of_mem_one_left (coe_mem_one _ _) ha
  · intro y hy
    obtain ⟨b, hb⟩ := hdint y hy
    rw [map_mul, mul_right_comm, ← Algebra.smul_def, ← hb, ← map_mul]
    exact coe_mem_one _ _

end FractionalIdeal

namespace Ideal

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- If `a ∈ I` is nonzero and `a ∣ s * x` for every `x ∈ I`, then `s ∈ I * I⁻¹`: indeed
`s / a ∈ I⁻¹` and `s = a * (s / a)`. -/
theorem algebraMap_mem_coeIdeal_mul_inv_of_dvd (I : Ideal R) {a s : R} (ha : a ∈ I)
    (ha0 : a ≠ 0) (h : ∀ x ∈ I, a ∣ s * x) :
    algebraMap R K s ∈ (I : FractionalIdeal R⁰ K) * (I : FractionalIdeal R⁰ K)⁻¹ := by
  have h0 : (I : FractionalIdeal R⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 fun hI => ha0 (Ideal.mem_bot.1 (hI ▸ ha))
  have hfa : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ha0
  have hx : algebraMap R K s / algebraMap R K a ∈ (I : FractionalIdeal R⁰ K)⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff h0]
    intro y hy
    obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hy
    obtain ⟨r, hr⟩ := h c hc
    refine (FractionalIdeal.mem_one_iff R⁰).2 ⟨r, ?_⟩
    rw [div_mul_eq_mul_div, ← map_mul, hr, map_mul]
    exact (mul_div_cancel_left₀ _ hfa).symm
  rw [← mul_div_cancel₀ (algebraMap R K s) hfa]
  exact FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, ha, rfl⟩) hx

variable (K) in
/-- For a nonzero ideal `I` of a domain, if `a` belongs to the complementary factor `C` and is
coprime to `I`, the inverse of `I` is the sum of the unit fractional ideal `R` and `a` times the
inverse of the product `I * C`. No invertibility of `I` is needed. From Tau Ceti PR #50771 by
sqrt-of-2. -/
theorem inv_coeIdeal_eq_one_add_spanSingleton_mul_inv (I : Ideal R) {C : Ideal R} {a : R}
    (ha : a ∈ C) (hcop : I ⊔ span {a} = ⊤) (hI₀ : I ≠ ⊥) :
    (I : FractionalIdeal R⁰ K)⁻¹ =
      1 + FractionalIdeal.spanSingleton R⁰ (algebraMap R K a) *
        (↑(I * C) : FractionalIdeal R⁰ K)⁻¹ := by
  open FractionalIdeal in
  by_cases hC : C = ⊥
  · have ha₀ := Ideal.mem_bot.mp (hC ▸ ha)
    have hI : I = ⊤ := by simpa [ha₀] using hcop
    simp [ha₀, hI]
  have hI : (I : FractionalIdeal R⁰ K) ≠ 0 := coeIdeal_ne_zero.mpr hI₀
  have hJ : (↑(I * C) : FractionalIdeal R⁰ K) ≠ 0 :=
    coeIdeal_ne_zero.mpr (mul_ne_zero_iff.mpr ⟨hI₀, hC⟩)
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · -- Write `1 = r * a + i` with `i ∈ I`; then `x = x * i + a * (r * x)`, and `x ∈ (I * C)⁻¹`.
    have h1 : (1 : R) ∈ span {a} ⊔ I := by rw [sup_comm, hcop]; exact Submodule.mem_top
    obtain ⟨r, i, hi, hri⟩ := mem_span_singleton_sup.mp h1
    have hxJ : x ∈ (↑(I * C) : FractionalIdeal R⁰ K)⁻¹ :=
      inv_anti_mono hJ ((coeIdeal_le_coeIdeal K).mpr Ideal.mul_le_left) hx
    refine (mem_add _ _ _).mpr ⟨_, mul_mem_one_of_mem_inv hx (mem_coeIdeal_of_mem _ hi), _,
      mem_singleton_mul.mpr ⟨_, mul_mem_of_mem_one_left (coe_mem_one _ r) hxJ, rfl⟩, ?_⟩
    have h1 := congrArg (algebraMap R K) hri
    simp only [map_add, map_mul, map_one] at h1
    calc _ = x * (algebraMap R K r * algebraMap R K a + algebraMap R K i) := by ring
      _ = x := by rw [h1, mul_one]
  rw [inv_eq (I := (I : FractionalIdeal R⁰ K)), le_div_iff_mul_le hI, add_mul, one_mul,
    ← sup_eq_add]
  refine sup_le coeIdeal_le_one ?_
  calc spanSingleton R⁰ (algebraMap R K a) * (↑(I * C))⁻¹ * ↑I
      = (↑(I * C))⁻¹ * ↑(span {a} * I) := by
        simp only [coeIdeal_mul, coeIdeal_span_singleton]; ring
    _ ≤ (↑(I * C))⁻¹ * ↑(I * C) := by
      refine mul_le_mul_right ((coeIdeal_le_coeIdeal K).mpr ?_) _
      rw [mul_comm]
      exact mul_mono_right ((span_singleton_le_iff_mem C).mpr ha)
    _ ≤ 1 := by rw [inv_eq, mul_comm]; exact mul_one_div_le_one

end Ideal

namespace Matrix

open FractionalIdeal

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- A `2 × 2` matrix `(a b; c d)` with `a, d ∈ R`, `b ∈ I⁻¹` and `c ∈ I` has integral
determinant `ad - bc`, for any fractional ideal `I`. -/
theorem det_fin_two_mem_one_of_mem_inv (M : Matrix (Fin 2) (Fin 2) K)
    {I : FractionalIdeal R⁰ K} (h00 : M 0 0 ∈ (1 : FractionalIdeal R⁰ K))
    (h11 : M 1 1 ∈ (1 : FractionalIdeal R⁰ K)) (h01 : M 0 1 ∈ I⁻¹) (h10 : M 1 0 ∈ I) :
    M.det ∈ (1 : FractionalIdeal R⁰ K) := by
  rw [det_fin_two]
  exact sub_mem (mul_mem_of_mem_one_left h00 h11) (mul_mem_one_of_mem_inv h01 h10)

end Matrix
