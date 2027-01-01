/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HahnSeries.Map
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.RingTheory.Ideal.Operations

/-!
# Coefficient ideals of Hahn series

The kernel of any coefficientwise ring map is the coefficient ideal of the original
kernel (`HahnSeries.ker_mapRingHom`). Coefficient ideals respect product bounds and
preserve nilpotence, and truncation preserves them.
-/

public section

namespace HahnSeries

variable {Γ R : Type*} [PartialOrder Γ] [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ]
  [CommRing R] {I J : Ideal R}

/-- Hahn series vanishing after reduction modulo an ideal. -/
noncomputable def coeffIdeal (I : Ideal R) : Ideal R⟦Γ⟧ :=
  RingHom.ker (HahnSeries.mapRingHom (Γ := Γ) (Ideal.Quotient.mk I))

theorem mem_coeffIdeal_iff {f : R⟦Γ⟧} :
    f ∈ coeffIdeal I ↔ ∀ k, f.coeff k ∈ I := by
  simp only [coeffIdeal, RingHom.mem_ker, HahnSeries.ext_iff, funext_iff,
    coeff_mapRingHom, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]

/-- The kernel of a coefficientwise map consists of series with coefficients in the
kernel of the original map. For a quotient map this recovers the coefficient ideal. -/
theorem ker_mapRingHom {S : Type*} [Semiring S] (f : R →+* S) :
    RingHom.ker (mapRingHom (Γ := Γ) f) = coeffIdeal (RingHom.ker f) := by
  ext x
  simp only [mem_coeffIdeal_iff, RingHom.mem_ker, HahnSeries.ext_iff, funext_iff,
    coeff_mapRingHom, coeff_zero]

theorem coeffIdeal_mono (h : I ≤ J) : coeffIdeal (Γ := Γ) I ≤ coeffIdeal J :=
  fun _ hf ↦ mem_coeffIdeal_iff.mpr fun k ↦ h (mem_coeffIdeal_iff.mp hf k)

@[simp] theorem single_mem_coeffIdeal_iff {x : R} {i : Γ} :
    single i x ∈ coeffIdeal I ↔ x ∈ I := by
  rw [coeffIdeal, RingHom.mem_ker, mapRingHom_single, single_eq_zero_iff,
    Ideal.Quotient.eq_zero_iff_mem]

@[simp] theorem coeffIdeal_top : coeffIdeal (Γ := Γ) (⊤ : Ideal R) = ⊤ :=
  top_unique fun _ _ ↦ mem_coeffIdeal_iff.mpr fun _ ↦ Submodule.mem_top

@[simp] theorem coeffIdeal_bot : coeffIdeal (Γ := Γ) (⊥ : Ideal R) = ⊥ := by
  refine eq_bot_iff.mpr fun f hf ↦ ?_
  rw [Ideal.mem_bot]
  ext k
  simpa using mem_coeffIdeal_iff.mp hf k

theorem coeffIdeal_mul_le (I J : Ideal R) :
    coeffIdeal (Γ := Γ) I * coeffIdeal J ≤ coeffIdeal (I * J) := by
  refine Ideal.mul_le.mpr fun f hf g hg ↦ mem_coeffIdeal_iff.mpr fun k ↦ ?_
  rw [coeff_mul]
  exact (I * J).sum_mem fun _ _ ↦
    Ideal.mul_mem_mul (mem_coeffIdeal_iff.mp hf _) (mem_coeffIdeal_iff.mp hg _)

theorem coeffIdeal_pow_le (I : Ideal R) (d : ℕ) :
    coeffIdeal (Γ := Γ) I ^ d ≤ coeffIdeal (I ^ d) := by
  induction d with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top]
    exact coeffIdeal_top.ge
  | succ d ih =>
    rw [pow_succ, pow_succ]
    exact (Ideal.mul_mono ih le_rfl).trans (coeffIdeal_mul_le _ _)

theorem coeffIdeal_mul_eq_bot (h : I * J = ⊥) :
    coeffIdeal (Γ := Γ) I * coeffIdeal J = ⊥ :=
  eq_bot_iff.mpr ((coeffIdeal_mul_le I J).trans (by rw [h, coeffIdeal_bot]))

/-- If `I * J = ⊥`, a series with coefficients in `I` and one with coefficients in `J` have product
zero. -/
theorem mul_eq_zero_of_mem_coeffIdeal (h : I * J = ⊥) {f g : R⟦Γ⟧} (hf : f ∈ coeffIdeal I)
    (hg : g ∈ coeffIdeal J) : f * g = 0 :=
  Ideal.mul_eq_zero_of_mul_eq_bot (coeffIdeal_mul_eq_bot h) hf hg

theorem isNilpotent_coeffIdeal (h : IsNilpotent I) :
    IsNilpotent (coeffIdeal (Γ := Γ) I) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, eq_bot_iff.mpr ((coeffIdeal_pow_le I d).trans ?_)⟩
  rw [hd, Ideal.zero_eq_bot, coeffIdeal_bot]

/-- The part of a series below `c` has coefficients in `I` exactly when the coefficients of the
series below `c` lie in `I`. -/
theorem truncLT_mem_coeffIdeal_iff [DecidableLT Γ] {c : Γ} {f : R⟦Γ⟧} :
    truncLT c f ∈ coeffIdeal I ↔ ∀ i < c, f.coeff i ∈ I := by
  rw [mem_coeffIdeal_iff]
  refine forall_congr' fun i ↦ ?_
  rw [HahnSeries.coeff_truncLT]
  split_ifs with hi <;> simp [hi]

/-- Truncation preserves the coefficient ideals. -/
theorem truncLT_mem_coeffIdeal [DecidableLT Γ] (c : Γ) {f : R⟦Γ⟧} (hf : f ∈ coeffIdeal I) :
    truncLT c f ∈ coeffIdeal I :=
  truncLT_mem_coeffIdeal_iff.2 fun i _ ↦ mem_coeffIdeal_iff.1 hf i

end HahnSeries
