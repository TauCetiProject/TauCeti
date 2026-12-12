/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PruferDomain.Basic
import Mathlib.RingTheory.LocalProperties.Basic
import TauCeti.RingTheory.FractionalIdeal.Divisibility
import TauCeti.RingTheory.PruferDomain.Localization

/-!
# Ideal arithmetic in Prüfer domains

This file characterizes Prüfer domains by the arithmetic of their ideals. For an integral domain
`R`, each of the following is equivalent to `R` being a Prüfer domain:

* nonzero finitely generated ideals can be cancelled: `I * B = I * C` implies `B = C`;
* a finitely generated ideal divides every ideal it contains;
* multiplication distributes over intersection: `A * (B ⊓ C) = A * B ⊓ A * C`;
* the lattice of ideals is distributive: `A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C`;
* `(I ⊔ J) * (I ⊓ J) = I * J` for all ideals `I` and `J`.

The forward implications for cancellation and divisibility multiply by the inverse fractional
ideal; those for the other identities are checked at the localizations at maximal ideals, which
are valuation rings, so that their ideals are totally ordered. Every converse produces, for nonzero
`a` and `b`, an ideal `J` with `(a, b) * J` principal and nonzero, which makes `(a, b)` invertible
(`TauCeti.IsPruferDomain.of_forall_exists_mul_eq_span_singleton`).

## Main statements

* `TauCeti.IsPruferDomain.mul_right_inj`, `TauCeti.IsPruferDomain.dvd_iff_le`: cancellation and
  divisibility by a finitely generated ideal.
* `TauCeti.IsPruferDomain.mul_inf`, `TauCeti.IsPruferDomain.inf_sup_left`,
  `TauCeti.IsPruferDomain.sup_mul_inf`: the identities between products, sums and intersections
  of ideals.
* `TauCeti.IsPruferDomain.of_forall_exists_mul_eq_span_singleton`: if every ideal `(a, b)` with
  `a, b ≠ 0` divides a nonzero principal ideal, then `R` is a Prüfer domain.
* `TauCeti.isPruferDomain_tfae_cancel`, `TauCeti.isPruferDomain_tfae_distrib`,
  `TauCeti.isPruferDomain_iff_sup_mul_inf`: the characterizations.

## References

* F. Gotti, *Ideal theory and Prüfer domains: Prüfer domains I*, lecture notes, MIT,
  [author's page](https://math.mit.edu/~fgotti/docs/Courses/B.%20Ideal%20Theory/14.%20Prufer%20Domains%20I/Prufer%20Domain%20I.pdf):
  Propositions 8 and 9.
* H. Lombardi, C. Quitté, *Commutative algebra: constructive methods*, Springer, 2015:
  Exercise VIII-10, for `(I ⊔ J) * (I ⊓ J) = I * J`.
-/

public section

open scoped nonZeroDivisors

open Ideal

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDomain R]

/-! ### Cancellation and divisibility -/

/-- In a Prüfer domain, a nonzero finitely generated ideal can be cancelled. -/
theorem IsPruferDomain.mul_right_inj [IsPruferDomain R] {I B C : Ideal R} (hI : I.FG)
    (h0 : I ≠ ⊥) : I * B = I * C ↔ B = C := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hunit := IsPruferDomain.isUnit_coeIdeal I hI h0
  refine FractionalIdeal.coeIdeal_injective (K := FractionRing R) (hunit.mul_right_inj.1 ?_)
  rw [← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul, h]

/-- In a Prüfer domain, a finitely generated ideal divides exactly the ideals it contains. -/
theorem IsPruferDomain.dvd_iff_le [IsPruferDomain R] {I J : Ideal R} (hI : I.FG) :
    I ∣ J ↔ J ≤ I := by
  refine ⟨le_of_dvd, fun hle => ?_⟩
  rcases eq_or_ne I ⊥ with rfl | h0
  · rw [le_bot_iff.1 hle]
  · exact dvd_of_isUnit_of_le (IsPruferDomain.isUnit_coeIdeal I hI h0) hle

/-! ### Products, sums and intersections -/

/-- In a Prüfer domain, multiplication by an ideal distributes over the intersection of ideals. -/
theorem IsPruferDomain.mul_inf [IsPruferDomain R] (A B C : Ideal R) :
    A * (B ⊓ C) = A * B ⊓ A * C := by
  refine eq_of_localization_maximal fun P _ => ?_
  simp only [Ideal.map_mul, IsLocalization.map_inf P.primeCompl]
  -- The ideals of the valuation ring `R_P` are totally ordered.
  rcases total_of (· ≤ ·) (B.map (algebraMap R (Localization.AtPrime P)))
    (C.map (algebraMap R (Localization.AtPrime P))) with h | h
  · rw [inf_eq_left.2 h, inf_eq_left.2 (mul_mono_right h)]
  · rw [inf_eq_right.2 h, inf_eq_right.2 (mul_mono_right h)]

/-- In a Prüfer domain, the lattice of ideals is distributive. -/
theorem IsPruferDomain.inf_sup_left [IsPruferDomain R] (A B C : Ideal R) :
    A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C := by
  refine eq_of_localization_maximal fun P _ => ?_
  simp only [Ideal.map_sup, IsLocalization.map_inf P.primeCompl]
  -- The ideals of the valuation ring `R_P` are totally ordered.
  rcases total_of (· ≤ ·) (B.map (algebraMap R (Localization.AtPrime P)))
    (C.map (algebraMap R (Localization.AtPrime P))) with h | h
  · rw [sup_eq_right.2 h, sup_eq_right.2 (inf_le_inf_left _ h)]
  · rw [sup_eq_left.2 h, sup_eq_left.2 (inf_le_inf_left _ h)]

/-- In a Prüfer domain, the product of the sum and the intersection of two ideals is their
product. -/
theorem IsPruferDomain.sup_mul_inf [IsPruferDomain R] (I J : Ideal R) :
    (I ⊔ J) * (I ⊓ J) = I * J := by
  refine eq_of_localization_maximal fun P _ => ?_
  simp only [Ideal.map_mul, Ideal.map_sup, IsLocalization.map_inf P.primeCompl]
  -- The ideals of the valuation ring `R_P` are totally ordered.
  rcases total_of (· ≤ ·) (I.map (algebraMap R (Localization.AtPrime P)))
    (J.map (algebraMap R (Localization.AtPrime P))) with h | h
  · rw [sup_eq_right.2 h, inf_eq_left.2 h, mul_comm]
  · rw [sup_eq_left.2 h, inf_eq_right.2 h]

/-! ### Criteria for Prüfer domains -/

/-- If every ideal `(a, b)` with `a` and `b` nonzero divides a nonzero principal ideal, then `R` is
a Prüfer domain. -/
theorem IsPruferDomain.of_forall_exists_mul_eq_span_singleton
    (h : ∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ (J : Ideal R) (c : R), c ≠ 0 ∧ span {a, b} * J = span {c}) :
    IsPruferDomain R := by
  refine (isPruferDomain_iff_isUnit_span_pair R).2 fun a b hab => ?_
  -- If `a` or `b` is zero, then `(a, b)` is principal and nonzero.
  obtain ⟨J, c, hc, hJ⟩ : ∃ (J : Ideal R) (c : R), c ≠ 0 ∧ span {a, b} * J = span {c} := by
    rcases eq_or_ne a 0 with rfl | ha
    · refine ⟨⊤, b, fun hb => hab ?_, by simp⟩
      simp [hb]
    rcases eq_or_ne b 0 with rfl | hb
    · exact ⟨⊤, a, ha, by simp⟩
    exact h a b ha hb
  exact isUnit_coeIdeal_of_mul_eq_span_singleton (mem_nonZeroDivisors_of_ne_zero hc) hJ

/-- If for all nonzero `a` and `b` some `r` has `a ∣ r * b` and `b ∣ (1 - r) * a`, then `R` is a
Prüfer domain. -/
private theorem IsPruferDomain.of_forall_exists_dvd_mul_and_dvd_one_sub_mul
    (h : ∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ r, a ∣ r * b ∧ b ∣ (1 - r) * a) : IsPruferDomain R := by
  -- `(a, b) * (r * b, (1 - r) * a) = (a * b)`.
  refine IsPruferDomain.of_forall_exists_mul_eq_span_singleton fun a b ha hb => ?_
  obtain ⟨r, ⟨x, hx⟩, ⟨y, hy⟩⟩ := h a b ha hb
  refine ⟨span {r * b, (1 - r) * a}, a * b, mul_ne_zero ha hb, le_antisymm ?_ ?_⟩
  · rw [span_mul_span, span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rw [SetLike.mem_coe, mem_span_singleton]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨r, by ring⟩
    · exact ⟨y, by rw [hy]; ring⟩
    · exact ⟨x, by rw [hx]; ring⟩
    · exact ⟨1 - r, by ring⟩
  · rw [span_singleton_le_iff_mem]
    have hab : a * b = a * (r * b) + b * ((1 - r) * a) := by ring
    rw [hab]
    exact add_mem
      (mul_mem_mul (subset_span (by simp)) (subset_span (by simp)))
      (mul_mem_mul (subset_span (by simp)) (subset_span (by simp)))

/-- If nonzero finitely generated ideals can be cancelled, then `R` is a Prüfer domain. -/
private theorem IsPruferDomain.of_forall_mul_eq_mul
    (h : ∀ I B C : Ideal R, I.FG → I ≠ ⊥ → I * B = I * C → B = C) : IsPruferDomain R := by
  -- For nonzero `a`, cancelling `I = (a, b)` produces `r` with `a ∣ r * b` and `b ∣ (1 - r) * a`.
  refine IsPruferDomain.of_forall_exists_dvd_mul_and_dvd_one_sub_mul fun a b ha _ => ?_
  set I := span {a, b}
  have hI : I.FG := Submodule.fg_span (Set.toFinite _)
  have haI : a ∈ I := subset_span (by simp)
  have hbI : b ∈ I := subset_span (by simp)
  have h0 : I ≠ ⊥ := fun h0 => ha (mem_bot.1 (h0 ▸ haI))
  -- Cancellation of `I` also cancels inclusions: `I * C = I * (B ⊔ C)` gives `B ⊔ C = C`.
  have hle (B C : Ideal R) (hBC : I * B ≤ I * C) : B ≤ C := by
    refine sup_eq_right.1 (h I _ _ hI h0 ?_)
    rw [Ideal.mul_sup, sup_eq_right.2 hBC]
  -- From `a * b * I ≤ (a ^ 2, b ^ 2) * I`, write `a * b = x * a ^ 2 + y * b ^ 2`.
  obtain ⟨x, y, hxy⟩ : ∃ x y, x * a ^ 2 + y * b ^ 2 = a * b := by
    refine mem_span_pair.1 ((span_singleton_le_iff_mem _).1 (hle _ _ ?_))
    rw [mul_comm I, mul_comm I, span_singleton_mul_le_iff]
    intro z hz
    obtain ⟨u, v, rfl⟩ := mem_span_pair.1 hz
    have : a * b * (u * a + v * b) = a ^ 2 * (u * b) + b ^ 2 * (v * a) := by ring
    rw [this]
    exact add_mem (mul_mem_mul (subset_span (by simp)) (I.mul_mem_left _ hbI))
      (mul_mem_mul (subset_span (by simp)) (I.mul_mem_left _ haI))
  -- From `y * b * I ≤ a * I`, write `y * b = a * r`.
  obtain ⟨r, hr⟩ : a ∣ y * b := by
    refine mem_span_singleton.1 ((span_singleton_le_iff_mem _).1 (hle _ _ ?_))
    rw [mul_comm I, mul_comm I, span_singleton_mul_le_iff]
    intro z hz
    obtain ⟨u, v, rfl⟩ := mem_span_pair.1 hz
    have : y * b * (u * a + v * b) = a * (u * y * b + v * (b - x * a)) := by
      linear_combination v * hxy
    rw [this]
    exact mul_mem_mul (mem_span_singleton_self a)
      (add_mem (I.mul_mem_left _ hbI) (I.mul_mem_left _ (sub_mem hbI (I.mul_mem_left _ haI))))
  -- Now `x * a = (1 - r) * b`, as `a * (x * a - (1 - r) * b) = 0`.
  have hxa : x * a = (1 - r) * b := by
    refine mul_left_cancel₀ ha ?_
    linear_combination hxy - b * hr
  exact ⟨1 - r, ⟨x, by linear_combination -hxa⟩, ⟨y, by linear_combination -hr⟩⟩

/-! ### The characterizations -/

variable (R)

/-- A domain is a Prüfer domain exactly when nonzero finitely generated ideals can be cancelled,
exactly when every finitely generated ideal divides every ideal it contains. -/
theorem isPruferDomain_tfae_cancel :
    List.TFAE
      [IsPruferDomain R,
        ∀ I B C : Ideal R, I.FG → I ≠ ⊥ → I * B = I * C → B = C,
        ∀ I J : Ideal R, I.FG → J ≤ I → I ∣ J] := by
  tfae_have 1 → 2 := fun _ I B C hI h0 => (IsPruferDomain.mul_right_inj hI h0).1
  tfae_have 1 → 3 := fun _ I J hI => (IsPruferDomain.dvd_iff_le hI).2
  tfae_have 2 → 1 := IsPruferDomain.of_forall_mul_eq_mul
  tfae_have 3 → 1 := fun h => by
    refine IsPruferDomain.of_forall_exists_mul_eq_span_singleton fun a b ha _ => ?_
    obtain ⟨J, hJ⟩ := h (span {a, b}) (span {a}) (Submodule.fg_span (Set.toFinite _))
      (span_mono (by simp))
    exact ⟨J, a, ha, hJ.symm⟩
  tfae_finish

/-- A domain is a Prüfer domain exactly when multiplication of ideals distributes over their
intersection, exactly when the lattice of ideals is distributive. -/
theorem isPruferDomain_tfae_distrib :
    List.TFAE
      [IsPruferDomain R,
        ∀ A B C : Ideal R, A * (B ⊓ C) = A * B ⊓ A * C,
        ∀ A B C : Ideal R, A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C] := by
  tfae_have 1 → 2 := fun _ => IsPruferDomain.mul_inf
  tfae_have 1 → 3 := fun _ => IsPruferDomain.inf_sup_left
  tfae_have 2 → 1 := fun h => by
    -- `(a, b) * ((a) ⊓ (b)) = (a * b)`.
    refine IsPruferDomain.of_forall_exists_mul_eq_span_singleton fun a b ha hb => ?_
    refine ⟨span {a} ⊓ span {b}, a * b, mul_ne_zero ha hb, le_antisymm ?_ ?_⟩
    · rw [← span_singleton_mul_span_singleton, span_insert, Ideal.sup_mul, sup_le_iff]
      exact ⟨mul_mono_right inf_le_right, (mul_mono_right inf_le_left).trans_eq (mul_comm _ _)⟩
    · rw [h, le_inf_iff, span_singleton_le_iff_mem, span_singleton_le_iff_mem]
      exact ⟨mul_comm a b ▸ mul_mem_mul (subset_span (by simp)) (mem_span_singleton_self a),
        mul_mem_mul (subset_span (by simp)) (mem_span_singleton_self b)⟩
  tfae_have 3 → 1 := fun h => by
    refine IsPruferDomain.of_forall_exists_dvd_mul_and_dvd_one_sub_mul fun a b _ _ => ?_
    -- Write `a = t + s` with `t ∈ (a) ⊓ (b)` and `s ∈ (a) ⊓ (a - b)`, so `s = (a - b) * r`.
    have ha : a ∈ span {a} ⊓ (span {b} ⊔ span {a - b}) :=
      ⟨mem_span_singleton_self a, Submodule.mem_sup.2 ⟨b, mem_span_singleton_self b, a - b,
        mem_span_singleton_self _, by ring⟩⟩
    rw [h] at ha
    obtain ⟨t, ⟨-, ht⟩, s, ⟨hsa, hs⟩, hts⟩ := Submodule.mem_sup.1 ha
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hs
    obtain ⟨u, hu⟩ := mem_span_singleton.1 hsa
    obtain ⟨v, hv⟩ := mem_span_singleton.1 ht
    exact ⟨r, ⟨r - u, by linear_combination -hu⟩, ⟨v - r, by linear_combination hv - hts⟩⟩
  tfae_finish

/-- A domain is a Prüfer domain exactly when `(I ⊔ J) * (I ⊓ J) = I * J` for all ideals `I` and
`J`. -/
theorem isPruferDomain_iff_sup_mul_inf :
    IsPruferDomain R ↔ ∀ I J : Ideal R, (I ⊔ J) * (I ⊓ J) = I * J := by
  refine ⟨fun _ => IsPruferDomain.sup_mul_inf, fun h => ?_⟩
  -- `(a, b) * ((a) ⊓ (b)) = (a) * (b) = (a * b)`.
  refine IsPruferDomain.of_forall_exists_mul_eq_span_singleton fun a b ha hb => ?_
  refine ⟨span {a} ⊓ span {b}, a * b, mul_ne_zero ha hb, ?_⟩
  rw [span_insert, h, span_singleton_mul_span_singleton]

end TauCeti
