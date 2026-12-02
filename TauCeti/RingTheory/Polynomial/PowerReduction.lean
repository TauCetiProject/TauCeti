/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.Radical.Basic
public import TauCeti.RingTheory.Polynomial.Factors

/-!
# Removing common powers from a polynomial

Removing the largest scalar power whose exponent divides a character order preserves the radical
and leaves a polynomial to which the Kummer point-count bound applies. Over a perfect field the
scalar-power condition is preserved and reflected by every field extension.
-/

public section

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

namespace TauCeti.Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- Remove the largest power dividing `d`. The remaining polynomial has the same radical, and
none of the nontrivial divisors of the remaining exponent can be removed again. -/
theorem exists_maximal_const_mul_pow {f : F[X]} {d : ℕ} (hd : 0 < d)
    (hf : ¬ ∃ a : F, ∃ g : F[X], f = C a * g ^ d) :
    ∃ (r : ℕ) (a : F) (g : F[X]), 0 < r ∧ r ∣ d ∧ 1 < d / r ∧ a ≠ 0 ∧
      f = C a * g ^ r ∧ radical f = radical g ∧
      ∀ e : ℕ, e ∣ d / r → 1 < e → ¬ ∃ b : F, ∃ h : F[X], g = C b * h ^ e := by
  classical
  let s := d.divisors.filter fun r ↦ ∃ a : F, ∃ g : F[X], f = C a * g ^ r
  have h1 : 1 ∈ s := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd d, hd.ne'⟩, 1, f, by simp⟩
  let r := s.max' ⟨1, h1⟩
  have hr : r ∈ s := s.max'_mem _
  obtain ⟨hrd, a, g, hfg⟩ := Finset.mem_filter.mp hr
  have hrd : r ∣ d := (Nat.mem_divisors.mp hrd).1
  have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hrd hd
  have ha : a ≠ 0 := by
    rintro rfl
    exact hf ⟨0, 1, by simpa using hfg⟩
  have hrlt : 1 < d / r := by
    have hrne : r ≠ d := fun h ↦ hf ⟨a, g, h ▸ hfg⟩
    have hmul := Nat.div_mul_cancel hrd
    by_contra! h
    interval_cases d / r <;> simp_all
  refine ⟨r, a, g, hrpos, hrd, hrlt, ha, hfg, ?_, ?_⟩
  · rw [hfg, radical_mul_of_isUnit_left ((isUnit_iff_ne_zero.mpr ha).map C),
      radical_pow _ hrpos.ne']
  · rintro e he hepos ⟨b, h, hgh⟩
    have hre : r * e ∈ s := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_of_dvd_div hrd he, hd.ne'⟩,
      a * b ^ r, h, by rw [hfg, hgh, mul_pow, Polynomial.C_mul, Polynomial.C_pow,
        mul_assoc, Nat.mul_comm r e, pow_mul]⟩
    exact (lt_mul_of_one_lt_right hrpos hepos).not_ge (s.le_max' _ hre)

omit [DecidableEq F] in
private theorem exists_const_mul_pow_of_map_eq_of_isAlgClosed [PerfectField F] (L : Type*)
    [Field L] [Algebra F L] [IsAlgClosed L] {f : F[X]} {d : ℕ} {a : L} {g : L[X]}
    (hg : f.map (algebraMap F L) = C a * g ^ d) : ∃ c : F, ∃ h : F[X], f = C c * h ^ d := by
  classical
  by_cases hf : f = 0
  · exact ⟨0, 1, by simp [hf]⟩
  have ha : a ≠ 0 := by
    rintro rfl
    exact (Polynomial.map_ne_zero hf : f.map (algebraMap F L) ≠ 0) (by simpa using hg)
  have hcount (P : F[X]) (hP : P ∈ normalizedFactors f) :
      d ∣ (normalizedFactors f).count P := by
    obtain ⟨hi, hm, -⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp hP
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero L P (degree_pos_of_irreducible hi).ne'
    have hone : (P.aroots L).count x = 1 := Multiset.count_eq_one_of_mem
      (nodup_roots (PerfectField.separable_of_irreducible hi).map) (mem_aroots.mpr ⟨hi.ne_zero, hx⟩)
    have h := congrArg (Multiset.count x)
      (filter_aroots_eq_count_normalizedFactors_nsmul_aroots (L := L) f hi hm)
    rw [Multiset.count_filter_of_pos (p := fun a : L ↦ aeval a P = 0) hx,
      Multiset.count_nsmul, hone, Nat.mul_one] at h
    rw [← h, aroots_def, hg, roots_C_mul _ ha, roots_pow, Multiset.count_nsmul]
    exact dvd_mul_right _ _
  obtain ⟨u, hu⟩ := Multiset.exists_smul_of_dvd_count (normalizedFactors f) hcount
  exact ⟨f.leadingCoeff, u.prod, by
    rw [← Multiset.prod_nsmul, ← hu, leadingCoeff_mul_prod_normalizedFactors]⟩

omit [DecidableEq F] in
/-- Over a perfect field, extending scalars to any field preserves and reflects being a
constant times a `d`th power. -/
theorem exists_const_mul_pow_map_iff [PerfectField F] (L : Type*) [Field L] [Algebra F L]
    {f : F[X]} {d : ℕ} :
    (∃ a : L, ∃ g : L[X], f.map (algebraMap F L) = C a * g ^ d) ↔
      ∃ a : F, ∃ g : F[X], f = C a * g ^ d := by
  constructor
  · rintro ⟨a, g, h⟩
    apply exists_const_mul_pow_of_map_eq_of_isAlgClosed (AlgebraicClosure L)
      (a := algebraMap L _ a) (g := g.map (algebraMap L _))
    rw [IsScalarTower.algebraMap_eq F L (AlgebraicClosure L), ← map_map, h]
    simp
  · rintro ⟨a, g, rfl⟩
    exact ⟨algebraMap F L a, g.map (algebraMap F L), by simp⟩

/-- The maximal scalar power reduces a multiplicative character to one of the complementary
order. The scalar and the character of the remaining polynomial agree pointwise at all inputs. -/
theorem exists_mulChar_power_reduction {T : Type*} [CommMonoidWithZero T]
    (χ : MulChar F T) (hχ : 0 < orderOf χ) {f : F[X]}
    (hf : ¬ ∃ a : F, ∃ g : F[X], f = C a * g ^ orderOf χ) :
    ∃ (r : ℕ) (a : F) (g : F[X]), 0 < r ∧ r ∣ orderOf χ ∧ 1 < orderOf (χ ^ r) ∧
      orderOf (χ ^ r) = orderOf χ / r ∧ a ≠ 0 ∧ f = C a * g ^ r ∧ radical f = radical g ∧
      (∀ e : ℕ, e ∣ orderOf (χ ^ r) → 1 < e → ¬ ∃ b : F, ∃ h : F[X], g = C b * h ^ e) ∧
      ∀ x : F, χ (f.eval x) = χ a * (χ ^ r) (g.eval x) := by
  obtain ⟨r, a, g, hr, hd, hq, ha, hfg, hrad, hprim⟩ :=
    exists_maximal_const_mul_pow hχ hf
  have ho := orderOf_pow_of_dvd hr.ne' hd
  refine ⟨r, a, g, hr, hd, ho ▸ hq, ho, ha, hfg, hrad, ho ▸ hprim, fun x ↦ ?_⟩
  rw [hfg, eval_mul, eval_C, eval_pow, map_mul, map_pow, MulChar.pow_apply' _ hr.ne']

end TauCeti.Polynomial
