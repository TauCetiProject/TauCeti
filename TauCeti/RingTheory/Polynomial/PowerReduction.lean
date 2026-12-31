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
public import Mathlib.RingTheory.Radical.Basic
public import TauCeti.RingTheory.Polynomial.Factors

/-!
# Removing common powers from a polynomial

For a positive integer `d`, extracting the largest scalar power with exponent dividing `d`
preserves the radical and leaves no nontrivial scalar power with exponent dividing the remaining
quotient. Over a perfect field, a polynomial is a scalar times a `d`th power precisely when
it acquires such a presentation over a field extension, including an algebraic closure.

Over any domain, a polynomial that splits is its leading coefficient times the `n`th power of a
monic polynomial as soon as `n` divides all its root multiplicities
(`Polynomial.Splits.exists_eq_C_leadingCoeff_mul_pow_of_dvd_rootMultiplicity`).
-/

public section

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

/-- Over a domain, if `n` divides the multiplicity of every root of a polynomial `p` that splits,
then `p` is its leading coefficient times the `n`th power of a monic polynomial. -/
theorem Polynomial.Splits.exists_eq_C_leadingCoeff_mul_pow_of_dvd_rootMultiplicity {R : Type*}
    [CommRing R] [IsDomain R] {p : R[X]} (hp : p.Splits) {n : ℕ}
    (h : ∀ x, n ∣ p.rootMultiplicity x) :
    ∃ q : R[X], q.Monic ∧ p = C p.leadingCoeff * q ^ n := by
  classical
  obtain ⟨s, hs⟩ := Multiset.exists_smul_of_dvd_count p.roots (k := n) fun x _ ↦ by
    rw [count_roots]
    exact h x
  refine ⟨(s.map (X - C ·)).prod, monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a, ?_⟩
  conv_lhs => rw [hp.eq_prod_roots, hs, Multiset.map_nsmul, Multiset.prod_nsmul]

namespace TauCeti.Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- Write `f = C a * g ^ r` using the largest divisor `r` of `d` for which `f` is a scalar
times an `r`th power. Then `a ≠ 0`, `1 < d / r`, the radicals agree, and no `e > 1` dividing
`d / r` presents `g` as a scalar times an `e`th power. -/
theorem exists_maximal_eq_C_mul_pow {f : F[X]} {d : ℕ} (hd : 0 < d)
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
    have hpos : 1 ≤ d / r := Nat.div_pos (Nat.le_of_dvd hd hrd) hrpos
    exact lt_of_le_of_ne hpos fun hone ↦ hrne (by simpa [← hone] using hmul)
  refine ⟨r, a, g, hrpos, hrd, hrlt, ha, hfg, ?_, ?_⟩
  · rw [hfg, radical_mul_of_isUnit_left ((isUnit_iff_ne_zero.mpr ha).map C),
      radical_pow _ hrpos.ne']
  · rintro e he hepos ⟨b, h, hgh⟩
    have hre : r * e ∈ s := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_of_dvd_div hrd he, hd.ne'⟩,
      a * b ^ r, h, by
        rw [hfg, hgh]
        simp [mul_pow, ← pow_mul, Nat.mul_comm r e, mul_assoc]⟩
    exact (lt_mul_of_one_lt_right hrpos hepos).not_ge (s.le_max' _ hre)

/-- If every irreducible factor occurs with multiplicity divisible by `d`, the polynomial is its
leading coefficient times a `d`th power. -/
theorem exists_eq_C_mul_pow_of_dvd_count_normalizedFactors {f : F[X]} {d : ℕ}
    (h : ∀ P ∈ normalizedFactors f, d ∣ (normalizedFactors f).count P) :
    ∃ q : F[X], f = C f.leadingCoeff * q ^ d := by
  obtain ⟨u, hu⟩ := Multiset.exists_smul_of_dvd_count (normalizedFactors f) h
  exact ⟨u.prod, by rw [← Multiset.prod_nsmul, ← hu, leadingCoeff_mul_prod_normalizedFactors]⟩

omit [DecidableEq F] in
private theorem exists_eq_C_mul_pow_of_map_eq_C_mul_pow [PerfectField F] (L : Type*)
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
    rw [Polynomial.count_normalizedFactors_eq_count_aroots f hi hm
      (PerfectField.separable_of_irreducible hi) hx, aroots_def, hg, roots_C_mul _ ha, roots_pow,
      Multiset.count_nsmul]
    exact dvd_mul_right _ _
  obtain ⟨q, hq⟩ := exists_eq_C_mul_pow_of_dvd_count_normalizedFactors hcount
  exact ⟨f.leadingCoeff, q, hq⟩

omit [DecidableEq F] in
/-- Over a perfect field, extending scalars to any field preserves and reflects being a
constant times a `d`th power. -/
theorem exists_map_eq_C_mul_pow_iff [PerfectField F] (L : Type*) [Field L] [Algebra F L]
    {f : F[X]} {d : ℕ} :
    (∃ a : L, ∃ g : L[X], f.map (algebraMap F L) = C a * g ^ d) ↔
      ∃ a : F, ∃ g : F[X], f = C a * g ^ d := by
  constructor
  · rintro ⟨a, g, h⟩
    apply exists_eq_C_mul_pow_of_map_eq_C_mul_pow (AlgebraicClosure L)
      (a := algebraMap L _ a) (g := g.map (algebraMap L _))
    rw [IsScalarTower.algebraMap_eq F L (AlgebraicClosure L), ← map_map, h]
    simp
  · rintro ⟨a, g, rfl⟩
    exact ⟨algebraMap F L a, g.map (algebraMap F L), by simp⟩

end TauCeti.Polynomial
