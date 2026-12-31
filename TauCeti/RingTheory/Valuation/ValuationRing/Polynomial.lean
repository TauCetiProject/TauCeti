/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.Integral

/-!
# Normalizing a polynomial over a valuation ring

Let `A` be a commutative ring in which any two elements are comparable for divisibility
(`PreValuationRing A`), for example a valuation ring. Then a nonzero polynomial over `A` is a
nonzero constant times a polynomial with a coefficient equal to `1`: divide by a coefficient that
divides all the others.

Let `V` be a valuation ring with fraction field `L`. If the residue field of `V` is infinite, the
integrality of a polynomial over `L` can be tested at a single unit of `V`, depending on the
polynomial. If `L` is algebraically closed, then in finitely many coefficients `aᵢ` of positive
degrees `nᵢ`, not all in `V`, the substitution `X ↦ t X` for a suitable `t` in the maximal ideal
makes all the coefficients `aᵢ t ^ nᵢ` integral and one of them equal to `1`.

## Main statements

* `ValuationRing.exists_coeff_eq_one_and_eq_C_mul`: over such a ring, a nonzero polynomial is a
  nonzero constant times a polynomial with a coefficient equal to `1`.
* `ValuationRing.exists_unit_mem_lifts_of_eval_mem_range`: if the residue field is infinite, a
  polynomial over the fraction field is integral as soon as its value at a suitable unit is.
* `ValuationRing.exists_forall_mul_pow_mem_range`: weighted scaling of finitely many elements of an
  algebraically closed fraction field to integral elements, one of which is `1`.
-/

public section

open Polynomial IsLocalRing

namespace ValuationRing

/-- **Normalizing a polynomial over a valuation ring.** Over a commutative ring `A` with
`PreValuationRing A`, a nonzero polynomial `p` is `C c * q` for a nonzero `c ∈ A` and a polynomial
`q` one of whose coefficients is `1`. -/
theorem exists_coeff_eq_one_and_eq_C_mul {A : Type*} [CommRing A] [PreValuationRing A]
    {p : A[X]} (hp : p ≠ 0) : ∃ c ≠ 0, ∃ q : A[X], (∃ i, q.coeff i = 1) ∧ p = C c * q := by
  classical
  have : Nontrivial A := nontrivial_iff.mp ⟨⟨p, 0, hp⟩⟩
  -- The ideals of `A` are totally ordered, so some coefficient divides all the others.
  obtain ⟨k, hk, hmax⟩ := p.support.exists_max_image (fun i ↦ Ideal.span {p.coeff i})
    (nonempty_support_iff.mpr hp)
  obtain ⟨q, hq⟩ := (C_dvd_iff_dvd_coeff _ _).mpr fun i ↦ by
    by_cases hi : i ∈ p.support
    · exact Ideal.span_singleton_le_span_singleton.mp (hmax i hi)
    · rw [notMem_support_iff.mp hi]
      exact dvd_zero _
  -- Add `monomial k (1 - q.coeff k)` to `q`; this does not change `C (p.coeff k) * q`.
  have hk' := congrArg (·.coeff k) hq
  simp only [coeff_C_mul] at hk'
  refine ⟨p.coeff k, mem_support_iff.mp hk, q + monomial k (1 - q.coeff k), ⟨k, by simp⟩, ?_⟩
  rw [mul_add, C_mul_monomial, mul_sub, mul_one, ← hk', sub_self, monomial_zero_right, add_zero]
  exact hq

variable {V L : Type*} [CommRing V] [IsDomain V] [ValuationRing V] [Field L] [Algebra V L]
  [IsFractionRing V L]

/-- **Testing integrality of a polynomial at a unit.** Let `V` be a valuation ring with infinite
residue field and fraction field `L`. For every `p ∈ L[X]` there is a unit `s` of `V` such that `p`
has coefficients in `V` as soon as `p(s) ∈ V`. -/
theorem exists_unit_mem_lifts_of_eval_mem_range [Infinite (ResidueField V)] (p : L[X]) :
    ∃ s : Vˣ, p.eval (algebraMap V L s) ∈ Set.range (algebraMap V L) →
      p ∈ lifts (algebraMap V L) := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨1, fun _ ↦ zero_mem _⟩
  -- Write `p = c q` with `q` integral and primitive.
  obtain ⟨b, hbV, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors V) p
  have hb0 : algebraMap V L b ≠ 0 := by simpa using nonZeroDivisors.ne_zero hbV
  obtain ⟨c, -, q, ⟨i, hi⟩, hq⟩ := exists_coeff_eq_one_and_eq_C_mul
    (mt (IsFractionRing.integerNormalization_eq_zero_iff (A := V)).mp hp)
  have hbp : algebraMap V L b • p = C (algebraMap V L c) * q.map (algebraMap V L) := by
    rw [algebraMap_smul, ← hb, hq, Polynomial.map_mul, map_C]
  have hpq : p = C (algebraMap V L c / algebraMap V L b) * q.map (algebraMap V L) := by
    rw [(eq_inv_smul_iff₀ hb0).mpr hbp, smul_eq_C_mul, ← mul_assoc, ← C_mul, div_eq_inv_mul]
  -- Take a unit that is not a root of the reduction of `q`.
  have hq0 : X * q.map (residue V) ≠ 0 := mul_ne_zero X_ne_zero fun h ↦ by
    simpa [hi] using congrArg (fun r ↦ r.coeff i) h
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (X * q.map (residue V)).roots.toFinset
  obtain ⟨s, rfl⟩ := residue_surjective a
  obtain ⟨⟨s, rfl⟩, w, hw⟩ : IsUnit s ∧ IsUnit (q.eval s) := by
    simpa only [Multiset.mem_toFinset, mem_roots hq0, IsRoot.def, eval_mul, eval_X, eval_map_apply,
      mul_eq_zero, not_or, ← ne_eq, residue_ne_zero_iff_isUnit] using ha
  refine ⟨s, fun ⟨y, hy⟩ ↦ ?_⟩
  rw [hpq, eval_mul, eval_C, eval_map_apply, ← hw] at hy
  rw [hpq, (eq_mul_inv_iff_mul_eq₀ (by simp)).mpr hy.symm, ← map_units_inv, ← map_mul]
  exact mul_mem (C_mem_lifts _ _) ((mem_lifts _).mpr ⟨q, rfl⟩)

/-- **Weighted scaling into a valuation ring.** Let `V` be a valuation ring with algebraically
closed fraction field `L`, and let `aᵢ` be finitely many elements of `L`, not all in `V`, with
positive weights `nᵢ`. There is a nonzero `t` in the maximal ideal of `V` such that all the elements
`aᵢ t ^ nᵢ` lie in `V` and one of them is `1`. -/
theorem exists_forall_mul_pow_mem_range [IsAlgClosed L] {ι : Type*} (I : Finset ι) (a : ι → L)
    (n : ι → ℕ) (hn : ∀ i ∈ I, 0 < n i) (h : ∃ i ∈ I, a i ∉ Set.range (algebraMap V L)) :
    ∃ t ∈ maximalIdeal V, t ≠ 0 ∧
      (∀ i ∈ I, a i * algebraMap V L t ^ n i ∈ Set.range (algebraMap V L)) ∧
      ∃ i ∈ I, a i * algebraMap V L t ^ n i = 1 := by
  let v := valuation V L
  have hv : v.Integers V := integers V L
  -- Choose `nᵢ`-th roots of the `aᵢ` and among them one of largest valuation.
  have hroot (i : ι) : ∃ r : L, i ∈ I → r ^ n i = a i := by
    by_cases hi : i ∈ I
    · exact (IsAlgClosed.exists_pow_nat_eq _ (hn i hi)).imp fun _ h _ ↦ h
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose r hr using hroot
  obtain ⟨j, hj, hj1⟩ := h
  obtain ⟨i, hi, hmax⟩ := I.exists_max_image (fun i ↦ v (r i)) ⟨j, hj⟩
  have hi1 : 1 < v (r i) := by
    refine lt_of_lt_of_le (not_le.mp fun hle ↦ hj1 ?_) (hmax j hj)
    rw [← hr j hj]
    exact hv.exists_of_le_one (by rw [map_pow]; exact pow_le_one₀ zero_le hle)
  have hi0 : r i ≠ 0 := fun h ↦ by simp [h] at hi1
  obtain ⟨t, ht⟩ := hv.exists_of_le_one (r := (r i)⁻¹) (by
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ hi1.le)
  refine ⟨t, ?_, ?_, fun k hk ↦ hv.exists_of_le_one ?_, i, hi, ?_⟩
  · rw [mem_maximalIdeal, mem_nonunits_iff, hv.isUnit_iff_valuation_eq_one, ht, map_inv₀,
      inv_eq_one]
    exact hi1.ne'
  · rintro rfl
    exact inv_ne_zero hi0 (by rw [← ht, map_zero])
  · rw [ht, ← hr k hk, ← mul_pow, map_pow, map_mul, map_inv₀]
    exact pow_le_one₀ zero_le (mul_inv_le_one_of_le₀ (hmax k hk) zero_le)
  · rw [ht, ← hr i hi, ← mul_pow, mul_inv_cancel₀ hi0, one_pow]

end ValuationRing
