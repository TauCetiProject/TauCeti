/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.LocalRing.MvPolynomial
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Evaluating polynomials at integral points of a valued field

Every multivariate polynomial over a valued field is a scalar multiple of an integral polynomial
with nonzero reduction (`Valuation.exists_eq_smul_map_and_map_residue_ne_zero`). If the residue
field is infinite, finitely many multivariate polynomials therefore have a common integral point at
which the value of each dominates the values of all its coefficients
(`Valuation.exists_val_coeff_le_val_eval`): the Gauss valuations are attained simultaneously on
the unit polydisc.

Over a valuation ring with infinite residue field, suppose a finite family of integral
polynomials is linearly independent after reduction. A linear combination over the fraction
field has an integral evaluation point where its value attains the maximum coefficient valuation.
The point can also be chosen where an auxiliary polynomial of nonzero reduction has unit value.
This allows a determinant factor to be included without losing the bound.

The selection statement is motivated by `New.exists_norm_le_norm_sum_mul_eval` in
`grh/src/New/Derivatives/Divisibility/Count.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).

## References

* S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis*, Springer, 1984: equality of the
  Gauss norm and the supremum norm on the unit polydisc.
-/

public section

open IsLocalRing

namespace Valuation

open MvPolynomial

/-- Every multivariate polynomial `q` over a valued field `(K, v)` can be written as
`q = c • g.map (algebraMap v.valuationSubring K)` for some scalar `c : K` and integral polynomial
`g : MvPolynomial σ v.valuationSubring` whose reduction to the residue field is nonzero. -/
theorem exists_eq_smul_map_and_map_residue_ne_zero {K Γ₀ σ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (q : MvPolynomial σ K) :
    ∃ (c : K) (g : MvPolynomial σ v.valuationSubring),
      q = c • g.map (algebraMap v.valuationSubring K) ∧
        MvPolynomial.map (residue v.valuationSubring) g ≠ 0 := by
  obtain rfl | hq := eq_or_ne q 0
  · exact ⟨0, 1, by simp, by simp⟩
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hq
  obtain ⟨k, -, hk, hdiv⟩ := v.valuationSubring.exists_ne_zero_and_div_mem
    ⟨m, mem_support_iff.mpr hm, hm⟩
  -- Dividing by a largest coefficient gives an integral polynomial with a coefficient equal to one.
  obtain ⟨g, hg⟩ : (q.coeff k)⁻¹ • q ∈
      (MvPolynomial.map (σ := σ) (algebraMap v.valuationSubring K)).range := by
    refine mem_range_map_iff_coeffs_subset.mpr fun x hx ↦ ?_
    obtain ⟨d, hd, rfl⟩ := mem_coeffs_iff.mp hx
    have hd' : d ∈ q.support := support_smul hd
    exact ⟨⟨_, hdiv d hd'⟩, by simp [div_eq_inv_mul]⟩
  have hgk : g.coeff k = 1 := Subtype.ext <| by
    simpa [coeff_map, hk] using congrArg (·.coeff k) hg
  refine ⟨q.coeff k, g, ?_, ne_of_apply_ne (·.coeff k) (by simp [coeff_map, hgk])⟩
  rw [hg, smul_inv_smul₀ hk]

/-- Over a valued field `(K, v)` with infinite residue field, there is an integral point
`y : σ → v.valuationSubring` at which each of finitely many multivariate polynomials `f i` takes a
value at least as large as all of its coefficients.

Adapted from `New.exists_val_coeff_le_val_eval` in `grh/src/Lib/General/Algebra/SeriesBounds.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem exists_val_coeff_le_val_eval {K Γ₀ σ ι : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] [Finite ι] (v : Valuation K Γ₀)
    [Infinite (ResidueField v.valuationSubring)] (f : ι → MvPolynomial σ K) :
    ∃ y : σ → v.valuationSubring,
      ∀ (i : ι) (m : σ →₀ ℕ),
        v ((f i).coeff m) ≤ v (eval (algebraMap v.valuationSubring K ∘ y) (f i)) := by
  have := Fintype.ofFinite ι
  choose c g hfg hg using fun i ↦ exists_eq_smul_map_and_map_residue_ne_zero v (f i)
  obtain ⟨y, hy⟩ := (exists_isUnit_eval_iff (∏ i, g i)).2
    (by simpa [map_prod, Finset.prod_ne_zero_iff] using hg)
  rw [map_prod, IsUnit.prod_univ_iff] at hy
  refine ⟨y, fun i m ↦ ?_⟩
  have hle : v (algebraMap v.valuationSubring K ((g i).coeff m)) ≤
      v (algebraMap v.valuationSubring K (eval y (g i))) :=
    (valuationSubring.integers v).le_of_dvd (hy i).dvd
  rw [hfg i]
  simp only [smul_eq_C_mul, coeff_C_mul, coeff_map, eval_C, ← map_eval, map_mul]
  gcongr

/-- Suppose the reductions of a finite family of integral polynomials are linearly independent
and the residue field is infinite. A linear combination with field coefficients admits an
integral evaluation point where its value under the multiplicative valuation is the maximum of the
scalar coefficient values. For an empty family that maximum is `0`. The same point can be chosen
where `g` takes a unit value, provided `g` has nonzero reduction. -/
theorem exists_isUnit_eval_and_map_sum_mul_eval_eq_sup {K Γ σ ι : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [Fintype ι] (v : Valuation K Γ)
    [Infinite (ResidueField v.valuationSubring)]
    (P : ι → MvPolynomial σ v.valuationSubring)
    (hP : LinearIndependent (ResidueField v.valuationSubring)
      (fun i ↦ MvPolynomial.map (residue v.valuationSubring) (P i)))
    (g : MvPolynomial σ v.valuationSubring)
    (hg : MvPolynomial.map (residue v.valuationSubring) g ≠ 0)
    (c : ι → K) :
    ∃ x : σ → v.valuationSubring, IsUnit (eval x g) ∧
      v (∑ j, c j * (eval x (P j) : K)) = Finset.univ.sup (fun i ↦ v (c i)) := by
  classical
  by_cases hc : ∀ i, c i = 0
  · obtain ⟨x, hx⟩ := (exists_isUnit_eval_iff g).2 hg
    refine ⟨x, hx, ?_⟩
    simp only [hc, zero_mul, Finset.sum_const_zero, map_zero]
    exact le_antisymm zero_le (Finset.sup_le fun _ _ ↦ le_rfl)
  push Not at hc
  obtain ⟨j, hj⟩ := hc
  -- Divide by a largest coefficient before reducing; its own normalized coefficient is one.
  obtain ⟨i, -, hi₀, hdiv⟩ := v.valuationSubring.exists_ne_zero_and_div_mem
    ⟨j, Finset.mem_univ j, hj⟩
  let a (k : ι) : v.valuationSubring := ⟨c k / c i, hdiv k (Finset.mem_univ k)⟩
  have hmax (k : ι) : v (c k) ≤ v (c i) := by
    rw [← div_le_one₀ ((Valuation.pos_iff v).mpr hi₀), ← map_div₀]
    exact (v.mem_valuationSubring_iff _).1 (a k).property
  have ha : a i = 1 := Subtype.ext (div_self hi₀)
  let Q := ∑ k, a k • P k
  have hQ : MvPolynomial.map (residue v.valuationSubring) Q ≠ 0 := by
    intro h
    have hsum : ∑ k, residue v.valuationSubring (a k) •
        MvPolynomial.map (residue v.valuationSubring) (P k) = 0 := by
      simpa [Q, smul_eq_C_mul] using h
    simpa [ha] using (linearIndependent_iff'.mp hP _ _ hsum i (Finset.mem_univ i))
  obtain ⟨x, hx⟩ := (exists_isUnit_eval_iff (Q * g)).2 (by simpa using mul_ne_zero hQ hg)
  rw [map_mul, (Commute.all _ _).isUnit_mul_iff] at hx
  have heval : (∑ k, c k * (eval x (P k) : K)) = c i * (eval x Q : K) := by
    simp only [Q, map_sum, MvPolynomial.smul_eval]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    -- The underlying field element of `a k` is the normalized coefficient.
    have hcoe : (a k : K) = c k / c i := rfl
    rw [hcoe, ← mul_assoc, mul_comm (c i), div_mul_cancel₀ _ hi₀]
  have hval : v (eval x Q : K) = 1 :=
    (Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one.mp hx.1
  refine ⟨x, hx.2, ?_⟩
  rw [heval, map_mul, hval, mul_one]
  exact le_antisymm (Finset.le_sup (f := fun k ↦ v (c k)) (Finset.mem_univ i))
    (Finset.sup_le fun k _ ↦ hmax k)

end Valuation
