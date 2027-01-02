/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LaurentSeries
import TauCeti.RingTheory.HahnSeries.PowerSeries
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Inverting a polynomial at infinity in Laurent series

Let `f` be a polynomial of degree `n` over a commutative ring `R` in which `n` is a unit. Near
infinity, `f` behaves like its leading term, so the equation `f(x) = X ^ (-n)` has a solution
`x = X ^ (-1) v` in `R⸨X⸩` for every choice of a constant term `β` of `v ∈ R⟦X⟧` with
`lc(f) β ^ n = 1`. Indeed `X ^ n f(X ^ (-1) V)` is a polynomial in `V` over `R⟦X⟧` whose reduction
modulo `X` is `lc(f) V ^ n`, and Hensel's lemma lifts the simple root `β` of `lc(f) V ^ n - 1`.

## Main results

* `Polynomial.exists_aeval_single_mul_powerSeries_eq_single`: the solution of `f(x) = X ^ (-n)` in
  Laurent series with a given leading coefficient.
* `Polynomial.exists_coeff_neg_one_ne_zero_aeval_eq_single`: over an algebraically closed field,
  a solution exists, with a nonzero coefficient at `X ^ (-1)`.

## References

The argument follows B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), file
`POLY/Composition/PowerSeriesRoot.lean`, which treats algebraically closed fields.
-/

public section

open scoped LaurentSeries PowerSeries

namespace Polynomial

/-- **Inverting a polynomial at infinity.** Let `f` be a polynomial of degree `n` over a commutative
ring in which `n` is a unit, and let `β` satisfy `lc(f) β ^ n = 1`. Then `f(x) = X ^ (-n)` has a
solution `x = X ^ (-1) v` in Laurent series, where `v` is a power series with constant term `β`. -/
theorem exists_aeval_single_mul_powerSeries_eq_single {R : Type*} [CommRing R] {f : R[X]}
    (hn : IsUnit (f.natDegree : R)) {β : R} (hβ : f.leadingCoeff * β ^ f.natDegree = 1) :
    ∃ v : R⟦X⟧, PowerSeries.constantCoeff v = β ∧
      aeval (HahnSeries.single (-1) 1 * (v : R⸨X⸩)) f =
        HahnSeries.single (-(f.natDegree : ℤ)) 1 := by
  nontriviality R
  set n := f.natDegree
  have hn0 : n ≠ 0 := fun h ↦ hn.ne_zero (by rw [h, Nat.cast_zero])
  have hlc : IsUnit f.leadingCoeff := .of_mul_eq_one _ hβ
  have hβu : IsUnit β := (isUnit_pow_iff hn0).1 (.of_mul_eq_one_right _ hβ)
  -- `H = X ^ n f(V / X)` reduces to `lc(f) V ^ n` modulo `X`.
  set H : R⟦X⟧[X] := (f.map PowerSeries.C).scaleRoots PowerSeries.X
  have hdeg : (f.map (PowerSeries.C (R := R))).natDegree = n :=
    natDegree_map_eq_of_injective PowerSeries.C_injective f
  have hH : H.map PowerSeries.constantCoeff = f.leadingCoeff • X ^ n := by
    have hf : (f.map (PowerSeries.C (R := R))).map PowerSeries.constantCoeff = f := by
      rw [Polynomial.map_map, PowerSeries.constantCoeff_comp_C, Polynomial.map_id]
    have hne : PowerSeries.constantCoeff (f.map (PowerSeries.C (R := R))).leadingCoeff ≠ 0 := by
      rw [leadingCoeff_map_of_injective PowerSeries.C_injective, PowerSeries.constantCoeff_C]
      exact hlc.ne_zero
    rw [map_scaleRoots _ _ _ hne, hf, PowerSeries.constantCoeff_X, scaleRoots_zero]
  have hmap : (H - 1).map PowerSeries.constantCoeff = f.leadingCoeff • X ^ n - 1 := by
    rw [Polynomial.map_sub, hH, Polynomial.map_one]
  obtain ⟨v, ⟨hv, hvβ⟩, -⟩ := existsUnique_isRoot_constantCoeff_eq (H - 1) (a := β)
    (by simp [hmap, hβ])
    (by simpa [hmap, derivative_X_pow] using hlc.mul (hn.mul (hβu.pow (n - 1))))
  refine ⟨v, hvβ, ?_⟩
  have hv1 : H.eval v = 1 := by simpa [sub_eq_zero] using hv
  set φ := HahnSeries.ofPowerSeries ℤ R
  set x : R⸨X⸩ := HahnSeries.single (-1) 1 * (v : R⸨X⸩)
  have hx : φ PowerSeries.X * x = φ v := by
    simp [φ, x, ← mul_assoc]
  have hC : φ.comp PowerSeries.C = algebraMap R R⸨X⸩ := by
    rw [← PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_comp_algebraMap]
  have key : φ PowerSeries.X ^ n * aeval x f = 1 := calc
    _ = φ PowerSeries.X ^ (f.map PowerSeries.C).natDegree * eval₂ φ x (f.map PowerSeries.C) := by
      rw [hdeg, eval₂_map, hC, aeval_def]
    _ = eval₂ φ (φ PowerSeries.X * x) H := (scaleRoots_eval₂_mul φ x PowerSeries.X).symm
    _ = 1 := by rw [hx, eval₂_at_apply, hv1, map_one]
  refine (left_inv_eq_right_inv ?_ key).symm
  simp [φ]

/-- Over an algebraically closed field in which `n = deg f` is nonzero, `f(x) = X ^ (-n)` has a
solution in Laurent series with a nonzero coefficient at `X ^ (-1)`. -/
theorem exists_coeff_neg_one_ne_zero_aeval_eq_single {K : Type*} [Field K] [IsAlgClosed K]
    {f : K[X]} (hn : (f.natDegree : K) ≠ 0) :
    ∃ x : K⸨X⸩, x.coeff (-1) ≠ 0 ∧ aeval x f = HahnSeries.single (-(f.natDegree : ℤ)) 1 := by
  have hn0 : f.natDegree ≠ 0 := fun h ↦ hn (by rw [h, Nat.cast_zero])
  have hlc : f.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hn0))
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq f.leadingCoeff⁻¹ (Nat.pos_of_ne_zero hn0)
  obtain ⟨v, hvβ, hv⟩ := exists_aeval_single_mul_powerSeries_eq_single hn.isUnit
    (β := β) (by rw [hβ, mul_inv_cancel₀ hlc])
  refine ⟨_, ?_, hv⟩
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hlc (by rw [← hβ, zero_pow hn0])
  rw [HahnSeries.coeff_single_mul]
  simpa [PowerSeries.coeff_coe, hvβ] using hβ0

end Polynomial
