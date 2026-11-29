/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Complex.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coefficient bounds for inverses of power series

Over a seminormed ring, the power-series inverse of a polynomial whose constant coefficient is a
unit has geometrically bounded coefficients. This is what makes sums against such an inverse
converge when the other factor decays faster than any geometric sequence, as for entire series.

For a quadratic `(1 - α X) (1 - β X)` the inverse is the product of two geometric series, so its
`m`-th coefficient is the complete homogeneous sum `∑_{i + j = m} αⁱ βʲ`, of norm at most
`(m + 1) rᵐ` when `‖α‖, ‖β‖ ≤ r`. A real quadratic `1 - a X + q X²` of nonpositive discriminant,
`a² ≤ 4 q`, factors over `ℂ` with two roots of absolute value `√q`, so the coefficients of its
inverse are at most `(m + 1) √qᵐ` in absolute value. This is the shape of the Hasse bound for the
local factor of an elliptic curve at a prime of good reduction, and of the Ramanujan bound for the
Hecke polynomial of a modular form.

## Main results

* `PowerSeries.norm_coeff_invOfUnit_coe_le`: for a polynomial `p` and a unit `u`, the `k`-th
  coefficient of `invOfUnit p u` is at most `‖u⁻¹‖ * (1 + ‖u⁻¹‖ * ∑ᵢ ‖pᵢ‖) ^ k`. When `u` is the
  constant coefficient of `p`, `invOfUnit p u` is the inverse of `p`.
* `PowerSeries.coeff_eq_sum_antidiagonal_of_mul_eq_one`: the coefficients of an inverse of
  `(1 - α X) (1 - β X)` are `∑_{i + j = m} αⁱ βʲ`.
* `PowerSeries.norm_coeff_le_of_mul_eq_one`: if `‖α‖, ‖β‖ ≤ r` they are at most `(m + 1) rᵐ`.
* `PowerSeries.abs_coeff_le_of_mul_eq_one_of_sq_le`: the coefficients of a real inverse of
  `1 - a X + q X²` with `a² ≤ 4 q` are at most `(m + 1) √qᵐ` in absolute value.
-/

public section

namespace PowerSeries

open Finset

variable {R : Type*} [SeminormedRing R]

/-- **Geometric growth of the inverse of a polynomial.** For a polynomial `p` and any unit `u`,
the `k`-th coefficient of `invOfUnit p u` is bounded by `‖u⁻¹‖ * (1 + ‖u⁻¹‖ * ∑ᵢ ‖pᵢ‖) ^ k`.
When `u` is the constant coefficient of `p`, `invOfUnit p u` is the power series inverse of `p`
(`PowerSeries.mul_invOfUnit`), so this bounds the coefficients of that inverse. -/
theorem norm_coeff_invOfUnit_coe_le (p : Polynomial R) (u : Rˣ) (k : ℕ) :
    ‖coeff k (invOfUnit (p : R⟦X⟧) u)‖ ≤
      ‖(↑u⁻¹ : R)‖ * (1 + ‖(↑u⁻¹ : R)‖ * ∑ i ∈ p.support, ‖p.coeff i‖) ^ k := by
  set A := ‖(↑u⁻¹ : R)‖
  set s := ∑ i ∈ p.support, ‖p.coeff i‖
  have hC : 1 ≤ 1 + A * s := le_add_of_nonneg_right (by positivity)
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  obtain _ | k := k
  · simp [coeff_invOfUnit, A]
  rw [coeff_invOfUnit, ite_eq_right k.succ_ne_zero, neg_mul, norm_neg]
  simp only [Polynomial.coeff_coe]
  -- Each term of the recursion is bounded by `‖pᵢ‖ * (A * (1 + A * s) ^ k)`.
  have hterm (x : ℕ × ℕ) : ‖if x.2 < k + 1 then p.coeff x.1 * coeff x.2 (invOfUnit (p : R⟦X⟧) u)
      else 0‖ ≤ ‖p.coeff x.1‖ * (A * (1 + A * s) ^ k) := by
    split_ifs with hx
    · refine (norm_mul_le _ _).trans ?_
      gcongr
      exact (ih _ hx).trans (by gcongr; omega)
    · simp only [norm_zero]
      positivity
  have hsupp : ∑ x ∈ antidiagonal (k + 1), ‖p.coeff x.1‖ ≤ s := by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_filter_of_ne (p := (· ∈ p.support))
      fun i _ hi ↦ Polynomial.mem_support_iff.mpr fun h ↦ hi (by simp [h])]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hi ↦ (mem_filter.mp hi).2)
      fun _ _ _ ↦ norm_nonneg _
  calc ‖(↑u⁻¹ : R) * ∑ x ∈ antidiagonal (k + 1), if x.2 < k + 1 then
          p.coeff x.1 * coeff x.2 (invOfUnit (p : R⟦X⟧) u) else 0‖
      ≤ A * ∑ x ∈ antidiagonal (k + 1), ‖p.coeff x.1‖ * (A * (1 + A * s) ^ k) :=
        (norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ hterm x)) (norm_nonneg _)
    _ ≤ A * (s * (A * (1 + A * s) ^ k)) := by
        rw [← sum_mul]
        gcongr
    _ = A * (A * s) * (1 + A * s) ^ k := by ring
    _ ≤ A * (1 + A * s) * (1 + A * s) ^ k := by gcongr; linarith
    _ = A * (1 + A * s) ^ (k + 1) := by ring

section Quadratic

/-- **The inverse of `(1 - α X) (1 - β X)`** is the product of the geometric series in `α X` and
`β X`: its `m`-th coefficient is the complete homogeneous sum `∑_{i + j = m} αⁱ βʲ`. -/
theorem coeff_eq_sum_antidiagonal_of_mul_eq_one {R : Type*} [CommRing R] {α β : R} {f : R⟦X⟧}
    (hf : f * ((1 - C α * X) * (1 - C β * X)) = 1) (m : ℕ) :
    coeff m f = ∑ x ∈ antidiagonal m, α ^ x.1 * β ^ x.2 := by
  have hgeom (a : R) := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one a
  -- pair each linear factor with its geometric series, so that `hgeom` applies to both
  have hpair : (1 - C α * X) * (1 - C β * X) * (mk (fun n ↦ α ^ n) * mk (fun n ↦ β ^ n)) =
      (mk (fun n ↦ α ^ n) * (1 - C α * X)) * (mk (fun n ↦ β ^ n) * (1 - C β * X)) := by ring
  -- an inverse is unique: `f = f * (P * (g_α * g_β)) = (f * P) * (g_α * g_β) = g_α * g_β`
  have hfg : f = mk (fun n ↦ α ^ n) * mk (fun n ↦ β ^ n) := by
    calc f = f * ((1 - C α * X) * (1 - C β * X)) * (mk (fun n ↦ α ^ n) * mk (fun n ↦ β ^ n)) := by
          rw [mul_assoc, hpair, hgeom, hgeom, mul_one, mul_one]
      _ = _ := by rw [hf, one_mul]
  rw [hfg, coeff_mul]
  simp

/-- **Coefficient bound for the inverse of `(1 - α X) (1 - β X)`.** If `‖α‖ ≤ r` and `‖β‖ ≤ r`,
then the `m`-th coefficient of an inverse of `(1 - α X) (1 - β X)` has norm at most
`(m + 1) rᵐ`. -/
theorem norm_coeff_le_of_mul_eq_one {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    {α β : R} {r : ℝ} (hα : ‖α‖ ≤ r) (hβ : ‖β‖ ≤ r) {f : R⟦X⟧}
    (hf : f * ((1 - C α * X) * (1 - C β * X)) = 1) (m : ℕ) :
    ‖coeff m f‖ ≤ (m + 1) * r ^ m := by
  rw [coeff_eq_sum_antidiagonal_of_mul_eq_one hf]
  calc ‖∑ x ∈ antidiagonal m, α ^ x.1 * β ^ x.2‖
      ≤ ∑ _x ∈ antidiagonal m, r ^ m := (norm_sum_le _ _).trans <| sum_le_sum fun _ hx ↦ by
        rw [← mem_antidiagonal.mp hx, pow_add]
        exact (norm_mul_le _ _).trans <| mul_le_mul
          ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hα _))
          ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hβ _)) (norm_nonneg _)
          (pow_nonneg ((norm_nonneg _).trans hα) _)
    _ = (m + 1) * r ^ m := by simp

/-- **Coefficient bound for the inverse of a real quadratic of nonpositive discriminant.** If
`a² ≤ 4 q`, then the `m`-th coefficient of an inverse of `1 - a X + q X²` in `ℝ⟦X⟧` is at most
`(m + 1) √qᵐ` in absolute value: over `ℂ` the quadratic is `(1 - α X) (1 - β X)` for the two
conjugate roots `α`, `β` of `T² - a T + q`, both of absolute value `√q`. -/
theorem abs_coeff_le_of_mul_eq_one_of_sq_le {a q : ℝ} (h : a ^ 2 ≤ 4 * q) {f : ℝ⟦X⟧}
    (hf : f * (1 - C a * X + C q * X ^ 2) = 1) (m : ℕ) :
    |coeff m f| ≤ (m + 1) * √q ^ m := by
  have hs : √(4 * q - a ^ 2) ^ 2 = 4 * q - a ^ 2 := Real.sq_sqrt (by linarith)
  -- the root `α = (a + i √(4 q - a²)) / 2` and its conjugate
  obtain ⟨α, hαre, hαim⟩ : ∃ α : ℂ, α.re = a / 2 ∧ α.im = √(4 * q - a ^ 2) / 2 :=
    ⟨⟨_, _⟩, rfl, rfl⟩
  have hα : ‖α‖ ≤ √q := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hαre, hαim]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hfac : map Complex.ofRealHom (1 - C a * X + C q * X ^ 2) =
      (1 - C α * X) * (1 - C (starRingEnd ℂ α) * X) := by
    have hsum : α + starRingEnd ℂ α = a := Complex.ext (by simp [hαre]) (by simp)
    have hprod : α * starRingEnd ℂ α = q :=
      Complex.ext (by simp [hαre, hαim]; nlinarith) (by simp; ring)
    simp only [map_add, map_sub, map_one, map_mul, map_C, map_X, map_pow, Complex.ofRealHom_eq_coe]
    rw [← hsum, ← hprod, map_add, map_mul]
    ring
  have hf' : map Complex.ofRealHom f * ((1 - C α * X) * (1 - C (starRingEnd ℂ α) * X)) = 1 := by
    rw [← hfac, ← map_mul, hf, map_one]
  have := norm_coeff_le_of_mul_eq_one hα (by rwa [Complex.norm_conj]) hf' m
  rwa [coeff_map, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs] at this

end Quadratic

end PowerSeries
