/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Valuation.Integers
public import TauCeti.RingTheory.Valuation.Discrete.Order
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Valuation.Basic

/-!
# Restricting derivations to rings of integers

Let `O` be a ring of integers for a valuation `v` on a commutative ring `K`, in the sense of
`Valuation.Integers`, so that `O` embeds into `K` with image the elements of valuation at most
`1`. A derivation `D` of `K` that maps elements of valuation at most `1` to elements of valuation
at most `1` maps the image of `O` into itself, so it restricts to a derivation of `O`. For instance
a derivation of a valued field preserving its valuation ring restricts to that ring, so
uniqueness statements for derivations of the valuation ring pass to such derivations of the field.

If `K` is a field and such a `D` also satisfies `v (D t) ≤ v t` for some `t`, that is, `D` is
logarithmic along `t = 0`, then `v (D x) ≤ v x` for every `x` whose value is a power of that of `t`.
For a normalized discrete valuation and an element `t` of order one these are all nonzero `x`, so
`v (D x) ≤ v x` for all `x`.

## Main definitions

* `Derivation.restrictIntegers`: the restriction to `O` of a derivation of `K` preserving `O`.

## Main results

* `Derivation.algebraMap_restrictIntegers`: the restriction agrees with `D` on `O`.
* `Derivation.valuation_apply_le_of_eq_zpow`: a derivation that preserves `O` and satisfies
  `v (D t) ≤ v t` satisfies `v (D x) ≤ v x` whenever `v x` is a power of `v t`.
* `Derivation.valuation_apply_le_of_ord_eq_one`: a derivation that preserves the valuation ring of a
  normalized discrete valuation and satisfies `v (D t) ≤ v t` for an element `t` of order one
  satisfies `v (D x) ≤ v x` for all `x`.
* `Derivation.valuation_iterate_lt`: if `v (D y) ≤ v y` for all `y` and `v (D x) < v x`, then
  `v (D^[n] x) < v x` for `n ≠ 0`.
* `Derivation.valuation_apply_le_of_pow`: if `v (D (x ^ n)) ≤ v (x ^ n)` and `v n = 1`, then
  `v (D x) ≤ v x`.

## References

* `Derivation.valuation_apply_le_of_pow` is adapted from Tau Ceti pull request #75534 by roy7.
-/

public section

namespace Derivation

variable {R K Γ₀ O : Type*} [CommRing R] [CommRing K] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation K Γ₀} [CommRing O] [Algebra O K] [Algebra R K]

/-- The values on `O` of a derivation of `K` preserving `O`, as elements of `O`. -/
private noncomputable def restrictIntegersFun (D : Derivation R K K) (hv : v.Integers O)
    (hD : ∀ x, v x ≤ 1 → v (D x) ≤ 1) (x : O) : O :=
  (hv.exists_of_le_one (hD _ (hv.map_le_one x))).choose

private theorem algebraMap_restrictIntegersFun (D : Derivation R K K) (hv : v.Integers O)
    (hD : ∀ x, v x ≤ 1 → v (D x) ≤ 1) (x : O) :
    algebraMap O K (restrictIntegersFun D hv hD x) = D (algebraMap O K x) :=
  (hv.exists_of_le_one (hD _ (hv.map_le_one x))).choose_spec

variable [Algebra R O] [IsScalarTower R O K]

/-- The restriction to a ring of integers `O` of a derivation of `K` mapping elements of valuation
at most `1` to elements of valuation at most `1`. -/
noncomputable def restrictIntegers (D : Derivation R K K) (hv : v.Integers O)
    (hD : ∀ x, v x ≤ 1 → v (D x) ≤ 1) : Derivation R O O where
  toFun := restrictIntegersFun D hv hD
  map_add' x y := hv.hom_inj (by simp only [algebraMap_restrictIntegersFun, map_add])
  map_smul' r x := hv.hom_inj (by
    simp only [algebraMap_restrictIntegersFun, RingHom.id_apply, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply, leibniz, map_algebraMap, mul_zero, add_zero])
  map_one_eq_zero' := hv.hom_inj (by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, algebraMap_restrictIntegersFun, map_one,
      map_one_eq_zero, map_zero])
  leibniz' x y := hv.hom_inj (by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, algebraMap_restrictIntegersFun, map_mul, leibniz,
      map_add, smul_eq_mul])

/-- The restriction of `D` to the ring of integers agrees with `D`. -/
@[simp]
theorem algebraMap_restrictIntegers (D : Derivation R K K) (hv : v.Integers O)
    (hD : ∀ x, v x ≤ 1 → v (D x) ≤ 1) (x : O) :
    algebraMap O K (D.restrictIntegers hv hD x) = D (algebraMap O K x) :=
  algebraMap_restrictIntegersFun D hv hD x

/-- **Logarithmic derivations do not increase the valuation.** Let `D` be a derivation of a valued
field that maps elements of valuation at most `1` to elements of valuation at most `1`. If
`v (D t) ≤ v t`, then `v (D x) ≤ v x` for every `x` whose value is a power of that of `t`. -/
theorem valuation_apply_le_of_eq_zpow {R K Γ₀ : Type*} [CommSemiring R] [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} [Algebra R K] (D : Derivation R K K)
    (hD : ∀ x, v x ≤ 1 → v (D x) ≤ 1) {t : K} (ht : v (D t) ≤ v t) {x : K} {n : ℤ}
    (hx : v x = v t ^ n) : v (D x) ≤ v x := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [zpow_zero] at hx
      exact hx ▸ hD x hx.le
    · rw [map_zero, zero_zpow n hn, map_eq_zero] at hx
      simp [hx]
  -- Write `x = tⁿ u` with `v u = 1`.
  obtain ⟨u, rfl⟩ : ∃ u, x = t ^ n * u :=
    ⟨(t ^ n)⁻¹ * x, (mul_inv_cancel_left₀ (zpow_ne_zero n ht0) x).symm⟩
  have htn : v (t ^ n) ≠ 0 := by simpa using zpow_ne_zero n ht0
  have hu : v u = 1 := by
    rwa [map_mul, ← map_zpow₀, mul_eq_left₀ htn] at hx
  have hn : v (n : K) ≤ 1 := v.map_intCast_le_one n
  -- `leibniz_zpow` needs a ring of scalars, so read `D` as a derivation over `ℤ`.
  have hz : D (t ^ n) = n • t ^ (n - 1) • D t := by
    simpa only [restrictScalars_apply] using (D.restrictScalars ℤ).leibniz_zpow t n
  have h : D (t ^ n * u) = t ^ n * (D u + n * (t⁻¹ * D t) * u) := by
    rw [leibniz, hz, zpow_sub_one₀ ht0]
    simp only [smul_eq_mul, zsmul_eq_mul]
    ring
  rw [h, map_mul, map_mul, hu]
  refine mul_le_mul_right (v.map_add_le (hD u hu.le) ?_) _
  rw [map_mul, map_mul, map_mul, map_inv₀, hu, mul_one]
  exact mul_le_one hn (inv_mul_le_one_of_le₀ ht zero_le)

open scoped WithZero in
/-- **Logarithmic derivations of a discretely valued field.** Let `v` be a normalized discrete
valuation of a field and `t` an element of order one. If a derivation `D` preserves the valuation
ring and satisfies `v (D t) ≤ v t`, then `v (D x) ≤ v x` for every `x`. -/
theorem valuation_apply_le_of_ord_eq_one {R K : Type*} [CommSemiring R] [Field K] [Algebra R K]
    {v : Valuation K ℤᵐ⁰} (D : Derivation R K K) (hD : ∀ x, v x ≤ 1 → v (D x) ≤ 1) {t : K}
    (ht : v.ord t = 1) (hDt : v (D t) ≤ v t) (x : K) : v (D x) ≤ v x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have ht0 : v t ≠ 0 := v.valuation_ne_zero_of_ord_ne_zero (by simp [ht])
  refine D.valuation_apply_le_of_eq_zpow hD hDt (n := v.ord x) ?_
  rw [v.valuation_eq_exp_neg_ord (v.ne_zero_iff.2 hx), v.valuation_eq_exp_neg_ord ht0, ht,
    ← WithZero.exp_zsmul]
  simp

/-- Let `v` be a valuation of a field and `n` a natural number with `v n = 1`. If
`v (D (x ^ n)) ≤ v (x ^ n)`, then `v (D x) ≤ v x`. -/
theorem valuation_apply_le_of_pow {R K Γ₀ : Type*} [CommSemiring R] [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} [Algebra R K] (D : Derivation R K K)
    {x : K} {n : ℕ} (hn : v (n : K) = 1) (hx : v (D (x ^ n)) ≤ v (x ^ n)) : v (D x) ≤ v x := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by rintro rfl; simp at hn)
  have hx0 : 0 < v (x ^ m) := pos_iff_ne_zero.2 (v.ne_zero_iff.2 (pow_ne_zero m h0))
  rw [leibniz_pow, nsmul_eq_mul, map_mul, hn, one_mul, smul_eq_mul, map_mul, Nat.succ_sub_one,
    pow_succ, map_mul] at hx
  exact le_of_mul_le_mul_left hx hx0

/-- If a derivation `D` does not increase the valuation and `v (D x) < v x`, then
`v (D^[n] x) < v x` for every `n ≠ 0`. -/
theorem valuation_iterate_lt (D : Derivation R K K) (hD : ∀ y, v (D y) ≤ v y) {x : K}
    (hx : v (D x) < v x) {n : ℕ} (hn : n ≠ 0) : v (D^[n] x) < v x := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn'
    · simpa using hx
    · rw [Function.iterate_succ_apply']
      exact (hD _).trans_lt (ih hn')

end Derivation
