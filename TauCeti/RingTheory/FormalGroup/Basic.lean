/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FormalGroup.Basic
-- Proof-only: the lowest-order effect of perturbing a substitution.
import TauCeti.RingTheory.MvPowerSeries.Order
-- Proof-only: the coefficients of `f(Y, X)`.
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Coefficients of formal group laws

Mathlib states commutativity of a formal group law `F(X, Y)` as the identity `F(X, Y) = F(Y, X)`
of power series. This file records its coefficientwise form: the coefficient of `XⁱYʲ` in `F`
equals that of `XʲYⁱ`. It also records the lowest-order effect of perturbing an argument of a
formal group law: since `F(X, Y) = X + Y + ⋯`, perturbing `x` or `y` by a series `e` of order at
least `n ≥ 1` adds `e` to `F(x, y)`, up to terms of degree greater than `n`. Finally, since
`F(0, Y) = Y`, a formal group law is `Y + X G(X, Y)` with `G(0, 0) = 1`; this is what makes the
difference `F(x, y) - y` of two points a unit multiple of `x`.

## Main results

* `FormalGroup.coeff_single_zero`, `FormalGroup.coeff_single_one`: the coefficients of `Xⁿ` and
  `Yⁿ` in a formal group law are `1` for `n = 1` and `0` otherwise.
* `FormalGroup.coeff_comm`: the coefficients of a commutative formal group law are symmetric.
* `FormalGroup.le_order_subst_add_left_sub`, `FormalGroup.le_order_subst_add_right_sub`:
  `F(x + e, y) ≡ F(x, y) + e` and `F(x, y + e) ≡ F(x, y) + e` modulo terms of degree greater than
  `n`, for `e` of order at least `n ≥ 1`.
* `FormalGroup.exists_eq_X_one_add_X_zero_mul`, `FormalGroup.exists_subst_sub_eq_mul`:
  `F(X, Y) = Y + X G(X, Y)` with `G(0, 0) = 1`, so `F(x, y) - y` is `x` times a unit.
* `FormalGroup.exists_eq_X_zero_add_X_one_add_mul`: `F(X, Y) = X + Y + X Y G(X, Y)`.
* `FormalGroup.le_order_subst_pair_sub`: if `F, G` and `(a₁, a₂), (b₁, b₂)` agree below degree `M`,
  then `F(a₁, a₂)` and `G(b₁, b₂)` agree below degree `M`.
-/

public section

open MvPowerSeries Finsupp

variable {A : Type*} [CommRing A]

namespace FormalGroup

/-- The coefficient of `Xⁿ` in a formal group law `F(X, Y)`: since `F(X, 0) = X`, it is `1` for
`n = 1` and `0` otherwise. -/
theorem coeff_single_zero (F : FormalGroup A) (n : ℕ) :
    coeff (single 0 n) F.toPowerSeries = if n = 1 then 1 else 0 := by
  rw [← coeff_subst_X_zero, ← Xzero, Xzero_eq_X, PowerSeries.coeff_X]

/-- The coefficient of `Yⁿ` in a formal group law `F(X, Y)`: since `F(0, Y) = Y`, it is `1` for
`n = 1` and `0` otherwise. -/
theorem coeff_single_one (F : FormalGroup A) (n : ℕ) :
    coeff (single 1 n) F.toPowerSeries = if n = 1 then 1 else 0 := by
  rw [← coeff_subst_zero_X, ← zeroX, zeroX_eq_X, PowerSeries.coeff_X]

/-- The coefficients of a commutative formal group law are symmetric: the coefficient of `XⁱYʲ`
equals that of `XʲYⁱ`. -/
theorem coeff_comm (F : FormalGroup A) [F.IsComm] (i j : ℕ) :
    coeff (single 0 i + single 1 j) F.toPowerSeries =
      coeff (single 0 j + single 1 i) F.toPowerSeries := by
  conv_lhs => rw [IsComm.comm (F := F)]
  simp [coeff_subst_X_one_X_zero]

section Perturbation

variable (F : FormalGroup A) {σ : Type*} {x y e : MvPowerSeries σ A}

/-- Perturbing the `i`-th argument of `F` by a series `e` of order at least `n ≥ 1` adds `e` to
`F(x, y)`, up to terms of degree greater than `n`. -/
private theorem le_order_subst_update_add_sub (hx : constantCoeff x = 0)
    (hy : constantCoeff y = 0) (i : Fin 2) {n : ℕ} (hn : n ≠ 0) (he : n ≤ e.order) :
    ((n + 1 : ℕ) : ℕ∞) ≤ (F.toPowerSeries.subst (Function.update ![x, y] i (![x, y] i + e)) -
      F.toPowerSeries.subst ![x, y] - e).order := by
  have hxy₀ : ∀ j, constantCoeff (![x, y] j) = 0 := fun j ↦ by fin_cases j <;> simp [hx, hy]
  have h := MvPowerSeries.le_order_subst_update_add_sub F.toPowerSeries
    (hasSubst_of_constantCoeff_zero hxy₀) hxy₀ i hn he
  have hi : coeff (single i 1) F.toPowerSeries = 1 := by
    fin_cases i
    exacts [F.lin_coeff_X, F.lin_coeff_Y]
  rwa [hi, map_one, one_smul] at h

/-- Perturbing the first argument of `F` by a series `e` of order at least `n ≥ 1` adds `e` to
`F(x, y)`, up to terms of degree greater than `n`. -/
theorem le_order_subst_add_left_sub (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
    {n : ℕ} (hn : n ≠ 0) (he : n ≤ e.order) :
    ((n + 1 : ℕ) : ℕ∞) ≤
      (F.toPowerSeries.subst ![x + e, y] - F.toPowerSeries.subst ![x, y] - e).order := by
  convert F.le_order_subst_update_add_sub hx hy 0 hn he using 5
  funext j
  fin_cases j <;> simp

/-- Perturbing the second argument of `F` by a series `e` of order at least `n ≥ 1` adds `e` to
`F(x, y)`, up to terms of degree greater than `n`. -/
theorem le_order_subst_add_right_sub (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
    {n : ℕ} (hn : n ≠ 0) (he : n ≤ e.order) :
    ((n + 1 : ℕ) : ℕ∞) ≤
      (F.toPowerSeries.subst ![x, y + e] - F.toPowerSeries.subst ![x, y] - e).order := by
  convert F.le_order_subst_update_add_sub hx hy 1 hn he using 5
  funext j
  fin_cases j <;> simp

end Perturbation

/-- If two formal group laws `F` and `G` agree below degree `M`, and pairs of series `(a₁, a₂)` and
`(b₁, b₂)` with zero constant coefficient agree below degree `M`, then `F(a₁, a₂)` and `G(b₁, b₂)`
agree below degree `M`. -/
theorem le_order_subst_pair_sub {F G : FormalGroup A} {M : ℕ}
    (hFG : (M : ℕ∞) ≤ (F.toPowerSeries - G.toPowerSeries).order)
    {σ : Type*} {a₁ a₂ b₁ b₂ : MvPowerSeries σ A}
    (ha₁ : constantCoeff a₁ = 0) (ha₂ : constantCoeff a₂ = 0)
    (hb₁ : constantCoeff b₁ = 0) (hb₂ : constantCoeff b₂ = 0)
    (h₁ : (M : ℕ∞) ≤ (a₁ - b₁).order) (h₂ : (M : ℕ∞) ≤ (a₂ - b₂).order) :
    (M : ℕ∞) ≤ (F.toPowerSeries.subst ![a₁, a₂] - G.toPowerSeries.subst ![b₁, b₂]).order := by
  have ha' : ∀ i : Fin 2, constantCoeff (![a₁, a₂] i) = 0 := Fin.forall_fin_two.mpr ⟨ha₁, ha₂⟩
  have hb' : ∀ i : Fin 2, constantCoeff (![b₁, b₂] i) = 0 := Fin.forall_fin_two.mpr ⟨hb₁, hb₂⟩
  have ha : HasSubst ![a₁, a₂] := hasSubst_of_constantCoeff_zero ha'
  have hb : HasSubst ![b₁, b₂] := hasSubst_of_constantCoeff_zero hb'
  have hsplit : F.toPowerSeries.subst ![a₁, a₂] - G.toPowerSeries.subst ![b₁, b₂] =
      (F.toPowerSeries - G.toPowerSeries).subst ![a₁, a₂] +
        (G.toPowerSeries.subst ![a₁, a₂] - G.toPowerSeries.subst ![b₁, b₂]) := by
    rw [subst_sub ha]
    ring
  rw [hsplit]
  refine le_order_add ?_ ?_
  · have h1 : (1 : ℕ∞) ≤ ⨅ i : Fin 2, (![a₁, a₂] i).order :=
      le_iInf fun i ↦ one_le_order_iff_constCoeff_eq_zero.mpr (ha' i)
    calc (M : ℕ∞) ≤ (F.toPowerSeries - G.toPowerSeries).order := hFG
      _ = 1 * (F.toPowerSeries - G.toPowerSeries).order := (one_mul _).symm
      _ ≤ (⨅ i : Fin 2, (![a₁, a₂] i).order) * (F.toPowerSeries - G.toPowerSeries).order :=
        mul_le_mul_left h1 _
      _ ≤ ((F.toPowerSeries - G.toPowerSeries).subst ![a₁, a₂]).order :=
        le_order_subst ha _
  · simpa only [Nat.add_sub_cancel] using MvPowerSeries.le_order_subst_sub_subst
      (H := G.toPowerSeries) (k := 1) (one_le_order_iff_constCoeff_eq_zero.mpr G.zero_constantCoeff)
      ha hb ha' hb' (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩)

/-- A formal group law has the form `F(X, Y) = Y + X G(X, Y)` with `G(0, 0) = 1`, since
`F(0, Y) = Y` and the coefficient of `X` is `1`. -/
theorem exists_eq_X_one_add_X_zero_mul (F : FormalGroup A) :
    ∃ G : MvPowerSeries (Fin 2) A, constantCoeff G = 1 ∧ F.toPowerSeries = X 1 + X 0 * G := by
  classical
  obtain ⟨G, hG⟩ : X 0 ∣ F.toPowerSeries - X 1 := by
    refine X_dvd_iff.mpr fun m hm ↦ ?_
    have hm' : m = single 1 (m 1) := by
      ext i
      fin_cases i <;> simp [hm]
    rw [hm', map_sub, FormalGroup.coeff_single_one, coeff_X]
    by_cases h : m 1 = 1 <;> simp [h, Finsupp.single_eq_single_iff]
  refine ⟨G, ?_, by rw [← hG, add_sub_cancel]⟩
  have h := congrArg (coeff (single 0 1)) hG
  rw [X_def 0, coeff_monomial_mul] at h
  simp [FormalGroup.coeff_single_zero, coeff_X, Finsupp.single_eq_single_iff] at h
  exact h.symm

/-- A formal group law has the form `F(X, Y) = X + Y + X Y G(X, Y)`, since `F(X, 0) = X` and
`F(0, Y) = Y`. -/
theorem exists_eq_X_zero_add_X_one_add_mul (F : FormalGroup A) :
    ∃ G : MvPowerSeries (Fin 2) A, F.toPowerSeries = X 0 + X 1 + X 0 * X 1 * G := by
  classical
  obtain ⟨G, -, hG⟩ := F.exists_eq_X_one_add_X_zero_mul
  obtain ⟨H, hH⟩ : X 1 ∣ G - 1 := by
    refine X_dvd_iff.mpr fun m hm ↦ ?_
    have hm' : m = single 0 (m 0) := by
      ext i
      fin_cases i <;> simp [hm]
    have hne : single (0 : Fin 2) (1 + m 0) ≠ single 1 1 := fun h ↦ by
      simpa using DFunLike.congr_fun h 1
    -- The coefficient of `X ^ m` in `G` is that of `X ^ (m + 1)` in `F(X, Y) = Y + X G(X, Y)`.
    have h : coeff (single 0 1 + m) F.toPowerSeries = coeff m G := by
      have hX : coeff (single 0 1 + m) (X 1 : MvPowerSeries (Fin 2) A) = 0 := by
        rw [hm', ← Finsupp.single_add, coeff_X, ite_eq_right hne]
      rw [hG, map_add, hX, X_def 0, coeff_add_monomial_mul]
      simp
    rw [map_sub, sub_eq_zero, ← h, hm', ← Finsupp.single_add, FormalGroup.coeff_single_zero,
      coeff_one]
    -- Both coefficients are `1` for `m = 0`, and `0` otherwise.
    simp only [Finsupp.single_eq_zero, Nat.add_eq_left]
  exact ⟨H, by rw [hG, eq_add_of_sub_eq hH]; ring⟩

/-- Substituting series `x, y` without constant term into a formal group law, `F(x, y) - y` is the
product of `x` with a series of constant coefficient `1`. -/
theorem exists_subst_sub_eq_mul (F : FormalGroup A) {σ : Type*} {x y : MvPowerSeries σ A}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    ∃ u : MvPowerSeries σ A, constantCoeff u = 1 ∧ F.toPowerSeries.subst ![x, y] - y = x * u := by
  obtain ⟨G, hG₀, hG⟩ := F.exists_eq_X_one_add_X_zero_mul
  have hxy : ∀ i : Fin 2, constantCoeff (![x, y] i) = 0 := Fin.forall_fin_two.mpr ⟨hx, hy⟩
  have ha : HasSubst ![x, y] := hasSubst_of_constantCoeff_zero hxy
  refine ⟨G.subst ![x, y], ?_, ?_⟩
  · have h₀ := constantCoeff_subst_eq_zero ha hxy (f := G - 1) (by simp [hG₀])
    have h₁ : subst ![x, y] (1 : MvPowerSeries (Fin 2) A) = 1 := by
      rw [← substAlgHom_apply ha, map_one]
    rw [subst_sub ha, h₁, map_sub, map_one, sub_eq_zero] at h₀
    exact h₀
  · rw [hG, subst_add ha, subst_mul ha, subst_X ha, subst_X ha]
    simp
end FormalGroup
