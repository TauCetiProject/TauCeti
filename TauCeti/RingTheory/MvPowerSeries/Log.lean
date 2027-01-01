/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import TauCeti.RingTheory.Derivation.LogDeriv
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.MvPowerSeries.Units
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal logarithms of multivariate power series

For a power series `f` in any set of variables with constant coefficient `1`, over a commutative
`ℚ`-algebra, this file studies the formal logarithm

`log f = (f - 1) - (f - 1)² / 2 + (f - 1)³ / 3 - ⋯`.

It is the several-variable version of Mathlib's `PowerSeries.logOf`. Together with substitution into
the exponential series it gives inverse bijections between the series with constant coefficient `1`
and the series without constant term, and it turns products into sums.

## Main definitions

* `MvPowerSeries.logOf f`: the formal logarithm of `f`.

## Main results

* `MvPowerSeries.subst_exp_logOf`, `MvPowerSeries.logOf_subst_exp`: `exp (log f) = f` and
  `log (exp g) = g`.
* `MvPowerSeries.logOf_mul`, `MvPowerSeries.logOf_prod`, `MvPowerSeries.logOf_pow`: the logarithm
  turns products into sums and powers into multiples.
* `MvPowerSeries.logOf_val_inv`: `log (u⁻¹) = -log u`.
* `MvPowerSeries.pderiv_logOf_mul`, `MvPowerSeries.logDeriv_smul_pderiv_ofMul`: the partial
  derivatives of the logarithm, as `∂ᵢ (log f) * f = ∂ᵢ f` and as logarithmic derivatives of units.
* `MvPowerSeries.map_logOf`, `MvPowerSeries.logOf_subst`, `MvPowerSeries.logOf_expand`,
  `MvPowerSeries.logOf_rescale`: the logarithm commutes with coefficient homomorphisms and with
  substitutions.
* `MvPowerSeries.coeff_logOf_one_sub`: the coefficients of `log (1 - g)`, for `g` with constant
  coefficient `0`, and `MvPowerSeries.coeff_logOf_one_sub_monomial`: those of `log (1 - c t ^ k)`.
* `MvPowerSeries.coeff_logOf_eq_coeff`: `f` and `log f` have the same coefficient at `t ^ n` if no
  `t ^ k` with `0 < k < n` occurs in `f`.
-/

public section

namespace MvPowerSeries

variable {σ τ A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

/-- The formal logarithm `(f - 1) - (f - 1)² / 2 + (f - 1)³ / 3 - ⋯` of a multivariate power
series `f`. It is meaningful when `f` has constant coefficient `1`. -/
noncomputable def logOf (f : MvPowerSeries σ A) : MvPowerSeries σ A :=
  (PowerSeries.log A).subst (f - 1)

theorem logOf_def (f : MvPowerSeries σ A) : logOf f = (PowerSeries.log A).subst (f - 1) :=
  (rfl)

@[simp]
theorem constantCoeff_logOf {f : MvPowerSeries σ A} (hf : constantCoeff f = 1) :
    constantCoeff (logOf f) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (by simp [hf]) _ PowerSeries.constantCoeff_log

/-- The formal exponential undoes the formal logarithm. -/
@[simp]
theorem subst_exp_logOf {f : MvPowerSeries σ A} (hf : constantCoeff f = 1) :
    (PowerSeries.exp A).subst (logOf f) = f := by
  have h : PowerSeries.HasSubst (f - 1) := .of_constantCoeff_zero (by simp [hf])
  rw [logOf, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log h,
    PowerSeries.subst_exp_log, PowerSeries.subst_add h, PowerSeries.subst_X h,
    PowerSeries.subst_one, add_sub_cancel]

/-- The formal logarithm undoes the formal exponential. -/
@[simp]
theorem logOf_subst_exp {g : MvPowerSeries σ A} (hg : constantCoeff g = 0) :
    logOf ((PowerSeries.exp A).subst g) = g := by
  have h : PowerSeries.HasSubst g := .of_constantCoeff_zero hg
  rw [logOf, ← PowerSeries.subst_one (R := A) (a := g), ← PowerSeries.subst_sub h,
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one h,
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X h]

/-- The formal logarithm is injective on power series with constant coefficient `1`. -/
theorem logOf_inj {f g : MvPowerSeries σ A} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) : logOf f = logOf g ↔ f = g :=
  ⟨fun h ↦ by rw [← subst_exp_logOf hf, h, subst_exp_logOf hg], congrArg logOf⟩

/-- The formal logarithm turns products into sums. -/
theorem logOf_mul {f g : MvPowerSeries σ A} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) : logOf (f * g) = logOf f + logOf g := by
  have hf' := constantCoeff_logOf hf
  have hg' := constantCoeff_logOf hg
  rw [← logOf_subst_exp (g := logOf f + logOf g) (by simp [hf', hg']),
    PowerSeries.subst_exp_add (.of_constantCoeff_zero hf') (.of_constantCoeff_zero hg'),
    subst_exp_logOf hf, subst_exp_logOf hg]

@[simp]
theorem logOf_one : logOf (1 : MvPowerSeries σ A) = 0 := by
  simpa using logOf_mul (σ := σ) (A := A) (map_one _) (map_one _)

/-- The formal logarithm turns finite products into sums. -/
theorem logOf_prod {ι : Type*} {s : Finset ι} {f : ι → MvPowerSeries σ A}
    (hf : ∀ i ∈ s, constantCoeff (f i) = 1) : logOf (∏ i ∈ s, f i) = ∑ i ∈ s, logOf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, constantCoeff (f i) = 1 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, logOf_mul (hf a (Finset.mem_insert_self a s))
      (by rw [map_prod]; exact Finset.prod_eq_one hs), ih hs]

/-- The formal logarithm turns powers into multiples. -/
theorem logOf_pow {f : MvPowerSeries σ A} (hf : constantCoeff f = 1) (n : ℕ) :
    logOf (f ^ n) = n • logOf f := by
  simpa using logOf_prod (s := Finset.range n) (f := fun _ ↦ f) fun _ _ ↦ hf

/-- The formal logarithm of the inverse of a unit `u` with constant coefficient `1` is `-log u`. -/
theorem logOf_val_inv {u : (MvPowerSeries σ A)ˣ}
    (hu : constantCoeff (u : MvPowerSeries σ A) = 1) :
    logOf ((u⁻¹ : (MvPowerSeries σ A)ˣ) : MvPowerSeries σ A) = -logOf (u : MvPowerSeries σ A) := by
  rw [eq_neg_iff_add_eq_zero, ← logOf_mul (constantCoeff_val_inv_eq_one hu) hu, Units.inv_mul,
    logOf_one]

/-! ### Derivatives -/

/-- The formal logarithm of a power series `f` with constant coefficient `1` satisfies
`∂ᵢ (log f) * f = ∂ᵢ f`. -/
theorem pderiv_logOf_mul {f : MvPowerSeries σ A} (hf : constantCoeff f = 1) (i : σ) :
    pderiv i (logOf f) * f = pderiv i f := by
  have h : PowerSeries.HasSubst (f - 1) := .of_constantCoeff_zero (by simp [hf])
  have hlog := congrArg (PowerSeries.subst (f - 1))
    (PowerSeries.derivative_log_mul_one_add_X (A := A))
  rw [PowerSeries.subst_mul h, PowerSeries.subst_add h, PowerSeries.subst_X h,
    PowerSeries.subst_one, add_sub_cancel] at hlog
  rw [logOf, PowerSeries.pderiv_subst h, map_sub, Derivation.map_one_eq_zero, sub_zero,
    mul_right_comm, hlog, one_mul]

/-- For the derivation `a ∂ᵢ`, the logarithmic derivative of a unit `u` with constant coefficient
`1` is `a ∂ᵢ (log u)`. -/
theorem logDeriv_smul_pderiv_ofMul (a : MvPowerSeries σ A) {u : (MvPowerSeries σ A)ˣ}
    (hu : constantCoeff (u : MvPowerSeries σ A) = 1) (i : σ) :
    (a • pderiv i).logDeriv (.ofMul u) = a * pderiv i (logOf (u : MvPowerSeries σ A)) := by
  rw [Derivation.logDeriv_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    ← pderiv_logOf_mul hu i, mul_left_comm, mul_comm _ (u : MvPowerSeries σ A),
    Units.inv_mul_cancel_left]

/-! ### Naturality -/

/-- The formal logarithm commutes with coefficient homomorphisms. -/
theorem map_logOf (φ : A →+* B) {f : MvPowerSeries σ A} (hf : constantCoeff f = 1) :
    map φ (logOf f) = logOf (map φ f) := by
  rw [logOf, logOf, PowerSeries.map_subst (.of_constantCoeff_zero (by simp [hf])),
    PowerSeries.map_log, map_sub, map_one]

/-- The formal logarithm commutes with substitutions of the variables. -/
theorem logOf_subst {a : σ → MvPowerSeries τ A} (ha : HasSubst a) {f : MvPowerSeries σ A}
    (hf : constantCoeff f = 1) : logOf (f.subst a) = (logOf f).subst a := by
  rw [logOf, logOf, subst_powerSeriesSubst ha (.of_constantCoeff_zero (by simp [hf])),
    ← coe_substAlgHom ha, map_sub, map_one]

/-- The formal logarithm commutes with `t i ↦ t i ^ p`. -/
theorem logOf_expand (p : ℕ) (hp : p ≠ 0) {f : MvPowerSeries σ A} (hf : constantCoeff f = 1) :
    logOf (expand p hp f) = expand p hp (logOf f) := by
  simpa only [expand, substAlgHom_apply] using logOf_subst (HasSubst.X_pow hp) hf

/-- The formal logarithm commutes with rescaling the variables. -/
theorem logOf_rescale (c : σ → A) {f : MvPowerSeries σ A} (hf : constantCoeff f = 1) :
    logOf (rescale c f) = rescale c (logOf f) := by
  simpa only [rescale_eq_subst] using logOf_subst (HasSubst.smul_X c) hf

/-! ### Coefficients -/

/-- If `g` has constant coefficient `0`, the logarithm of `1 - g` is `-∑ g ^ r / r`. The terms with
`r > |n|` do not contribute to the coefficient of `t ^ n`. -/
theorem coeff_logOf_one_sub {g : MvPowerSeries σ A} (hg : constantCoeff g = 0) (n : σ →₀ ℕ) :
    coeff n (logOf (1 - g)) =
      -∑ r ∈ Finset.range (n.degree + 1), (r : ℚ)⁻¹ • coeff n (g ^ r) := by
  rw [logOf, sub_sub_cancel_left, PowerSeries.coeff_subst_eq_sum_range_degree (by simp [hg]),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  -- The signs of `(-1) ^ (r + 1) / r` and of `(-g) ^ r` multiply to `-1`.
  have hs : (-1 : ℚ) ^ (r + 1) / r * (-1) ^ r = -(r : ℚ)⁻¹ := by
    rw [div_mul_eq_mul_div, ← pow_add, Odd.neg_one_pow ⟨r, by ring⟩, neg_div, one_div]
  rw [PowerSeries.coeff_log, ite_eq_right hr, algebraMap_smul, ← neg_one_smul ℚ g, smul_pow,
    LinearMap.map_smul_of_tower, smul_smul, hs, neg_smul]

/-- The logarithm of `1 - c t ^ k` is `-∑ c ^ r t ^ (r k) / r`. The terms with `r > |n|` do not
contribute to the coefficient of `t ^ n`. -/
theorem coeff_logOf_one_sub_monomial {k : σ →₀ ℕ} (hk : k ≠ 0) (c : A) (n : σ →₀ ℕ) :
    coeff n (logOf (1 - monomial k c)) =
      -∑ r ∈ Finset.range (n.degree + 1), (r : ℚ)⁻¹ • coeff n (monomial (r • k) (c ^ r)) := by
  have hc : constantCoeff (monomial k c) = 0 := by
    simp [← coeff_zero_eq_constantCoeff_apply, -coeff_zero_eq_constantCoeff,
      coeff_monomial_ne hk.symm]
  simp only [coeff_logOf_one_sub hc, monomial_pow]

/-- **Lowest terms of the logarithm.** If no `t ^ k` with `0 < k < n` occurs in `f`, then `f` and
`log f` have the same coefficient at `t ^ n`. -/
theorem coeff_logOf_eq_coeff {f : MvPowerSeries σ A} (hf : constantCoeff f = 1) {n : σ →₀ ℕ}
    (hn : n ≠ 0) (h : ∀ k < n, k ≠ 0 → coeff k f = 0) : coeff n (logOf f) = coeff n f := by
  classical
  have hc : constantCoeff (f - 1) = 0 := by simp [hf]
  have hlt (k : σ →₀ ℕ) (hk : k < n) : coeff k (f - 1) = 0 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · rwa [coeff_zero_eq_constantCoeff_apply]
    · rw [map_sub, h k hk hk0, coeff_one, ite_eq_right hk0, sub_zero]
  have hpow (r : ℕ) : coeff n ((f - 1) ^ (r + 2)) = 0 := by
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    obtain rfl := Finset.mem_antidiagonal.1 hp
    rcases eq_or_ne p.2 0 with h0 | h0
    · rw [h0, coeff_zero_eq_constantCoeff_apply, map_pow, hc, zero_pow r.succ_ne_zero, mul_zero]
    · rw [hlt _ (lt_add_of_pos_right _ (pos_iff_ne_zero.2 h0)), zero_mul]
  rw [logOf, PowerSeries.coeff_subst_eq_sum_range_degree hc, Finset.sum_eq_single 1]
  · simp [coeff_one, hn]
  · rintro (_ | _ | r) _ hr
    · simp
    · exact absurd rfl hr
    · rw [hpow, smul_zero]
  · exact fun h1 ↦ absurd (Finset.mem_range.2 (Nat.succ_lt_succ (Nat.pos_of_ne_zero
      (mt (Finsupp.degree_eq_zero_iff n).1 hn)))) h1

end MvPowerSeries
