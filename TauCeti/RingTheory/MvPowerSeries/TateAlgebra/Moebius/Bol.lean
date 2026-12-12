/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Derivative
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Moebius.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.Bol

/-!
# Bol's identity on the unit polydisc

Write `D` for the partial derivative in one coordinate `Xᵢ`. Suppose a bounded substitution
`w` into the unit polydisc has `wᵢ = (a Xᵢ + b) / (c Xᵢ + d)` and `D wⱼ = 0` for `j ≠ i`.
Putting `L = c Xᵢ + d` and `Δ = ad - bc`, Bol's identity reads

`D^(n+1) (L^n f(w)) = Δ^(n+1) L^(-n-2) (D^(n+1) f)(w)`.

The polynomial identity `Derivation.iterate_apply_pow_mul_aeval` extends by continuity
to restricted series, even when the substitution moves the origin. All identities take
place in the Tate algebra over a complete ultrametric normed commutative ring. They
require neither division by factorials nor evaluation at field-valued points.

The chain rule makes the derivative multiplier into a cocycle. Thus
`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.thetaTarget` defines the target slash action,
and `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.iterate_restrictedPDeriv_slash`
intertwines the two actions even in the presence of a residual factor killed by `D`.

## References

* K. Buzzard, *On p-adic families of automorphic forms*, §7, for the theta operator.
* G. Bol, *Invarianten linearer Differentialgleichungen*, Abh. Math. Sem. Univ. Hamburg 16
  (1949), 1–28.
-/

public section

open MvPowerSeries MulOpposite

namespace TauCeti.MvPowerSeries

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] {k : ℕ}
  {i j : Fin k} {g : Matrix (Fin 2) (Fin 2) R}

@[simp]
theorem restrictedPDeriv_moebiusNum_self (i : Fin k) (g : Matrix (Fin 2) (Fin 2) R) :
    restrictedPDeriv i (moebiusNum i g) = algebraMap R _ (g 0 0) := by
  simp [moebiusNum_def, Algebra.smul_def, Derivation.leibniz]

@[simp]
theorem restrictedPDeriv_moebiusDenom_self (i : Fin k) (g : Matrix (Fin 2) (Fin 2) R) :
    restrictedPDeriv i (moebiusDenom i g) = algebraMap R _ (g 1 0) := by
  simp [moebiusDenom_def, Algebra.smul_def, Derivation.leibniz]

@[simp]
theorem restrictedPDeriv_moebiusNum_of_ne (h : j ≠ i) :
    restrictedPDeriv i (moebiusNum j g) = 0 := by
  simp [moebiusNum_def, restrictedPDeriv_X_of_ne h]

@[simp]
theorem restrictedPDeriv_moebiusDenom_of_ne (h : j ≠ i) :
    restrictedPDeriv i (moebiusDenom j g) = 0 := by
  simp [moebiusDenom_def, restrictedPDeriv_X_of_ne h]

@[simp]
theorem restrictedPDeriv_moebius_of_ne (h : j ≠ i) :
    restrictedPDeriv i (moebius j g) = 0 := by
  simp [moebius_def, Derivation.leibniz, Derivation.leibniz_ringInverse, h]

private theorem wronskian_moebius (i : Fin k) (g : Matrix (Fin 2) (Fin 2) R) :
    restrictedPDeriv i (moebiusNum i g) * moebiusDenom i g -
        moebiusNum i g * restrictedPDeriv i (moebiusDenom i g) =
      algebraMap R _ g.det := by
  rw [restrictedPDeriv_moebiusNum_self, restrictedPDeriv_moebiusDenom_self]
  simp only [moebiusNum_def, moebiusDenom_def, Algebra.smul_def, Matrix.det_fin_two,
    map_sub, map_mul]
  ring

/-- The derivative of the Möbius coordinate is `det(g) / (c Xᵢ + d)²`. -/
@[simp]
theorem restrictedPDeriv_moebius_self (i : Fin k) (g : Matrix (Fin 2) (Fin 2) R) :
    restrictedPDeriv i (moebius i g) =
      algebraMap R _ g.det * Ring.inverse (moebiusDenom i g) ^ 2 := by
  by_cases hu : IsUnit (moebiusDenom i g)
  case neg => simp [moebius_def, Ring.inverse_non_unit _ hu]
  rw [moebius_def, Derivation.leibniz, Derivation.leibniz_ringInverse, ← wronskian_moebius i g]
  simp only [smul_eq_mul]
  linear_combination -(Ring.inverse (moebiusDenom i g) * restrictedPDeriv i (moebiusNum i g)) *
    Ring.mul_inverse_cancel _ hu

variable [CompleteSpace R]

section Substitution

variable {w : Fin k → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)}
  {hw : ∀ j, ‖w j‖ ≤ 1}

omit [CompleteSpace R] in
private theorem bol_X_pow (i : Fin k) (g : Matrix (Fin 2) (Fin 2) R) (n m : ℕ) :
    (restrictedPDeriv i)^[n + 1] (moebiusDenom i g ^ n * moebius i g ^ m) =
      algebraMap R _ g.det ^ (n + 1) * Ring.inverse (moebiusDenom i g) ^ (n + 2) *
        ((m.descFactorial (n + 1) : ℕ) * moebius i g ^ (m - (n + 1))) := by
  by_cases hu : IsUnit (moebiusDenom i g)
  case neg =>
    have hL : (restrictedPDeriv i)^[n + 1] (moebiusDenom i g ^ n) = 0 := by
      rw [Derivation.iterate_apply_pow_of_apply_apply_eq_zero _ (by simp),
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self n)]
      simp
    cases m <;> simp [moebius_def, Ring.inverse_non_unit _ hu, hL, iterate_map_zero]
  have h := (restrictedPDeriv i).iterate_apply_pow_mul_aeval
    (N := moebiusNum i g) (by simp) (by simp) (Ring.mul_inverse_cancel _ hu)
    n (Polynomial.X ^ m : Polynomial R)
  rw [wronskian_moebius, Polynomial.iterate_derivative_X_pow_eq_C_mul] at h
  simpa only [moebius_def, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    map_natCast] using h

private theorem bol_mul_X_pow (hi : w i = moebius i g)
    (h : ∀ j, j ≠ i → restrictedPDeriv i (w j) = 0)
    {p : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)} (hp : restrictedPDeriv i p = 0)
    (n m : ℕ) :
    let Xᵢ := (⟨X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩ :
      IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ))
    (restrictedPDeriv i)^[n + 1]
        (moebiusDenom i g ^ n * restrictedAnalyticSubst w hw (p * Xᵢ ^ m)) =
      algebraMap R _ g.det ^ (n + 1) * Ring.inverse (moebiusDenom i g) ^ (n + 2) *
        restrictedAnalyticSubst w hw ((restrictedPDeriv i)^[n + 1] (p * Xᵢ ^ m)) := by
  have hp' : restrictedPDeriv i (restrictedAnalyticSubst w hw p) = 0 := by
    rw [restrictedPDeriv_restrictedAnalyticSubst_of_eq_zero h, hp, map_zero, zero_mul]
  dsimp only
  rw [map_mul, mul_left_comm, Derivation.iterate_apply_mul_of_apply_eq_zero _ hp',
    Derivation.iterate_apply_mul_of_apply_eq_zero _ hp,
    Derivation.iterate_apply_pow_of_apply_eq_one _ (restrictedPDeriv_X_self i)]
  simp only [map_mul, map_pow, map_natCast, restrictedAnalyticSubst_X, hi, bol_X_pow]
  rw [mul_left_comm]

/-- **Analytic Bol identity** in the coordinate `i`. The other coordinates can be arbitrary
bounded substitutions killed by `∂ᵢ`. For a nonunit denominator
the total inverse vanishes and both sides are zero. -/
theorem iterate_restrictedPDeriv_moebiusDenom_pow_mul_restrictedAnalyticSubst
    (hi : w i = moebius i g)
    (h : ∀ j, j ≠ i → restrictedPDeriv i (w j) = 0) (n : ℕ)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (restrictedPDeriv i)^[n + 1] (moebiusDenom i g ^ n * restrictedAnalyticSubst w hw f) =
      algebraMap R _ g.det ^ (n + 1) * Ring.inverse (moebiusDenom i g) ^ (n + 2) *
        restrictedAnalyticSubst w hw ((restrictedPDeriv i)^[n + 1] f) := by
  have hD := (continuous_restrictedPDeriv (R := R) (c := fun _ : Fin k ↦ (1 : ℝ)) i).iterate
    (n + 1)
  have hΦ := continuous_restrictedAnalyticSubst w hw
  refine congrFun (Continuous.ext_on (dense_closure_monomial dense_univ)
    (hD.comp (continuous_const.mul hΦ)) (continuous_const.mul (hΦ.comp hD)) ?_) f
  intro p hp
  dsimp only [Function.comp_apply, Pi.mul_apply]
  -- Both sides are additive, so it suffices to separate the i-th power in a monomial.
  induction hp using AddSubgroup.closure_induction with
  | zero => simp [iterate_map_zero]
  | add _ _ _ _ ha hb => simp only [map_add, mul_add, iterate_map_add, ha, hb]
  | neg _ _ ha => simp only [map_neg, mul_neg, iterate_map_neg, ha]
  | mem _ hm =>
    obtain ⟨⟨t, a⟩, -, rfl⟩ := hm
    dsimp only
    rw [mk_monomial_eq_algebraMap_mul_prod, Finsupp.prod_pow,
      ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i), ← mul_assoc]
    apply bol_mul_X_pow hi h
    rw [Derivation.leibniz, Derivation.leibniz_prod, Finset.sum_eq_zero
      (fun j hj ↦ by simp [Derivation.leibniz_pow, restrictedPDeriv_X_of_ne
        (Finset.ne_of_mem_erase hj)])]
    simp

end Substitution

namespace RestrictedAutomorphyFactor

variable {M : Type*} [Monoid M] (A : RestrictedAutomorphyFactor M R k)
  (i : Fin k)

variable (h : ∀ γ j, j ≠ i → restrictedPDeriv i (A.subst γ j) = 0)

/-- The target weight for the partial theta operator of order `r`. Multiply the factor by
`(∂ᵢ wᵢ)^r`, keeping the substitution fixed. The chain rule gives the cocycle law whenever
`∂ᵢ` kills the other substituted coordinates. -/
noncomputable def thetaTarget (r : ℕ) : RestrictedAutomorphyFactor M R k where
  subst := A.subst
  norm_subst_le := A.norm_subst_le
  subst_one := A.subst_one
  subst_mul := A.subst_mul
  factor γ := A.factor γ * restrictedPDeriv i (A.subst γ i) ^ r
  factor_one := by simp [A.factor_one, A.subst_one]
  factor_mul γ δ := by
    rw [A.factor_mul, A.subst_mul γ δ i,
      restrictedPDeriv_restrictedAnalyticSubst_of_eq_zero (h δ), map_mul, map_pow, mul_pow]
    ring

@[simp]
theorem thetaTarget_subst (r : ℕ) : (A.thetaTarget i h r).subst = A.subst :=
  (rfl)

@[simp]
theorem thetaTarget_factor (r : ℕ) (γ : M) :
    (A.thetaTarget i h r).factor γ = A.factor γ * restrictedPDeriv i (A.subst γ i) ^ r :=
  (rfl)

/-- For a source factor `u L^n` and Möbius substitution in coordinate `i`, the target
has factor `u det(g)^(n+1) L^(-n-2)`. In particular the determinant twist survives even
when the denominator is one. -/
theorem thetaTarget_factor_of_moebius {γ : M} (hi : A.subst γ i = moebius i g)
    {u : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)}
    {n : ℕ} (ha : A.factor γ = u * moebiusDenom i g ^ n) :
    (A.thetaTarget i h (n + 1)).factor γ =
      u * (algebraMap R _ g.det ^ (n + 1) * Ring.inverse (moebiusDenom i g) ^ (n + 2)) := by
  rw [thetaTarget_factor, hi, ha, restrictedPDeriv_moebius_self, mul_pow]
  by_cases hu : IsUnit (moebiusDenom i g)
  · rw [← pow_mul, (by omega : 2 * (n + 1) = n + (n + 2)),
      pow_add (Ring.inverse _) n (n + 2)]
    have hc := congrArg (fun a ↦ a ^ n) (Ring.mul_inverse_cancel _ hu)
    simp only [mul_pow, one_pow] at hc
    linear_combination u * algebraMap R _ g.det ^ (n + 1) *
      Ring.inverse (moebiusDenom i g) ^ (n + 2) * hc
  · simp [Ring.inverse_non_unit _ hu]

/-- A scalar character twist passes unchanged through the shift of weight. -/
@[simp]
theorem thetaTarget_twist (χ : M →* R) (r : ℕ) :
    (A.twist χ).thetaTarget i (by simpa only [twist_subst] using h) r =
      (A.thetaTarget i h r).twist χ := by
  apply RestrictedAutomorphyFactor.ext
  · simp
  · funext γ
    simp

/-- The theta shift does not increase the norm of any automorphy factor, since
the substituted coordinate has derivative of norm at most one on the unit polydisc. -/
theorem norm_thetaTarget_factor_le (r : ℕ) (γ : M) :
    ‖(A.thetaTarget i h r).factor γ‖ ≤ ‖A.factor γ‖ := by
  have hd : ‖restrictedPDeriv i (A.subst γ i)‖ ≤ 1 := by
    exact (norm_restrictedPDeriv_le _ _).trans (by simpa using A.norm_subst_le γ i)
  rw [thetaTarget_factor]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    ((norm_pow_le' _ hr).trans (pow_le_one₀ (norm_nonneg _) hd)))

variable [NormOneClass R]

/-- **Bol's identity for slash actions.** In a coordinate of classical shape `n`, the
`(n+1)`-st partial derivative intertwines the original slash with the slash for the
theta target. The remaining factor `u` may depend on every other coordinate. -/
theorem iterate_restrictedPDeriv_slash {γ : M} (hi : A.subst γ i = moebius i g)
    {u : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)} {n : ℕ}
    (ha : A.factor γ = u * moebiusDenom i g ^ n) (hu : restrictedPDeriv i u = 0)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (restrictedPDeriv i)^[n + 1] (A.slash (op γ) f) =
      (A.thetaTarget i h (n + 1)).slash (op γ) ((restrictedPDeriv i)^[n + 1] f) := by
  rw [slash_apply, ha, mul_assoc, Derivation.iterate_apply_mul_of_apply_eq_zero _ hu,
    iterate_restrictedPDeriv_moebiusDenom_pow_mul_restrictedAnalyticSubst hi (h γ),
    slash_apply, thetaTarget_factor_of_moebius A i h hi ha, mul_assoc u]
  exact congrArg (_ * ·) (congrArg (_ * ·) (restrictedAnalyticSubst_congr
    (congrFun (A.thetaTarget_subst i h _).symm γ) _))

end RestrictedAutomorphyFactor

/-- Bol's identity for the product of the weight-`mⱼ` Möbius actions. Only the weight
in coordinate `i` changes. The other denominator factors remain in the target. -/
theorem iterate_restrictedPDeriv_moebiusAutomorphyFactor_slash [NormOneClass R]
    (m : Fin k → ℕ) (i : Fin k) (γ : Fin k → moebiusSubmonoid R)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (restrictedPDeriv i)^[m i + 1] ((moebiusAutomorphyFactor R m).slash (op γ) f) =
      ((moebiusAutomorphyFactor R m).thetaTarget i (fun _ _ hj ↦ by simp [hj])
        (m i + 1)).slash (op γ) ((restrictedPDeriv i)^[m i + 1] f) := by
  refine RestrictedAutomorphyFactor.iterate_restrictedPDeriv_slash _ _ _
    (moebiusAutomorphyFactor_subst m γ i) (u := ∏ j ∈ Finset.univ.erase i,
      moebiusDenom j (γ j : Matrix (Fin 2) (Fin 2) R) ^ m j) ?_ ?_ f
  · rw [moebiusAutomorphyFactor_factor, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  · rw [Derivation.leibniz_prod]
    exact Finset.sum_eq_zero fun j hj ↦ by simp [Derivation.leibniz_pow, Finset.ne_of_mem_erase hj]

end TauCeti.MvPowerSeries
