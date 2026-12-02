/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.AddInv
public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
-- Proof-only: splitting a power series into its truncation and its tail.
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.FormalGroup.Basic
import TauCeti.RingTheory.PowerSeries.OneAddXPow
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Multiplication by `n` on a formal group law

Let `F(X, Y)` be a one-dimensional formal group law over a commutative ring `R`. Multiplication by
`n` on `F` is the power series `[n]_F(T)` with `[0]_F(T) = 0` and `[n + 1]_F(T) = F([n]_F(T), T)`:
it is `n` times the tautological point `T` in Mathlib's monoid `F.Point Unit` of power-series
points of `F`.

When `F` is commutative, `[n]_F` multiplies the invariant differential `ω = P(T) dT` by `n`, by
the chain rule and the invariance of `ω` in both variables
(`FormalGroup.subst_invariantDifferential_mul_pderiv` and
`FormalGroup.subst_invariantDifferential_mul_pderiv_one`):

  `P([n]_F(T)) · [n]_F'(T) = n · P(T)`.

Since `P` has constant coefficient `1`, `P([n]_F(T))` is a unit, so the derivative of `[n]_F` is
divisible by `n`. Reading this coefficientwise, `n` divides the coefficient of `Tᵏ` in `[n]_F`
for every `k` coprime to `n`. For a prime `p` this gives the shape of `[p]_F` that controls
`p`-torsion in formal groups:

  `[p]_F(T) = p T u(T) + Tᵖ h(T)` with `u(0) = 1`

(Silverman IV.4.4 records the stronger `[p]_F(T) = p f(T) + g(Tᵖ)`). At a nonzero point `t` of a
complete local domain, the first term can only cancel the second if `p` is divisible by
`t ^ (p - 1)`; this is how `p`-torsion in the points of a formal group is bounded (Silverman
IV.6.1).

The same identity, read in degree `p - 1`, determines the coefficient of `Tᵖ` in `[p]_F` modulo
`p` when `p` is not a zero divisor. Write `P(T) = ∑ₙ pₙ Tⁿ`. The terms of `[p]_F` and of its
derivative below degree `p` are multiples of `p`, so `P([p]_F(T)) ≡ 1` modulo `p` and `Tᵖ`, and
the coefficient of `Tᵖ⁻¹` gives `p · [Tᵖ] [p]_F ≡ p · pₚ₋₁` modulo `p²`. Cancelling `p`, the
coefficient of `Tᵖ` in `[p]_F` is `pₚ₋₁` modulo `p`. In characteristic `p` that coefficient
decides whether the height is one, so for the reduction of a formal group law defined over a ring
without `p`-torsion, such as the formal group of a Weierstrass curve, the height-one locus is read
off the invariant differential.

## Main definitions

* `FormalGroup.nsmulSeries`: the multiplication-by-`n` series `[n]_F(T)`.
* `FormalGroup.nsmulHom`: multiplication by `n` as an endomorphism of a commutative formal group.

## Main results

* `FormalGroup.nsmulSeries_succ`: `[n + 1]_F(T) = F([n]_F(T), T)`.
* `FormalGroup.coeff_nsmulSeries_succ_of_eq_addInvX_add_X_pow_mul`: if `[n](T)` agrees
  with the inverse below degree `k`, adding `T` retains the coefficient of their difference
  in degree `k`.
* `FormalGroup.nsmulSeries_add`: `[m + n]_F(T) = F([m]_F(T), [n]_F(T))`.
* `FormalGroup.nsmulSeries_mul`: `[m n]_F(T) = [m]_F([n]_F(T))`.
* `FormalGroup.subst_nsmulSeries`: `[n]_F(x) = n • x` for every power-series point `x` of `F`.
* `FormalGroup.subst_toPowerSeries_nsmulSeries`: for commutative `F`, `[n]_F` is an endomorphism,
  `[n]_F(F(X, Y)) = F([n]_F(X), [n]_F(Y))`.
* `FormalGroup.nsmulSeries_𝔾ₐ` and `FormalGroup.nsmulSeries_𝔾ₘ`: `[n](T) = n T` on the additive
  formal group law and `[n](T) = (1 + T) ^ n - 1` on the multiplicative one.
* `FormalGroup.nsmulSeries_𝔾ₘ_charP`, `FormalGroup.nsmulSeries_𝔾ₘ_charP_ne_zero`, and
  `FormalGroup.coeff_one_nsmulSeries_charP`: in characteristic `p`, multiplication
  by `p` on the multiplicative formal group is the nonzero series `T ^ p` with zero linear term.
* `FormalGroup.nsmulSeries_𝔾ₐ_eq_zero`: `[n](T) = 0` on the additive formal group law when
  `n = 0` in `R`.
* `FormalGroup.subst_nsmulSeries_invariantDifferential_mul_derivative`:
  `P([n]_F(T)) · [n]_F'(T) = n · P(T)`.
* `FormalGroup.coeff_one_nsmulSeries`: `[n]_F(T) = n T + ⋯`.
* `FormalGroup.natCast_eq_zero_of_nsmulSeries_eq_zero`: if `[n]_F = 0` then `n = 0` in `R`.
* `FormalGroup.natCast_eq_zero_of_two_le_order_nsmulSeries`: if `[n]_F` has order at least two
  then `n = 0` in `R`.
* `FormalGroup.natCast_dvd_derivative_nsmulSeries`: `n` divides the derivative of `[n]_F`.
* `FormalGroup.natCast_dvd_coeff_nsmulSeries`: `n` divides the coefficient of `Tᵏ` in `[n]_F`
  for `k` coprime to `n`.
* `FormalGroup.exists_nsmulSeries_eq_of_prime`: `[p]_F(T) = p T u(T) + Tᵖ h(T)` with `u(0) = 1`.
* `FormalGroup.natCast_dvd_coeff_nsmulSeries_sub_coeff_invariantDifferential`: if `p` is not a zero
  divisor, the coefficient of `Tᵖ` in `[p]_F` is congruent modulo `p` to the coefficient of `Tᵖ⁻¹`
  in the invariant differential.
* `FormalGroup.le_order_nsmulSeries_sub`: if two formal group laws agree below degree `M`, then
  their multiplication-by-`m` series agree below degree `M`.
* `TauCeti.FormalGroupHom.subst_nsmulSeries`: a homomorphism `f` from `F` to `G` commutes with
  multiplication by `n`, `f([n]_F(T)) = [n]_G(f(T))`.
* `TauCeti.FormalGroupHom.coeff_nsmulSeries_mul_coeff_one_pow_of_le_order`: if `f = u T + ⋯` and
  `[n]_F`, `[n]_G` both have order at least `q`, their coefficients `a`, `b` of `T ^ q` satisfy
  `b u ^ q = u a`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IV.2, IV.4 and IV.6.
-/

public section

open MvPowerSeries

namespace FormalGroup

variable {R : Type*} [CommRing R] (F : FormalGroup R)

/-- **Multiplication by `n`** on a formal group law `F`: the power series `[n]_F(T)`, which is `n`
times the tautological point `T` in the monoid `F.Point Unit` of power-series points of `F`. -/
noncomputable def nsmulSeries (n : ℕ) : PowerSeries R :=
  (n • F.tautologicalPoint).val

@[simp]
theorem nsmulSeries_zero : F.nsmulSeries 0 = 0 := by
  rw [nsmulSeries, zero_nsmul, zero_apply]

/-- `[n + 1]_F(T) = F([n]_F(T), T)`. -/
theorem nsmulSeries_succ (n : ℕ) :
    F.nsmulSeries (n + 1) = subst ![F.nsmulSeries n, PowerSeries.X] F.toPowerSeries := by
  rw [nsmulSeries, nsmulSeries, succ_nsmul, add_apply, val_tautologicalPoint]

/-- `[m + n]_F(T) = F([m]_F(T), [n]_F(T))`. -/
theorem nsmulSeries_add (m n : ℕ) :
    F.nsmulSeries (m + n) = subst ![F.nsmulSeries m, F.nsmulSeries n] F.toPowerSeries := by
  rw [nsmulSeries, add_nsmul, add_apply]
  rfl

@[simp]
theorem nsmulSeries_one : F.nsmulSeries 1 = PowerSeries.X := by
  rw [nsmulSeries_succ, nsmulSeries_zero, F.zero_add PowerSeries.HasSubst.X']

/-- `[n]_F(T)` has no constant term. -/
@[simp]
theorem constantCoeff_nsmulSeries (n : ℕ) :
    PowerSeries.constantCoeff (F.nsmulSeries n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : ∀ s, constantCoeff ((![F.nsmulSeries n, PowerSeries.X] :
        Fin 2 → PowerSeries R) s) = 0 := fun s ↦ by
      fin_cases s
      · exact ih
      · exact PowerSeries.constantCoeff_X
    rw [nsmulSeries_succ]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ha) ha F.zero_constantCoeff

/-- `[n]_F(T)` and `T` can be substituted into a bivariate power series. -/
theorem hasSubst_nsmulSeries_X (n : ℕ) : HasSubst ![F.nsmulSeries n, PowerSeries.X] :=
  hasSubst_of_constantCoeff_zero fun s ↦ by
    fin_cases s
    · exact F.constantCoeff_nsmulSeries n
    · exact PowerSeries.constantCoeff_X

/-- If `[n]_F(T) = i(T) + Tᵏ s(T)` with `k ≠ 0`, then `[n + 1]_F` vanishes below degree
`k` and has coefficient `s(0)` in degree `k`. No commutativity hypothesis on `F` is needed. -/
theorem coeff_nsmulSeries_succ_of_eq_addInvX_add_X_pow_mul {n k m : ℕ}
    {s : PowerSeries R} (h : F.nsmulSeries n = F.addInvX + PowerSeries.X ^ k * s)
    (hk : k ≠ 0) (hm : m ≤ k) :
    PowerSeries.coeff m (F.nsmulSeries (n + 1)) =
      if m = k then PowerSeries.constantCoeff s else 0 := by
  rw [nsmulSeries_succ, h,
    F.coeff_subst_add_X_pow_mul_X F.constantCoeff_addInvX s hk hm,
    F.subst_addInvX_X_eq_zero, map_zero, _root_.zero_add]

/-- `[m n]_F(T) = [m]_F([n]_F(T))`: multiplication by `m n` is the composite of multiplication by
`m` and by `n`. -/
theorem nsmulSeries_mul (m n : ℕ) :
    F.nsmulSeries (m * n) = PowerSeries.subst (F.nsmulSeries n) (F.nsmulSeries m) := by
  have hn : PowerSeries.HasSubst (F.nsmulSeries n) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (F.constantCoeff_nsmulSeries n)
  induction m with
  | zero => rw [zero_mul, nsmulSeries_zero, ← PowerSeries.coe_substAlgHom hn, map_zero]
  | succ m ih =>
    have ha := F.hasSubst_nsmulSeries_X m
    -- `[m n + n]_F(T) = F([m]_F([n]_F(T)), [n]_F(T))`, and substituting `[n]_F(T)` into
    -- `[m + 1]_F(T) = F([m]_F(T), T)` gives the same
    rw [add_mul, one_mul, nsmulSeries_add, ih, nsmulSeries_succ,
      PowerSeries.subst_def _ (subst _ _), subst_comp_subst_apply ha hn.const]
    congr 1
    funext s
    fin_cases s
    · rfl
    · exact (PowerSeries.subst_X hn).symm

/-- Substituting a power-series point `x` of `F` into `[n]_F(T)` gives `n • x`. -/
theorem subst_nsmulSeries {σ : Type*} (x : F.Point σ) (n : ℕ) :
    PowerSeries.subst x.val (F.nsmulSeries n) = (n • x).val := by
  induction n with
  | zero =>
    rw [nsmulSeries_zero, ← PowerSeries.coe_substAlgHom x.prop, map_zero, zero_nsmul, zero_apply]
  | succ n ih =>
    rw [nsmulSeries_succ, succ_nsmul, add_apply, ← ih, PowerSeries.subst_def _ (subst _ _),
      subst_comp_subst_apply (F.hasSubst_nsmulSeries_X n) x.prop.const]
    congr 1
    funext s
    fin_cases s
    · rfl
    · exact PowerSeries.subst_X x.prop

/-- **Multiplication by `n` is an endomorphism** of a commutative formal group law `F`:
`[n]_F(F(X, Y)) = F([n]_F(X), [n]_F(Y))`. -/
theorem subst_toPowerSeries_nsmulSeries [F.IsComm] (n : ℕ) :
    PowerSeries.subst F.toPowerSeries (F.nsmulSeries n) =
      subst (fun i ↦ (F.nsmulSeries n).toMvPowerSeries i) F.toPowerSeries := by
  -- `F(X, Y)` is the sum of the points `X` and `Y` of `F` with values in `R⟦X, Y⟧`
  let x : F.Point (Fin 2) := ⟨X 0, PowerSeries.HasSubst.X 0⟩
  let y : F.Point (Fin 2) := ⟨X 1, PowerSeries.HasSubst.X 1⟩
  have hxy : (x + y).val = F.toPowerSeries := by
    rw [add_apply]
    trans subst X F.toPowerSeries
    · congr 1
      funext s
      fin_cases s <;> rfl
    · rw [subst_self, id]
  conv_lhs => rw [← hxy]
  rw [F.subst_nsmulSeries, nsmul_add, add_apply]
  congr 1
  funext s
  rw [PowerSeries.toMvPowerSeries_eq_subst, F.subst_nsmulSeries ⟨X s, PowerSeries.HasSubst.X s⟩]
  fin_cases s <;> rfl

/-- Multiplication by `n` as an endomorphism of a commutative formal group law. -/
noncomputable def nsmulHom [F.IsComm] (n : ℕ) : TauCeti.FormalGroupHom F F where
  toPowerSeries := F.nsmulSeries n
  zero_constantCoeff := F.constantCoeff_nsmulSeries n
  hom := F.subst_toPowerSeries_nsmulSeries n

@[simp]
theorem nsmulHom_toPowerSeries [F.IsComm] (n : ℕ) :
    (F.nsmulHom n).toPowerSeries = F.nsmulSeries n := (rfl)

/-- Multiplication by `n` on the additive formal group law `X + Y` is `[n](T) = n T`. -/
@[simp]
theorem nsmulSeries_𝔾ₐ (n : ℕ) :
    (𝔾ₐ (R := R)).nsmulSeries n = (n : PowerSeries R) * PowerSeries.X := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha := (𝔾ₐ (R := R)).hasSubst_nsmulSeries_X n
    rw [nsmulSeries_succ, 𝔾ₐ_toPowerSeries, subst_add ha, subst_X ha, subst_X ha]
    simp [ih, add_mul]

/-- Multiplication by `n` on the additive formal group law vanishes when `n = 0` in `R`. -/
theorem nsmulSeries_𝔾ₐ_eq_zero {n : ℕ} (hn : (n : R) = 0) : (𝔾ₐ (R := R)).nsmulSeries n = 0 := by
  rw [nsmulSeries_𝔾ₐ, ← map_natCast PowerSeries.C, hn, map_zero, zero_mul]

/-- Multiplication by `n` on the multiplicative formal group law `X + Y + X Y` is
`[n](T) = (1 + T) ^ n - 1`. -/
@[simp]
theorem nsmulSeries_𝔾ₘ (n : ℕ) :
    (𝔾ₘ (R := R)).nsmulSeries n = (1 + PowerSeries.X) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha := (𝔾ₘ (R := R)).hasSubst_nsmulSeries_X n
    rw [nsmulSeries_succ, 𝔾ₘ_toPowerSeries, subst_add ha, subst_add ha, subst_mul ha, subst_X ha,
      subst_X ha]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ih]
    ring

/-- Over a commutative ring of prime characteristic `p`, multiplication by `p` on
the multiplicative formal group law is `T ^ p`. -/
theorem nsmulSeries_𝔾ₘ_charP (p : ℕ) [Fact p.Prime] [CharP R p] :
    (𝔾ₘ (R := R)).nsmulSeries p = PowerSeries.X ^ p := by
  rw [nsmulSeries_𝔾ₘ]
  simpa only [pow_one] using PowerSeries.one_add_X_pow_sub_one_eq_X_pow p R 1

/-- In prime characteristic `p`, multiplication by `p` on the multiplicative formal group law
does not vanish. -/
theorem nsmulSeries_𝔾ₘ_charP_ne_zero (p : ℕ) [Fact p.Prime] [CharP R p] :
    (𝔾ₘ (R := R)).nsmulSeries p ≠ 0 := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  rw [nsmulSeries_𝔾ₘ_charP]
  intro h
  have hc : PowerSeries.coeff p ((PowerSeries.X : PowerSeries R) ^ p) = 0 := by
    rw [h, map_zero]
  rw [PowerSeries.coeff_X_pow_self] at hc
  exact one_ne_zero hc

/-- The chain rule for `[n + 1]_F(T) = F([n]_F(T), T)`. -/
private theorem derivative_nsmulSeries_succ (n : ℕ) :
    PowerSeries.derivative (F.nsmulSeries (n + 1)) =
      subst ![F.nsmulSeries n, PowerSeries.X] (pderiv 0 F.toPowerSeries) *
          PowerSeries.derivative (F.nsmulSeries n) +
        subst ![F.nsmulSeries n, PowerSeries.X] (pderiv 1 F.toPowerSeries) := by
  have ha := F.hasSubst_nsmulSeries_X n
  rw [nsmulSeries_succ]
  -- `PowerSeries.derivative` is by definition the partial derivative in the unique variable
  change pderiv () (subst _ F.toPowerSeries) = _
  rw [pderiv_subst ha, Fin.sum_univ_two]
  simp [PowerSeries.derivative, PowerSeries.X]

/-- **Multiplication by `n` multiplies the invariant differential by `n`** (Silverman IV.4.3):
`P([n]_F(T)) · [n]_F'(T) = n · P(T)` for a commutative formal group law `F`. -/
theorem subst_nsmulSeries_invariantDifferential_mul_derivative [F.IsComm] (n : ℕ) :
    PowerSeries.subst (F.nsmulSeries n) F.invariantDifferential *
        PowerSeries.derivative (F.nsmulSeries n) =
      (n : PowerSeries R) * F.invariantDifferential := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
    set a : Fin 2 → PowerSeries R := ![F.nsmulSeries n, PowerSeries.X]
    have ha : HasSubst a := F.hasSubst_nsmulSeries_X n
    have hP (i : Fin 2) : subst a (PowerSeries.subst (X (R := R) i) F.invariantDifferential) =
        PowerSeries.subst (a i) F.invariantDifferential := by
      rw [subst_powerSeriesSubst ha (PowerSeries.HasSubst.X i), subst_X ha]
    rw [derivative_nsmulSeries_succ, nsmulSeries_succ, ← subst_powerSeriesSubst ha hF, mul_add,
      ← mul_assoc, ← subst_mul ha, ← subst_mul ha, subst_invariantDifferential_mul_pderiv,
      subst_invariantDifferential_mul_pderiv_one, hP, hP]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [ih, PowerSeries.X_subst]
    push_cast
    ring

/-- `P([n]_F(T))` is a unit, its constant coefficient being `1`. -/
theorem isUnit_subst_nsmulSeries_invariantDifferential (n : ℕ) :
    IsUnit (PowerSeries.subst (F.nsmulSeries n) F.invariantDifferential) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (F.constantCoeff_nsmulSeries n)]
  simp

/-- **`[n]_F(T)` has linear coefficient `n`**: `[n]_F(T) = n T + ⋯`. -/
@[simp]
theorem coeff_one_nsmulSeries (n : ℕ) :
    PowerSeries.coeff 1 (F.nsmulSeries n) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha' : ∀ s, PowerSeries.constantCoeff
        ((![F.nsmulSeries n, PowerSeries.X] : Fin 2 → PowerSeries R) s) = 0 := fun s ↦ by
      fin_cases s
      · exact F.constantCoeff_nsmulSeries n
      · exact PowerSeries.constantCoeff_X
    have ha := F.hasSubst_nsmulSeries_X n
    have hc (G : MvPowerSeries (Fin 2) R) :
        PowerSeries.constantCoeff (subst ![F.nsmulSeries n, PowerSeries.X] G) = constantCoeff G :=
      constantCoeff_subst_of_constantCoeff_zero ha ha' G
    -- the constant coefficient of the chain rule: the linear coefficients of `F` are `1`
    have h := congrArg PowerSeries.constantCoeff (F.derivative_nsmulSeries_succ n)
    rw [map_add, map_mul, hc, hc, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, coeff_pderiv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, ih] at h
    simpa [F.lin_coeff_X, F.lin_coeff_Y] using h

/-- The linear coefficient of multiplication by `p` on the multiplicative formal group law
vanishes over a ring of characteristic `p`. -/
theorem coeff_one_nsmulSeries_charP (F : FormalGroup R) (p : ℕ) [CharP R p] :
    PowerSeries.coeff 1 (F.nsmulSeries p) = 0 := by
  rw [coeff_one_nsmulSeries, CharP.cast_eq_zero]

/-- If `[n]_F = 0` then `n = 0` in `R`, as `n` is the linear coefficient of `[n]_F`. -/
theorem natCast_eq_zero_of_nsmulSeries_eq_zero {n : ℕ} (h : F.nsmulSeries n = 0) : (n : R) = 0 := by
  simpa [h] using (F.coeff_one_nsmulSeries n).symm

/-- If `[n]_F` has order at least two then `n = 0` in `R`, as `n` is the linear coefficient of
`[n]_F`. -/
theorem natCast_eq_zero_of_two_le_order_nsmulSeries {n : ℕ}
    (h : 2 ≤ (F.nsmulSeries n).order) : (n : R) = 0 := by
  rw [← F.coeff_one_nsmulSeries n]
  exact PowerSeries.coeff_of_lt_order 1 ((Nat.cast_lt.mpr one_lt_two).trans_le h)

/-- **The derivative of `[n]_F` is divisible by `n`**, for a commutative formal group law `F`. -/
theorem natCast_dvd_derivative_nsmulSeries [F.IsComm] (n : ℕ) :
    (n : PowerSeries R) ∣ PowerSeries.derivative (F.nsmulSeries n) := by
  rw [← (F.isUnit_subst_nsmulSeries_invariantDifferential n).dvd_mul_left,
    F.subst_nsmulSeries_invariantDifferential_mul_derivative]
  exact dvd_mul_right _ _

/-- **`n` divides the coefficients of `[n]_F` in degrees coprime to `n`**, for a commutative
formal group law `F`. -/
theorem natCast_dvd_coeff_nsmulSeries [F.IsComm] {n k : ℕ} (hk : k.Coprime n) :
    (n : R) ∣ PowerSeries.coeff k (F.nsmulSeries n) := by
  rcases k with _ | k
  · simp
  obtain ⟨g, hg⟩ := F.natCast_dvd_derivative_nsmulSeries n
  have h := congrArg (PowerSeries.coeff k) hg
  rw [PowerSeries.coeff_derivative, ← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul] at h
  have hcop : IsCoprime (n : R) ((k + 1 : ℕ) : R) := by
    simpa using (Nat.isCoprime_iff_coprime.mpr hk.symm).intCast (R := R)
  refine hcop.dvd_of_dvd_mul_right ⟨PowerSeries.coeff k g, ?_⟩
  rw [← h]
  push_cast
  ring

/-- **The shape of multiplication by a prime** (compare Silverman IV.4.4): for a commutative formal
group law `F` and a prime `p`, `[p]_F(T) = p T u(T) + Tᵖ h(T)` for power series `u` and `h` with
`u(0) = 1`. -/
theorem exists_nsmulSeries_eq_of_prime [F.IsComm] {p : ℕ} (hp : p.Prime) :
    ∃ u h : PowerSeries R, PowerSeries.constantCoeff u = 1 ∧
      F.nsmulSeries p = (p : PowerSeries R) * PowerSeries.X * u + PowerSeries.X ^ p * h := by
  -- the coefficients of `[p]_F` below degree `p` are multiples of `p`
  have hdvd : ∀ k, 0 < k → k < p → ∃ c : R, PowerSeries.coeff k (F.nsmulSeries p) = p * c :=
    fun k hk₀ hkp ↦ F.natCast_dvd_coeff_nsmulSeries
      ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (Nat.not_dvd_of_pos_of_lt hk₀ hkp))))
  choose! c hc using hdvd
  -- split `[p]_F` into its terms of degree below `p` and its tail
  refine ⟨PowerSeries.mk fun j ↦ if j = 0 then 1 else if j + 1 < p then c (j + 1) else 0,
    PowerSeries.mk fun j ↦ PowerSeries.coeff (j + p) (F.nsmulSeries p), by simp, ?_⟩
  conv_lhs => rw [(F.nsmulSeries p).eq_X_pow_mul_shift_add_trunc p, add_comm]
  congr 1
  ext k
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, mul_assoc, ← map_natCast PowerSeries.C,
    PowerSeries.coeff_C_mul]
  rcases k with _ | j
  · simp [hp.pos]
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hp.one_lt]
  rcases lt_or_ge (j + 1) p with hjp | hjp
  · simp [hj.ne', hjp, hc (j + 1) (by omega) hjp]
  · simp [hj.ne', hjp.not_gt]

/-- **The coefficient of `Tᵖ` in `[p]_F` modulo `p`**: for a commutative formal group law `F` over
a ring in which the prime `p` is not a zero divisor, the coefficient of `Tᵖ` in `[p]_F(T)` is
congruent modulo `p` to the coefficient of `Tᵖ⁻¹` in the invariant differential `P(T) dT`. -/
theorem natCast_dvd_coeff_nsmulSeries_sub_coeff_invariantDifferential [F.IsComm] {p : ℕ}
    (hp : p.Prime) (hpR : IsLeftRegular (p : R)) :
    (p : R) ∣ PowerSeries.coeff p (F.nsmulSeries p) -
      PowerSeries.coeff (p - 1) F.invariantDifferential := by
  obtain ⟨u, h, -, hf⟩ := F.exists_nsmulSeries_eq_of_prime hp
  set f := F.nsmulSeries p
  set P := F.invariantDifferential
  have hsub : PowerSeries.HasSubst f :=
    PowerSeries.HasSubst.of_constantCoeff_zero (F.constantCoeff_nsmulSeries p)
  -- `P(f) = 1 + f S` with `S = P₁(f)` for `P = 1 + T P₁`
  set S := PowerSeries.subst f (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) P)
  have hQ : PowerSeries.subst f P = 1 + f * S := by
    conv_lhs => rw [P.eq_X_mul_shift_add_const]
    rw [PowerSeries.subst_add hsub, PowerSeries.subst_mul hsub, PowerSeries.subst_X hsub,
      PowerSeries.subst_C, constantCoeff_invariantDifferential, map_one, add_comm]
  -- `f = p a + Tᵖ h` and `f' = p E + Tᵖ h'`
  obtain ⟨a, hf'⟩ : ∃ a, f = (p : PowerSeries R) * a + PowerSeries.X ^ p * h :=
    ⟨PowerSeries.X * u, by rw [hf, mul_assoc]⟩
  set E := PowerSeries.derivative a + PowerSeries.X ^ (p - 1) * h
  have hD : PowerSeries.derivative f =
      (p : PowerSeries R) * E + PowerSeries.X ^ p * PowerSeries.derivative h := by
    rw [hf']
    simp only [E, map_add, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, Derivation.map_natCast]
    ring
  clear_value E S
  -- the identity `P(f) f' = p P`, read in degree `p - 1`, where the terms divisible by `Tᵖ` vanish
  have hexp : PowerSeries.subst f P * PowerSeries.derivative f =
      (p : PowerSeries R) * (E + (p : PowerSeries R) * (a * S * E)) +
        PowerSeries.X ^ p * (PowerSeries.derivative h * (1 + f * S) + h * S *
          ((p : PowerSeries R) * E)) := by
    rw [hQ, hD]
    linear_combination (S * (p : PowerSeries R) * E) * hf'
  have hlow (g : PowerSeries R) : PowerSeries.coeff (p - 1) (PowerSeries.X ^ p * g) = 0 := by
    have := hp.pos
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs <;> first | omega | rfl
  have hcoeff (n : ℕ) (g : PowerSeries R) :
      PowerSeries.coeff n ((p : PowerSeries R) * g) = p * PowerSeries.coeff n g := by
    rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul]
  have h₁ := congrArg (PowerSeries.coeff (p - 1))
    (F.subst_nsmulSeries_invariantDifferential_mul_derivative p)
  rw [hexp, map_add, hlow, _root_.add_zero, hcoeff, hcoeff] at h₁
  have h₂ := congrArg (PowerSeries.coeff (p - 1)) hD
  rw [map_add, hlow, _root_.add_zero, hcoeff, PowerSeries.coeff_derivative,
    Nat.sub_add_cancel hp.one_le, Nat.cast_sub hp.one_le, Nat.cast_one, sub_add_cancel,
    mul_comm] at h₂
  -- cancelling `p` gives `cₚ = E_{p-1}` and `P_{p-1} = E_{p-1} + p (a S E)_{p-1}`
  have h₂' := hpR h₂
  have h₁' := hpR h₁
  refine ⟨-PowerSeries.coeff (p - 1) (a * S * E), ?_⟩
  rw [h₂', ← h₁', map_add, hcoeff]
  ring

end FormalGroup

namespace FormalGroup

variable {R : Type*} [CommRing R]

/-- If two formal group laws `F` and `G` agree below degree `M`, then their multiplication-by-`m`
series `[m]_F` and `[m]_G` agree below degree `M`. -/
theorem le_order_nsmulSeries_sub {F G : FormalGroup R} {M : ℕ}
    (hFG : (M : ℕ∞) ≤ (F.toPowerSeries - G.toPowerSeries).order) (m : ℕ) :
    (M : ℕ∞) ≤ (F.nsmulSeries m - G.nsmulSeries m).order := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [F.nsmulSeries_succ, G.nsmulSeries_succ, PowerSeries.order_eq_order]
    exact le_order_subst_pair_sub hFG
      (by rw [← PowerSeries.constantCoeff_eq]; exact F.constantCoeff_nsmulSeries m)
      (by rw [← PowerSeries.constantCoeff_eq]; exact PowerSeries.constantCoeff_X)
      (by rw [← PowerSeries.constantCoeff_eq]; exact G.constantCoeff_nsmulSeries m)
      (by rw [← PowerSeries.constantCoeff_eq]; exact PowerSeries.constantCoeff_X)
      (by rwa [← PowerSeries.order_eq_order]) (by simp)

end FormalGroup

namespace TauCeti.FormalGroupHom

variable {R : Type*} [CommRing R] {F G : FormalGroup R}

/-- **Homomorphisms commute with multiplication by `n`**: if `f` is a homomorphism of formal group
laws from `F` to `G`, then `f([n]_F(T)) = [n]_G(f(T))`. Neither law needs to be commutative. -/
theorem subst_nsmulSeries (f : FormalGroupHom F G) (n : ℕ) :
    PowerSeries.subst (F.nsmulSeries n) f.toPowerSeries =
      PowerSeries.subst f.toPowerSeries (G.nsmulSeries n) := by
  -- `f` is additive on power-series points, and sends the tautological point `T` to `f(T)`
  have hF : (n • F.tautologicalPoint).val = F.nsmulSeries n := by
    rw [← F.subst_nsmulSeries, FormalGroup.val_tautologicalPoint, PowerSeries.X_subst]
  have hG : (n • f.applyPoint F.tautologicalPoint).val =
      PowerSeries.subst f.toPowerSeries (G.nsmulSeries n) := by
    rw [← G.subst_nsmulSeries, applyPoint_val, FormalGroup.val_tautologicalPoint,
      PowerSeries.X_subst]
  rw [← hF, ← hG, ← applyPoint_val, ← toAddMonoidHom_apply, map_nsmul, toAddMonoidHom_apply]

/-- **A homomorphism relates the leading coefficients of multiplication by `n`.** If `f` is a
homomorphism of formal group laws from `F` to `G` with linear coefficient `u`, and `[n]_F` and
`[n]_G` both have order at least `q`, then their coefficients `a` and `b` of `T ^ q` satisfy
`b u ^ q = u a`. -/
theorem coeff_nsmulSeries_mul_coeff_one_pow_of_le_order (f : FormalGroupHom F G) (n : ℕ) {q : ℕ}
    (hF : q ≤ (F.nsmulSeries n).order) (hG : q ≤ (G.nsmulSeries n).order) :
    PowerSeries.coeff q (G.nsmulSeries n) * PowerSeries.coeff 1 f.toPowerSeries ^ q =
      PowerSeries.coeff 1 f.toPowerSeries * PowerSeries.coeff q (F.nsmulSeries n) := by
  have h := congrArg (PowerSeries.coeff q) (f.subst_nsmulSeries n)
  rw [PowerSeries.coeff_subst_eq_mul (F.constantCoeff_nsmulSeries n) f.zero_constantCoeff hF,
    PowerSeries.coeff_subst_eq_mul_pow f.zero_constantCoeff hG] at h
  simpa using h.symm

end TauCeti.FormalGroupHom
