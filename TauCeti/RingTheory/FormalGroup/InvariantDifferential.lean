/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FormalGroup.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.FormalGroup.Hom.Basic
public import TauCeti.RingTheory.MvPowerSeries.Derivative

import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The invariant differential of a formal group law

Let `F(X, Y)` be a one-dimensional formal group law over a commutative ring `R`. Its normalised
**invariant differential** is `ω = P(T) dT` with `P(T) = F_X(0, T)⁻¹`
(`FormalGroup.invariantDifferential`), where `F_X` is the partial derivative of `F` in its first
variable (`FormalGroup.derivZeroX`); the constant coefficient of `F_X(0, T)` is `1`, so the inverse
exists over any `R`. Differentiating the associativity law `F(F(U, T), S) = F(U, F(T, S))` in `U`
and setting `U = 0` shows that `ω` is invariant under translation: `P(F(T, S)) · F_X(T, S) = P(T)`.

For the additive formal group law `X + Y` the invariant differential is `dT`, and for the
multiplicative formal group law `X + Y + XY` it is `dT / (1 + T)`. Every homomorphism pulls back
the normalised invariant differential by its linear coefficient, so a homomorphism has zero
derivative exactly when its linear coefficient vanishes.

## Main definitions

* `FormalGroup.derivZeroX`: the power series `F_X(0, T) = P(T)⁻¹`.
* `FormalGroup.invariantDifferential`: the coefficient `P(T)` of the normalised invariant
  differential `ω = P(T) dT` of `F`.
* `FormalGroup.invariantDerivation`: the dual derivation `F_X(0, T) d/dT`.

## Main results

* `TauCeti.FormalGroupHom.subst_invariantDifferential_mul_derivative`: every homomorphism pulls
  back the normalised invariant differential by its linear coefficient,
  `P_G(f(T)) · f'(T) = f'(0) • P_F(T)`.
* `TauCeti.FormalGroupHom.derivative_eq_zero_iff`: a homomorphism has zero derivative exactly
  when its linear coefficient vanishes, over any commutative coefficient ring.
* `FormalGroup.subst_invariantDifferential_mul_pderiv`: **the invariant differential is
  invariant**, `P(F(X, Y)) · F_X(X, Y) = P(X)`.
* `FormalGroup.subst_invariantDifferential_mul_pderiv_one`: for commutative `F`, the same in the
  second variable, `P(F(X, Y)) · F_Y(X, Y) = P(Y)`.
* `FormalGroup.invariantDifferential_mul_derivZeroX` and
  `FormalGroup.subst_invariantDifferential_mul_derivZeroX`:
  `P(T) · F_X(0, T) = 1` and `P(g) · F_X(0, g) = 1`.
* `FormalGroup.invariantDifferential_mul_invariantDerivation`: multiplying the invariant
  derivative by `P(T)` recovers the ordinary derivative.
* `FormalGroup.map_invariantDerivation`, `FormalGroup.map_invariantDifferential`,
  `FormalGroup.map_derivZeroX`, `FormalGroup.coeff_invariantDifferential_map`: base-change
  compatibility of `invariantDerivation`, `invariantDifferential`, and `derivZeroX`.
* `FormalGroup.subst_toPowerSeries_eq_add_of_derivative_eq`: over a ring without additive
  torsion, a power series with no constant term whose derivative is `P` is additive along `F`.
* `FormalGroup.invariantDifferential_𝔾ₐ` and `FormalGroup.invariantDifferential_𝔾ₘ`: the
  invariant differentials of the additive and multiplicative formal group laws.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IV.4.
-/

public section

open MvPowerSeries

namespace FormalGroup

variable {R : Type*} [CommRing R] (F : FormalGroup R)

/-! ### The invariant differential -/

/-- `F_X(0, T)`, the partial derivative of `F` in its first variable, restricted to `X = 0`. -/
noncomputable def derivZeroX : PowerSeries R :=
  subst ![0, PowerSeries.X] (pderiv 0 F.toPowerSeries)

/-- Unfolding formula for `FormalGroup.derivZeroX`. -/
theorem derivZeroX_def : F.derivZeroX = subst ![0, PowerSeries.X] (pderiv 0 F.toPowerSeries) :=
  (rfl)

/-- The constant coefficient of `F_X(0, T)` is `1`. -/
@[simp]
theorem constantCoeff_derivZeroX : PowerSeries.constantCoeff F.derivZeroX = 1 := by
  have hD : constantCoeff (pderiv 0 F.toPowerSeries) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, _root_.zero_add, F.lin_coeff_X]
    simp
  have ha : HasSubst (![0, PowerSeries.X] : Fin 2 → PowerSeries R) := HasSubst.zero_X
  -- `F_X - 1` has zero constant coefficient, and so does its substitution
  have := constantCoeff_subst_eq_zero ha (fun s ↦ by fin_cases s <;> simp [PowerSeries.X])
    (f := pderiv 0 F.toPowerSeries - 1) (by simp [hD])
  rwa [← coe_substAlgHom ha, map_sub, map_one, map_sub, map_one, sub_eq_zero,
    coe_substAlgHom] at this

/-- Substituting `g` into `F_X(0, T)` is substituting `(0, g)` into `F_X`. -/
theorem subst_derivZeroX {σ : Type*} {g : MvPowerSeries σ R}
    (hg : PowerSeries.HasSubst g) :
    PowerSeries.subst g F.derivZeroX = subst ![0, g] (pderiv 0 F.toPowerSeries) := by
  have ha : HasSubst (![0, PowerSeries.X] : Fin 2 → PowerSeries R) := HasSubst.zero_X
  rw [derivZeroX_def, PowerSeries.subst_def, subst_comp_subst_apply ha hg.const]
  congr 1
  funext s
  fin_cases s
  · simpa using map_zero (substAlgHom (R := R) hg.const)
  · simp [← PowerSeries.subst_def, PowerSeries.subst_X hg]

/-- Differentiating associativity `F(F(U, T), S) = F(U, F(T, S))` in `U` at `U = 0`:
`F_X(T, S) · F_X(0, T) = F_X(0, F(T, S))`. -/
private theorem pderiv_mul_subst_derivZeroX :
    pderiv 0 F.toPowerSeries * PowerSeries.subst (X 0) F.derivZeroX =
      PowerSeries.subst F.toPowerSeries F.derivZeroX := by
  have h₁ := HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 F.zero_constantCoeff
  have h₂ := HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 F.zero_constantCoeff
  -- the derivative in `U` of associativity, in the three variables `U, T, S`
  have hd : subst ![subst ![X 0, X 1] F.toPowerSeries, X 2] (pderiv 0 F.toPowerSeries) *
      subst (![X 0, X 1] : Fin 2 → MvPowerSeries (Fin 3) R) (pderiv 0 F.toPowerSeries) =
        subst ![X 0, subst ![X 1, X 2] F.toPowerSeries] (pderiv 0 F.toPowerSeries) := by
    have := congrArg (pderiv (R := R) 0) F.assoc
    rw [pderiv_subst h₁, pderiv_subst h₂] at this
    simpa [Fin.sum_univ_two, pderiv_subst HasSubst.X_X] using this
  -- now set `U = 0`, renaming `T, S` to the two variables `X 0, X 1`
  set b : Fin 3 → MvPowerSeries (Fin 2) R := ![0, X 0, X 1]
  have hb : HasSubst b := hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [b]
  have e₀ : (fun s ↦ subst b ((![X 0, X 1] : Fin 2 → MvPowerSeries (Fin 3) R) s)) = ![0, X 0] := by
    funext s; fin_cases s <;> simp [subst_X hb, b]
  have e₁ : (fun s ↦ subst b ((![subst ![X 0, X 1] F.toPowerSeries, X 2] :
      Fin 2 → MvPowerSeries (Fin 3) R) s)) = X := by
    funext s; fin_cases s
    · simp [subst_comp_subst_apply HasSubst.X_X hb, e₀, F.zero_add (PowerSeries.HasSubst.X _)]
    · simp [subst_X hb, b]
  have e₂ : (fun s ↦ subst b ((![X 0, subst ![X 1, X 2] F.toPowerSeries] :
      Fin 2 → MvPowerSeries (Fin 3) R) s)) = ![0, F.toPowerSeries] := by
    funext s; fin_cases s
    · simp [subst_X hb, b]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        subst_comp_subst_apply HasSubst.X_X hb]
      have : (fun s ↦ subst b ((![X 1, X 2] : Fin 2 → MvPowerSeries (Fin 3) R) s)) = X := by
        funext s; fin_cases s <;> simp [subst_X hb, b]
      rw [this, subst_self, id]
  have := congrArg (subst b) hd
  rw [subst_mul hb, subst_comp_subst_apply h₁ hb, subst_comp_subst_apply HasSubst.X_X hb,
    subst_comp_subst_apply h₂ hb, e₀, e₁, e₂, subst_self] at this
  rw [subst_derivZeroX _ (PowerSeries.HasSubst.X _), subst_derivZeroX _
    (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff)]
  exact this

/-- **The invariant differential** of a formal group law `F`, recorded by its coefficient: the
power series `P(T) = F_X(0, T)⁻¹`, so that `ω = P(T) dT` is the normalised invariant differential of
`F` (Silverman IV.4.2). Here `F_X` is the partial derivative of `F` in its first variable. -/
noncomputable def invariantDifferential : PowerSeries R :=
  PowerSeries.invOfUnit F.derivZeroX 1

/-- The invariant differential is normalised: `P(0) = 1`. -/
@[simp]
theorem constantCoeff_invariantDifferential :
    PowerSeries.constantCoeff F.invariantDifferential = 1 := by
  simp [invariantDifferential, PowerSeries.constantCoeff_invOfUnit]

/-- `P(T) · F_X(0, T) = 1`: multiplying the invariant differential by `F_X(0, T)` gives `1`. -/
@[simp]
theorem invariantDifferential_mul_derivZeroX :
    F.invariantDifferential * F.derivZeroX = 1 :=
  PowerSeries.invOfUnit_mul _ _ (by simp)

/-- Substituting any substitutable series `g` into `P(T) · F_X(0, T) = 1` gives
`P(g) · F_X(0, g) = 1`. -/
@[simp]
theorem subst_invariantDifferential_mul_derivZeroX {σ : Type*} {g : MvPowerSeries σ R}
    (hg : PowerSeries.HasSubst g) :
    PowerSeries.subst g F.invariantDifferential * PowerSeries.subst g F.derivZeroX = 1 := by
  rw [← PowerSeries.subst_mul hg, invariantDifferential_mul_derivZeroX,
    ← PowerSeries.coe_substAlgHom hg, map_one]

/-- `F_X(0, T)` commutes with change of coefficients. -/
@[simp]
theorem map_derivZeroX {S : Type*} [CommRing S] (f : R →+* S) :
    PowerSeries.map f F.derivZeroX = (F.map f).derivZeroX := by
  ext n
  simp [derivZeroX_def, PowerSeries.coeff_map, coeff_subst_zero_X, coeff_pderiv]

/-- The invariant derivation `F_X(0, T) d/dT` of a formal group law. Its dual invariant
differential is `dT / F_X(0, T)`. -/
noncomputable def invariantDerivation :
    Derivation R (PowerSeries R) (PowerSeries R) :=
  F.derivZeroX • PowerSeries.derivative

/-- Applying `F.invariantDerivation` multiplies the ordinary derivative by `F.derivZeroX`. -/
theorem invariantDerivation_apply (g : PowerSeries R) :
    F.invariantDerivation g = F.derivZeroX * PowerSeries.derivative g := (rfl)

/-- The invariant derivation commutes with change of coefficients. -/
@[simp]
theorem map_invariantDerivation {S : Type*} [CommRing S] (f : R →+* S) (g : PowerSeries R) :
    PowerSeries.map f (F.invariantDerivation g) =
      (F.map f).invariantDerivation (PowerSeries.map f g) := by
  rw [invariantDerivation_apply, invariantDerivation_apply]
  simp

/-- The invariant differential commutes with change of coefficients. -/
@[simp]
theorem map_invariantDifferential {S : Type*} [CommRing S] (f : R →+* S) :
    PowerSeries.map f F.invariantDifferential = (F.map f).invariantDifferential := by
  have hleft := congrArg (PowerSeries.map f) F.invariantDifferential_mul_derivZeroX
  rw [map_mul, map_one, map_derivZeroX] at hleft
  exact left_inv_eq_right_inv hleft
    (by simpa [mul_comm] using (F.map f).invariantDifferential_mul_derivZeroX)

/-- The coefficients of the invariant differential commute with change of coefficients. -/
@[simp]
theorem coeff_invariantDifferential_map {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) :
    PowerSeries.coeff k (F.map f).invariantDifferential =
      f (PowerSeries.coeff k F.invariantDifferential) := by
  rw [← F.map_invariantDifferential f, PowerSeries.coeff_map]

/-- Multiplying the invariant derivative by the invariant differential's coefficient
recovers the ordinary derivative. -/
theorem invariantDifferential_mul_invariantDerivation (g : PowerSeries R) :
    F.invariantDifferential * F.invariantDerivation g = PowerSeries.derivative g := by
  rw [invariantDerivation_apply, ← mul_assoc, invariantDifferential_mul_derivZeroX, one_mul]

/-- **The invariant differential is invariant** (Silverman IV.4.2): `ω(F(X, Y)) = ω(X)`, that is
`P(F(X, Y)) · F_X(X, Y) = P(X)`. -/
theorem subst_invariantDifferential_mul_pderiv :
    PowerSeries.subst F.toPowerSeries F.invariantDifferential * pderiv 0 F.toPowerSeries =
      PowerSeries.subst (X 0) F.invariantDifferential := by
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
  have hX := PowerSeries.HasSubst.X (S := R) (0 : Fin 2)
  calc _ = PowerSeries.subst F.toPowerSeries F.invariantDifferential *
        (pderiv 0 F.toPowerSeries * PowerSeries.subst (X 0) F.derivZeroX) *
          PowerSeries.subst (X 0) F.invariantDifferential := by
        rw [mul_assoc, mul_assoc, mul_comm (PowerSeries.subst (X 0) F.derivZeroX),
          F.subst_invariantDifferential_mul_derivZeroX hX, mul_one]
    _ = _ := by
        rw [pderiv_mul_subst_derivZeroX, F.subst_invariantDifferential_mul_derivZeroX hF, one_mul]

/-- **The invariant differential is invariant in the second variable** for a commutative formal
group law: `P(F(X, Y)) · F_Y(X, Y) = P(Y)`, where `F_Y` is the partial derivative of `F` in its
second variable. -/
theorem subst_invariantDifferential_mul_pderiv_one [F.IsComm] :
    PowerSeries.subst F.toPowerSeries F.invariantDifferential * pderiv 1 F.toPowerSeries =
      PowerSeries.subst (X 1) F.invariantDifferential := by
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
  have hsw : HasSubst (![X 1, X 0] : Fin 2 → MvPowerSeries (Fin 2) R) := HasSubst.X_X
  have hc : F.toPowerSeries =
      subst (![X 1, X 0] : Fin 2 → MvPowerSeries (Fin 2) R) F.toPowerSeries := IsComm.comm
  -- `F_Y(X, Y) = F_X(Y, X)`, differentiating `F(X, Y) = F(Y, X)` in `Y`
  have hY : pderiv 1 F.toPowerSeries = subst ![X 1, X 0] (pderiv 0 F.toPowerSeries) := by
    have := congrArg (pderiv (R := R) 1) hc
    rw [pderiv_subst hsw] at this
    simpa [Fin.sum_univ_two, pderiv_X_of_ne] using this
  -- and the invariance `P(F(X, Y)) · F_X(X, Y) = P(X)` read at `(Y, X)`
  have := congrArg (subst (![X 1, X 0] : Fin 2 → MvPowerSeries (Fin 2) R))
    F.subst_invariantDifferential_mul_pderiv
  rwa [subst_mul hsw, subst_powerSeriesSubst hsw hF, ← hc, ← hY,
    subst_powerSeriesSubst hsw (PowerSeries.HasSubst.X 0), subst_X hsw] at this

/-! ### The additive and multiplicative formal group laws -/

/-- The invariant differential of the additive formal group law `X + Y` is `dT`. -/
@[simp]
theorem invariantDifferential_𝔾ₐ : (𝔾ₐ (R := R)).invariantDifferential = 1 := by
  have ha : HasSubst (![0, PowerSeries.X] : Fin 2 → PowerSeries R) := HasSubst.zero_X
  have hD : pderiv 0 (𝔾ₐ (R := R)).toPowerSeries = 1 := by simp [pderiv_X_of_ne]
  have h := (𝔾ₐ (R := R)).invariantDifferential_mul_derivZeroX
  rwa [derivZeroX_def, hD, ← coe_substAlgHom ha, map_one, mul_one] at h

/-- The invariant differential of the multiplicative formal group law `X + Y + XY` is
`dT / (1 + T) = (1 - T + T² - ⋯) dT`. -/
@[simp]
theorem invariantDifferential_𝔾ₘ :
    (𝔾ₘ (R := R)).invariantDifferential = PowerSeries.mk fun n ↦ (-1) ^ n := by
  have ha : HasSubst (![0, PowerSeries.X] : Fin 2 → PowerSeries R) := HasSubst.zero_X
  have hD : pderiv 0 (𝔾ₘ (R := R)).toPowerSeries = 1 + X 1 := by simp [pderiv_X_of_ne]
  have h := (𝔾ₘ (R := R)).invariantDifferential_mul_derivZeroX
  rw [derivZeroX_def, hD, ← coe_substAlgHom ha, map_add, map_one, coe_substAlgHom, subst_X ha] at h
  -- `P(T) · (1 + T) = 1`, and `1 - T + T² - ⋯` is the inverse of `1 + T`
  refine left_inv_eq_right_inv (by simpa using h) ?_
  rw [mul_comm, PowerSeries.mk_neg_one_pow_mul_one_add_eq_one]

/-! ### Antiderivatives of the invariant differential -/

/-- **An antiderivative of the invariant differential is additive along `F`**: over a ring without
additive torsion, a power series `g` with no constant term and `g' = P` satisfies
`g(F(X, Y)) = g(X) + g(Y)`. Over a `ℚ`-algebra, `g` is the logarithm (`FormalGroup.log`); the
hypotheses can also hold over a ring not containing `ℚ`, for instance for the rescaled logarithm
`FormalGroup.rescaleLog`. -/
theorem subst_toPowerSeries_eq_add_of_derivative_eq [HasUniqueDiv R] {g : PowerSeries R}
    (hg₀ : PowerSeries.constantCoeff g = 0)
    (hg : PowerSeries.derivative g = F.invariantDifferential) :
    PowerSeries.subst F.toPowerSeries g =
      PowerSeries.subst (X 0) g + PowerSeries.subst (X 1) g := by
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
  have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := R) i
  have hb : HasSubst (![0, X 1] : Fin 2 → MvPowerSeries (Fin 2) R) := HasSubst.zero_X
  rw [← sub_eq_zero]
  apply eq_zero_of_pderiv_eq_zero_of_subst_eq_zero (i := 0)
  -- the derivative in `X` is `P(F(X, Y)) · F_X(X, Y) - P(X) = 0`
  · rw [map_sub, map_add, PowerSeries.pderiv_subst hF, PowerSeries.pderiv_subst (hX 0),
      PowerSeries.pderiv_subst (hX 1), hg, subst_invariantDifferential_mul_pderiv,
      pderiv_X_self, pderiv_X_of_ne (by decide), mul_one, mul_zero, _root_.add_zero, sub_self]
  -- at `X = 0` it is `g(Y) - g(0) - g(Y) = 0`
  · have hX₀ : Function.update X 0 0 = (![0, X 1] : Fin 2 → MvPowerSeries (Fin 2) R) := by
      funext s; fin_cases s <;> simp
    rw [hX₀, subst_sub hb, subst_add hb, subst_powerSeriesSubst hb hF,
      subst_powerSeriesSubst hb (hX 0), subst_powerSeriesSubst hb (hX 1), F.zero_add (hX 1),
      subst_X hb, subst_X hb]
    simp [hg₀]

end FormalGroup

namespace TauCeti.FormalGroupHom

open MvPowerSeries

variable {R : Type*} [CommRing R] {F G : FormalGroup R}

/-- **Pullback of the invariant differential along a formal-group homomorphism**
(Silverman IV.4.2(b)): `P_G(f(T)) · f'(T) = f'(0) • P_F(T)`, over any commutative coefficient ring
and without commutativity of the formal groups. -/
theorem subst_invariantDifferential_mul_derivative (f : FormalGroupHom F G) :
    PowerSeries.subst f.toPowerSeries G.invariantDifferential *
      PowerSeries.derivative f.toPowerSeries =
      PowerSeries.coeff 1 f.toPowerSeries • F.invariantDifferential := by
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
  have ha : HasSubst (![0, PowerSeries.X] : Fin 2 → PowerSeries R) := HasSubst.zero_X
  have hd := congrArg (pderiv (R := R) 0) f.hom
  rw [PowerSeries.pderiv_subst hF, pderiv_subst (.toMvPowerSeries f.zero_constantCoeff),
    Fin.sum_univ_two] at hd
  have h := congrArg (subst (![0, PowerSeries.X] : Fin 2 → PowerSeries R)) hd
  simp only [PowerSeries.toMvPowerSeries_eq_subst,
    PowerSeries.pderiv_subst (PowerSeries.HasSubst.X _), pderiv_X_self,
    pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero] at h
  have hts : subst (![0, PowerSeries.X] : Fin 2 → PowerSeries R)
      (subst (fun i : Fin 2 ↦ PowerSeries.subst (X i : MvPowerSeries (Fin 2) R) f.toPowerSeries)
        (pderiv 0 G.toPowerSeries)) =
      PowerSeries.subst f.toPowerSeries G.derivZeroX := by
    rw [subst_comp_subst_apply (by
      simpa only [PowerSeries.toMvPowerSeries_eq_subst] using
        MvPowerSeries.HasSubst.toMvPowerSeries (σ := Fin 2) f.zero_constantCoeff) ha,
      G.subst_derivZeroX f.hasSubst]
    congr 1; funext i
    rw [subst_powerSeriesSubst ha (PowerSeries.HasSubst.X i), subst_X ha]
    fin_cases i
    · exact PowerSeries.subst_zero_of_constantCoeff_zero
        (by rw [PowerSeries.constantCoeff_eq]; exact f.zero_constantCoeff)
    · exact PowerSeries.X_subst f.toPowerSeries
  rw [subst_mul ha, subst_powerSeriesSubst ha hF, F.zero_add PowerSeries.HasSubst.X',
    PowerSeries.X_subst, subst_mul ha, hts,
    subst_powerSeriesSubst ha (PowerSeries.HasSubst.X 0), subst_X ha,
    Matrix.cons_val_zero, PowerSeries.subst_zero_eq_C_constantCoeff] at h
  simp only [Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
    zero_add, Nat.cast_zero, mul_one, ← F.derivZeroX_def] at h
  have hG : PowerSeries.subst f.toPowerSeries G.invariantDifferential *
      PowerSeries.subst f.toPowerSeries G.derivZeroX = 1 :=
    G.subst_invariantDifferential_mul_derivZeroX f.hasSubst
  calc PowerSeries.subst f.toPowerSeries G.invariantDifferential *
        PowerSeries.derivative f.toPowerSeries
    _ = PowerSeries.subst f.toPowerSeries G.invariantDifferential *
          (PowerSeries.derivative f.toPowerSeries * F.derivZeroX) *
          F.invariantDifferential := by
        rw [mul_assoc, mul_assoc, mul_comm F.derivZeroX, F.invariantDifferential_mul_derivZeroX,
          mul_one]
    _ = (PowerSeries.subst f.toPowerSeries G.invariantDifferential *
          PowerSeries.subst f.toPowerSeries G.derivZeroX) *
          (C (PowerSeries.coeff 1 f.toPowerSeries) * F.invariantDifferential) := by
        rw [h]; ring
    _ = PowerSeries.coeff 1 f.toPowerSeries • F.invariantDifferential := by
        rw [hG, one_mul, smul_eq_C_mul]

/-- A homomorphism of formal groups has zero derivative exactly when its tangent map is zero.
This holds over arbitrary coefficient rings, without commutativity of the formal groups. -/
theorem derivative_eq_zero_iff (f : FormalGroupHom F G) :
    PowerSeries.derivative f.toPowerSeries = 0 ↔ PowerSeries.coeff 1 f.toPowerSeries = 0 := by
  refine ⟨fun h ↦ by simpa [PowerSeries.coeff_derivative] using congrArg (PowerSeries.coeff 0) h,
    fun hf ↦ ?_⟩
  have h := f.subst_invariantDifferential_mul_derivative
  rw [hf, zero_smul] at h
  have hG : PowerSeries.subst f.toPowerSeries G.derivZeroX *
      PowerSeries.subst f.toPowerSeries G.invariantDifferential = 1 :=
    (mul_comm _ _).trans (G.subst_invariantDifferential_mul_derivZeroX f.hasSubst)
  calc PowerSeries.derivative f.toPowerSeries
    _ = (PowerSeries.subst f.toPowerSeries G.derivZeroX *
          PowerSeries.subst f.toPowerSeries G.invariantDifferential) *
          PowerSeries.derivative f.toPowerSeries := by rw [hG, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]

end TauCeti.FormalGroupHom
