/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.FormalGroup.InvariantDifferential

import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Primitive
import TauCeti.RingTheory.PowerSeries.SubstInv

/-!
# The logarithm and exponential of a formal group law

Let `F(X, Y)` be a one-dimensional formal group law over a commutative `ℚ`-algebra `R`, with
normalised invariant differential `ω = P(T) dT` (`FormalGroup.invariantDifferential`). The
**formal logarithm** `log_F(T) = ∫ P(T) dT` is the power series with zero constant coefficient and
derivative `P`. Invariance of `ω` makes `log_F` a homomorphism from `F` to the additive formal group
law:

  `log_F(F(X, Y)) = log_F(X) + log_F(Y)`.

The logarithm has linear coefficient `1`, so it has a compositional inverse, the **formal
exponential** `exp_F`, and `F(X, Y) = exp_F(log_F(X) + log_F(Y))`: over a `ℚ`-algebra every
formal group law is strictly isomorphic to the additive one. Up to a scalar, `log_F` is the only
power series that is additive along `F`.

For the additive formal group law `X + Y` both `log` and `exp` are `T`. For the multiplicative
formal group law `X + Y + XY`, `log` and `exp` are Mathlib's `PowerSeries.log`, the series of
`log(1 + T)`, and `e^T - 1`.

## Main definitions

* `FormalGroup.log`: the formal logarithm of `F`, over a `ℚ`-algebra.
* `FormalGroup.exp`: the formal exponential of `F`, the compositional inverse of `FormalGroup.log`.

## Main results

* `FormalGroup.invariantDerivation_log`: the invariant derivative of `log_F` is `1`.
* `FormalGroup.natCast_mul_coeff_log_mem_range`: each logarithm coefficient becomes integral
  after multiplication by its degree.
* `FormalGroup.subst_toPowerSeries_log`: `log_F(F(X, Y)) = log_F(X) + log_F(Y)`.
* `FormalGroup.subst_subst_toPowerSeries_log`: the same at any pair of power series that can be
  substituted.
* `FormalGroup.subst_toPowerSeries_eq_add_iff`: a power series `g` satisfies
  `g(F(X, Y)) = g(X) + g(Y)` exactly when it is a scalar multiple of `log_F`.
* `FormalGroup.subst_exp_log` and `FormalGroup.subst_log_exp`: `log_F` and `exp_F` are inverse.
* `FormalGroup.eq_exp_of_subst_log_eq_X`: `exp_F` is the only right inverse of `log_F`.
* `FormalGroup.map_log` and `FormalGroup.map_exp`: the logarithm and exponential commute with
  base change along homomorphisms of `ℚ`-algebras.
* `FormalGroup.derivative_exp`: `exp_F'(T) = F_X(0, exp_F(T))`.
* `FormalGroup.toPowerSeries_eq_subst_exp`: `F(X, Y) = exp_F(log_F(X) + log_F(Y))`.
* `FormalGroup.invariantDifferential_injective`: over a `ℚ`-algebra, a formal group law is
  determined by its invariant differential.
* `FormalGroup.logIso`: the strict isomorphism from `F` to the additive formal group, with
  forward homomorphism `FormalGroup.logHom` and inverse `FormalGroup.expHom`.
* `FormalGroup.eq_logIso`: this is the unique strict isomorphism to the additive formal group.
* `FormalGroup.log_𝔾ₐ`, `FormalGroup.exp_𝔾ₐ`: the additive formal group law has logarithm and
  exponential `T`.
* `FormalGroup.log_𝔾ₘ`, `FormalGroup.exp_𝔾ₘ`: the multiplicative formal group law has logarithm
  `log(1 + T)` and exponential `e^T - 1`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IV.4 and IV.5.
-/

public section

open MvPowerSeries

namespace FormalGroup

variable {R : Type*} [CommRing R] (F : FormalGroup R)

/-! ### The logarithm -/

variable [Algebra ℚ R]

/-- **The formal logarithm** `log_F(T) = ∫ P(T) dT` of a formal group law `F` over a `ℚ`-algebra:
the power series with zero constant coefficient whose derivative is the invariant differential
(Silverman IV.5). -/
noncomputable def log : PowerSeries R :=
  PowerSeries.primitive F.invariantDifferential

/-- The coefficients of the logarithm: `log_F(T) = ∑_{n ≥ 1} (pₙ₋₁ / n) Tⁿ` for
`P(T) = ∑ₙ pₙ Tⁿ`. At `n = 0` the formula reads `0`, since `0⁻¹ = 0` in `ℚ`. -/
theorem coeff_log (n : ℕ) :
    PowerSeries.coeff n F.log = (n : ℚ)⁻¹ • PowerSeries.coeff (n - 1) F.invariantDifferential :=
  PowerSeries.coeff_primitive _ n

/-- The logarithm has no constant term. -/
@[simp]
theorem constantCoeff_log : PowerSeries.constantCoeff F.log = 0 :=
  PowerSeries.constantCoeff_primitive _

/-- The logarithm has linear coefficient `1`: `log_F(T) = T + ⋯`. -/
@[simp]
theorem coeff_one_log : PowerSeries.coeff 1 F.log = 1 := by
  simp [coeff_log]

/-- The derivative of the logarithm is the invariant differential. -/
@[simp]
theorem derivative_log : PowerSeries.derivative F.log = F.invariantDifferential :=
  PowerSeries.derivative_primitive _

omit [Algebra ℚ R] in
/-- Every logarithm coefficient becomes integral after multiplication by its degree. -/
theorem natCast_mul_coeff_log_mem_range {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (n : ℕ) :
    n * PowerSeries.coeff n (F.map f).log ∈ Set.range f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp⟩
  · refine ⟨PowerSeries.coeff (n - 1) F.invariantDifferential, ?_⟩
    have h := congrArg (PowerSeries.coeff (n - 1)) (F.map f).derivative_log
    rw [PowerSeries.coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hn,
      mul_comm] at h
    rw [← F.map_invariantDifferential f, PowerSeries.coeff_map] at h
    exact h.symm

/-- The invariant derivative of the formal logarithm is one. -/
@[simp]
theorem invariantDerivation_log : F.invariantDerivation F.log = 1 := by
  rw [invariantDerivation_apply, derivative_log, mul_comm,
    invariantDifferential_mul_derivZeroX]

/-- **The logarithm is additive along `F`** (Silverman IV.5.2):
`log_F(F(X, Y)) = log_F(X) + log_F(Y)`. -/
theorem subst_toPowerSeries_log :
    PowerSeries.subst F.toPowerSeries F.log =
      PowerSeries.subst (X 0) F.log + PowerSeries.subst (X 1) F.log :=
  have : HasUniqueDiv R := .of_isTorsionFree ℚ R
  F.subst_toPowerSeries_eq_add_of_derivative_eq F.constantCoeff_log F.derivative_log

/-- **The logarithm is additive along `F`** at any pair of power series `f₀, f₁` that can be
substituted: `log_F(F(f₀, f₁)) = log_F(f₀) + log_F(f₁)`. -/
theorem subst_subst_toPowerSeries_log {σ : Type*} {f₀ f₁ : MvPowerSeries σ R}
    (h₀ : PowerSeries.HasSubst f₀) (h₁ : PowerSeries.HasSubst f₁) :
    PowerSeries.subst (subst ![f₀, f₁] F.toPowerSeries) F.log =
      PowerSeries.subst f₀ F.log + PowerSeries.subst f₁ F.log :=
  powerSeriesSubst_subst_finTwo_eq_add
    (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff) F.subst_toPowerSeries_log
    h₀ h₁

/-- **The additive power series along `F` are the multiples of the logarithm**: a power series
`g` satisfies `g(F(X, Y)) = g(X) + g(Y)` exactly when `g = c • log_F` for some `c : R`. -/
theorem subst_toPowerSeries_eq_add_iff {g : PowerSeries R} :
    PowerSeries.subst F.toPowerSeries g =
        PowerSeries.subst (X 0) g + PowerSeries.subst (X 1) g ↔
      ∃ c : R, g = c • F.log := by
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
  have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := R) i
  refine ⟨fun h ↦ ⟨PowerSeries.coeff 1 g, ?_⟩, ?_⟩
  · have : HasUniqueDiv R := .of_isTorsionFree ℚ R
    have hg₀ := TauCeti.FormalGroupHom.constantCoeff_eq_zero_of_additive h
    -- differentiate in `X` and set `X = 0`: `g'(T) · F_X(0, T) = g'(0)`
    have hd := congrArg (pderiv 0) h
    rw [map_add, PowerSeries.pderiv_subst hF, PowerSeries.pderiv_subst (hX 0),
      PowerSeries.pderiv_subst (hX 1), pderiv_X_self, pderiv_X_of_ne (by decide), mul_one,
      mul_zero, _root_.add_zero] at hd
    have ha : HasSubst (![0, PowerSeries.X] : Fin 2 → PowerSeries R) := HasSubst.zero_X
    have := congrArg (subst (![0, PowerSeries.X] : Fin 2 → PowerSeries R)) hd
    rw [subst_mul ha, subst_powerSeriesSubst ha hF, subst_powerSeriesSubst ha (hX 0),
      F.zero_add PowerSeries.HasSubst.X', subst_X ha, PowerSeries.X_subst] at this
    -- so `g' = g'(0) · P`
    have hg' : PowerSeries.derivative g = PowerSeries.coeff 1 g • F.invariantDifferential := by
      rw [Matrix.cons_val_zero, PowerSeries.subst_zero_eq_C_constantCoeff,
        Algebra.algebraMap_self, map_id, RingHom.id_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative] at this
      have hP := F.invariantDifferential_mul_derivZeroX
      calc PowerSeries.derivative g
          _ = PowerSeries.derivative g * subst ![0, PowerSeries.X] (pderiv 0 F.toPowerSeries) *
              F.invariantDifferential := by
            rw [← F.derivZeroX_def, mul_assoc, mul_comm _ F.invariantDifferential, hP, mul_one]
          _ = _ := by
            rw [this, MvPowerSeries.smul_eq_C_mul]
            simp
    refine PowerSeries.derivative.ext ?_ (by simp [hg₀])
    rw [hg', Derivation.map_smul, derivative_log]
  · rintro ⟨c, rfl⟩
    rw [PowerSeries.subst_smul hF, PowerSeries.subst_smul (hX 0), PowerSeries.subst_smul (hX 1),
      subst_toPowerSeries_log, smul_add]

/-- **The formal exponential** `exp_F` of a formal group law `F` over a `ℚ`-algebra: the
compositional inverse of the logarithm, which exists since `log_F(T) = T + ⋯`. -/
noncomputable def exp : PowerSeries R :=
  F.log.substInvOfIsUnit (by simp)

/-- The exponential has no constant term. -/
@[simp]
theorem constantCoeff_exp : PowerSeries.constantCoeff F.exp = 0 := by
  simp [exp]

/-- The exponential has linear coefficient `1`: `exp_F(T) = T + ⋯`. -/
@[simp]
theorem coeff_one_exp : PowerSeries.coeff 1 F.exp = 1 := by
  simp [exp]

/-- `log_F(exp_F(T)) = T`. -/
@[simp]
theorem subst_exp_log : PowerSeries.subst F.exp F.log = PowerSeries.X :=
  PowerSeries.subst_substInvOfIsUnit_right _ F.constantCoeff_log _

/-- `exp_F(log_F(T)) = T`. -/
@[simp]
theorem subst_log_exp : PowerSeries.subst F.log F.exp = PowerSeries.X :=
  PowerSeries.subst_substInvOfIsUnit_left _ F.constantCoeff_log _

/-- `exp_F(log_F(a)) = a` for every power series `a` that can be substituted. -/
@[simp]
theorem subst_subst_log_exp {σ : Type*} {a : MvPowerSeries σ R} (ha : PowerSeries.HasSubst a) :
    PowerSeries.subst (PowerSeries.subst a F.log) F.exp = a := by
  rw [← PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' F.constantCoeff_log) ha,
    subst_log_exp, PowerSeries.subst_X ha]

/-- The exponential is the only right inverse of the logarithm: if `log_F(Q(T)) = T` then
`Q = exp_F`. -/
theorem eq_exp_of_subst_log_eq_X {Q : PowerSeries R} (hQ : PowerSeries.HasSubst Q)
    (h : PowerSeries.subst Q F.log = PowerSeries.X) : Q = F.exp := by
  simpa only [exp] using F.log.eq_substInvOfIsUnit_of_subst_eq_X F.constantCoeff_log (by simp) hQ h

/-- **The logarithm commutes with base change**: applying a ring homomorphism `f : R →+* S` of
`ℚ`-algebras to the coefficients of `log_F` gives the logarithm of `F.map f`. -/
@[simp]
theorem map_log {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    F.log.map f = (F.map f).log := by
  ext n
  rw [PowerSeries.coeff_map, coeff_log, coeff_log, map_rat_smul, ← map_invariantDifferential,
    PowerSeries.coeff_map]

/-- **The exponential commutes with base change**: applying a ring homomorphism `f : R →+* S` of
`ℚ`-algebras to the coefficients of `exp_F` gives the exponential of `F.map f`. -/
@[simp]
theorem map_exp {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    F.exp.map f = (F.map f).exp := by
  rw [exp, PowerSeries.map_substInvOfIsUnit f, exp]
  congr 1
  exact F.map_log f

/-- The formal exponential solves the invariant differential equation
`exp_F'(T) = F_X(0, exp_F(T))`. -/
theorem derivative_exp :
    PowerSeries.derivative F.exp =
      PowerSeries.subst F.exp
        (subst ![(0 : PowerSeries R), PowerSeries.X] (pderiv 0 F.toPowerSeries)) := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' F.constantCoeff_exp
  have hd : PowerSeries.subst F.exp F.invariantDifferential *
      PowerSeries.derivative F.exp = 1 := by
    rw [← F.derivative_log, ← PowerSeries.derivative_subst hsub, F.subst_exp_log]
    exact PowerSeries.derivative_X
  have hi := congrArg (PowerSeries.subst F.exp) F.invariantDifferential_mul_derivZeroX
  rw [PowerSeries.subst_mul hsub, PowerSeries.subst_one, derivZeroX_def] at hi
  calc
    PowerSeries.derivative F.exp =
        (PowerSeries.subst F.exp F.invariantDifferential *
          PowerSeries.subst F.exp
            (subst ![(0 : PowerSeries R), PowerSeries.X] (pderiv 0 F.toPowerSeries))) *
          PowerSeries.derivative F.exp := by rw [hi, one_mul]
    _ = _ := by rw [mul_right_comm, hd, one_mul]

/-- **A formal group law over a `ℚ`-algebra is strictly isomorphic to the additive one**
(Silverman IV.5.2): `F(X, Y) = exp_F(log_F(X) + log_F(Y))`. -/
theorem toPowerSeries_eq_subst_exp :
    F.toPowerSeries =
      PowerSeries.subst (PowerSeries.subst (X 0) F.log + PowerSeries.subst (X 1) F.log) F.exp := by
  rw [← subst_toPowerSeries_log,
    F.subst_subst_log_exp (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff)]

/-- **A formal group law over a `ℚ`-algebra is determined by its invariant differential**: the
invariant differential determines `log_F`, hence `exp_F`, and
`F(X, Y) = exp_F(log_F(X) + log_F(Y))`. -/
theorem invariantDifferential_injective :
    Function.Injective (invariantDifferential : FormalGroup R → PowerSeries R) := by
  intro F G h
  have hlog : F.log = G.log := by
    ext n
    rw [coeff_log, coeff_log, h]
  have hexp : F.exp = G.exp :=
    G.eq_exp_of_subst_log_eq_X (.of_constantCoeff_zero' F.constantCoeff_exp)
      (by rw [← hlog, subst_exp_log])
  refine FormalGroup.ext ?_
  rw [F.toPowerSeries_eq_subst_exp, G.toPowerSeries_eq_subst_exp, hlog, hexp]

/-- The logarithm, bundled as a homomorphism to the additive formal group. -/
noncomputable def logHom : TauCeti.FormalGroupHom F (𝔾ₐ (R := R)) where
  toPowerSeries := F.log
  zero_constantCoeff := F.constantCoeff_log
  hom := TauCeti.FormalGroupHom.hom_additive_iff.mpr
    F.subst_toPowerSeries_log

@[simp]
theorem logHom_toPowerSeries : F.logHom.toPowerSeries = F.log := (rfl)

/-- The normalized logarithm is a strict isomorphism from `F` to the additive formal group,
with the formal exponential as its inverse. -/
noncomputable def logIso : TauCeti.FormalGroupIso F (𝔾ₐ (R := R)) :=
  F.logHom.toIso (by simp)

/-- The exponential, bundled as a homomorphism from the additive formal group. -/
noncomputable def expHom : TauCeti.FormalGroupHom (𝔾ₐ (R := R)) F :=
  F.logIso.invHom

@[simp]
theorem expHom_toPowerSeries : F.expHom.toPowerSeries = F.exp := by
  simp only [expHom, logIso, TauCeti.FormalGroupHom.toIso_invHom_toPowerSeries,
    logHom, exp]

@[simp]
theorem logIso_toHom : F.logIso.toHom = F.logHom := by
  simp only [logIso, TauCeti.FormalGroupHom.toIso_toHom]

@[simp]
theorem logIso_invHom : F.logIso.invHom = F.expHom := (rfl)

instance : F.logIso.IsStrict where
  coeff_one := by simpa only [logIso_toHom, logHom_toPowerSeries] using F.coeff_one_log

variable {F} in
/-- A homomorphism to the additive group is its linear coefficient times the logarithm:
`f(X) = f'(0) · log_F(X)`. -/
theorem _root_.TauCeti.FormalGroupHom.toPowerSeries_eq_coeff_one_smul_log
    (f : TauCeti.FormalGroupHom F (𝔾ₐ (R := R))) :
    f.toPowerSeries = PowerSeries.coeff 1 f.toPowerSeries • F.log := by
  have h := TauCeti.FormalGroupHom.hom_additive_iff.mp f.hom
  obtain ⟨c, hc⟩ := F.subst_toPowerSeries_eq_add_iff.mp h
  have hc₁ := congrArg (PowerSeries.coeff 1) hc
  simp only [map_smul, coeff_one_log, smul_eq_mul, mul_one] at hc₁
  rwa [hc₁]

/-- A homomorphism to the additive group with linear coefficient one is the logarithm. -/
theorem eq_logHom_of_coeff_one (f : TauCeti.FormalGroupHom F (𝔾ₐ (R := R)))
    (hf : PowerSeries.coeff 1 f.toPowerSeries = 1) : f = F.logHom := by
  apply TauCeti.FormalGroupHom.ext
  rw [f.toPowerSeries_eq_coeff_one_smul_log, hf, one_smul, logHom_toPowerSeries]

/-- The logarithm is the unique strict isomorphism from `F` to the additive formal group. -/
theorem eq_logIso (f : TauCeti.FormalGroupIso F (𝔾ₐ (R := R))) [f.IsStrict] :
    f = F.logIso := by
  apply TauCeti.FormalGroupIso.ext
  simpa only [logIso_toHom] using
    F.eq_logHom_of_coeff_one f.toHom (TauCeti.FormalGroupIso.IsStrict.coeff_one (f := f))

/-! ### The logarithms of the additive and multiplicative formal group laws -/

/-- The logarithm of the additive formal group law is `log_{𝔾ₐ}(T) = T`. -/
@[simp]
theorem log_𝔾ₐ : (𝔾ₐ (R := R)).log = PowerSeries.X := by
  have : HasUniqueDiv R := .of_isTorsionFree ℚ R
  exact PowerSeries.derivative.ext (by simp) (by simp)

/-- The exponential of the additive formal group law is `exp_{𝔾ₐ}(T) = T`. -/
@[simp]
theorem exp_𝔾ₐ : (𝔾ₐ (R := R)).exp = PowerSeries.X := by
  simpa [PowerSeries.X_subst] using (𝔾ₐ (R := R)).subst_log_exp

/-- The logarithm of the multiplicative formal group law is the logarithm series
`log_{𝔾ₘ}(T) = log(1 + T) = T - T² / 2 + T³ / 3 - ⋯`. -/
@[simp]
theorem log_𝔾ₘ : (𝔾ₘ (R := R)).log = PowerSeries.log R := by
  have : HasUniqueDiv R := .of_isTorsionFree ℚ R
  exact PowerSeries.derivative.ext (by simp [PowerSeries.derivative_log]) (by simp)

/-- The exponential of the multiplicative formal group law is `exp_{𝔾ₘ}(T) = e^T - 1`. -/
@[simp]
theorem exp_𝔾ₘ : (𝔾ₘ (R := R)).exp = PowerSeries.exp R - 1 := by
  have hlog {Q : PowerSeries R} := (PowerSeries.log R).eq_substInvOfIsUnit_of_subst_eq_X (Q := Q)
    PowerSeries.constantCoeff_log (by simp)
  rw [hlog (PowerSeries.HasSubst.of_constantCoeff_zero' (𝔾ₘ (R := R)).constantCoeff_exp)
    (by rw [← log_𝔾ₘ, subst_exp_log]), hlog PowerSeries.HasSubst.exp_sub_one
    (PowerSeries.subst_log_exp_sub_one R)]

end FormalGroup
