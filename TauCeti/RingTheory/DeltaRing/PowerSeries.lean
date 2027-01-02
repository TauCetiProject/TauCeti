/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.NumberTheory.Padics.CyclotomicPowerSeries
public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.DeltaRing.Distinguished
public import TauCeti.RingTheory.DeltaRing.MvPowerSeries
public import TauCeti.RingTheory.PowerSeries.Frobenius.Basis
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.DeltaRing.QDividedPower
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Frobenius lifts on power series rings

Let `σ` be a Frobenius lift on a commutative ring `A`, that is `σ a ≡ a ^ p` modulo `p`. Then the
ring endomorphism of `A⟦X⟧` that applies `σ` to the coefficients and substitutes `X ^ p` for `X`,

```text
∑ aₙ Xⁿ ↦ ∑ σ(aₙ) X ^ (p n),
```

is again a Frobenius lift (`TauCeti.DeltaRing.IsFrobeniusLift.powerSeries`). For `A = W(k)` with
`k` perfect of characteristic `p` and `σ` the Witt-vector Frobenius, this is the Frobenius of the
Breuil–Kisin ring `𝔖 = W(k)⟦u⟧`, with `φ(u) = u ^ p`.

This is the case `g = X ^ p` of the congruence `f^σ(g) ≡ f ^ p` modulo `p`, which holds for every
series `g ≡ X ^ p` that can be substituted (`PowerSeries.natCast_dvd_pow_sub_subst_map`); here
`f^σ` applies `σ` to the coefficients of `f`. An endomorphism of `A⟦X⟧` is also a Frobenius lift
once it reduces to the `p`-th power map in `(A ⧸ p)⟦X⟧`
(`TauCeti.DeltaRing.isFrobeniusLift_of_map_mk_eq_pow`).

This Frobenius lift is not surjective: `X` is not in its image
(`PowerSeries.X_notMem_range_map_comp_expand`), so the Breuil–Kisin prism is not perfect.

Substituting `(1 + X) ^ p - 1` instead of `X ^ p` gives another Frobenius lift
`f ↦ f^σ((1 + X) ^ p - 1)` on `A⟦X⟧`, where `f^σ` applies `σ` to the coefficients
(`TauCeti.DeltaRing.IsFrobeniusLift.frobeniusSubst`): modulo `p`, `(1 + X) ^ p - 1` is `X ^ p`, so
the two agree. If `A` is a `ℤ_[p]`-algebra and `σ` is `ℤ_[p]`-linear, this is the cyclotomic
Frobenius `TauCeti.cyclotomicFrobenius p σ`
(`TauCeti.DeltaRing.IsFrobeniusLift.cyclotomicFrobenius`).

When `A` is a `δ`-ring on which `p` is a nonzerodivisor, so is `A⟦X⟧`, and the Frobenius lift
built from the Frobenius of `A` is the Frobenius of a `δ`-structure on `A⟦X⟧`
(`TauCeti.DeltaRing.powerSeries`), the case of one variable of `TauCeti.DeltaRing.mvPowerSeries`.
For it the constants `A → A⟦X⟧` and the constant coefficient `A⟦X⟧ → A` are `δ`-maps and `δ X = 0`.
Since a power series is a unit exactly when its constant coefficient is, a power series is
distinguished exactly when its constant coefficient is
(`TauCeti.DeltaRing.isDistinguished_powerSeries_iff`). In particular, if moreover `p` lies in the
Jacobson radical of `A`, a power series whose constant coefficient is a unit multiple of `p` is
distinguished (`TauCeti.DeltaRing.isDistinguished_of_constantCoeff_eq_mul`).

Substituting `(1 + X) ^ p - 1` instead gives a second `δ`-structure on `A⟦X⟧`
(`TauCeti.DeltaRing.powerSeriesOneAddX`). With `q = 1 + X` it is the one with `φ(q) = q ^ p`, or
`δ q = 0`, on `A⟦q - 1⟧`; the constants and `q ↦ 1` are again `δ`-maps, and a power series is again
distinguished exactly when its constant coefficient is.

## Main definitions

* `TauCeti.DeltaRing.powerSeries`: the `δ`-structure on `A⟦X⟧` with `φ(X) = X ^ p`.
* `TauCeti.DeltaRing.powerSeriesOneAddX`: the `δ`-structure on `A⟦X⟧` with
  `φ(1 + X) = (1 + X) ^ p`.

## Main results

* `TauCeti.DeltaRing.IsFrobeniusLift.powerSeries`: `∑ aₙ Xⁿ ↦ ∑ σ(aₙ) X ^ (p n)` lifts
  Frobenius.
* `TauCeti.DeltaRing.IsFrobeniusLift.frobeniusSubst`: `f ↦ f^σ((1 + X) ^ p - 1)` lifts Frobenius.
* `TauCeti.DeltaRing.IsFrobeniusLift.cyclotomicFrobenius`: the cyclotomic Frobenius lifts
  Frobenius.
* `TauCeti.DeltaRing.frobenius_X_of_delta_one_add_X_eq_zero`,
  `TauCeti.DeltaRing.frobenius_monomial_of_delta_one_add_X_eq_zero`,
  `TauCeti.DeltaRing.X_pow_dvd_frobenius_of_delta_one_add_X_eq_zero`: for any `δ`-structure on
  `A⟦X⟧` with `δ q = 0`, where `q = 1 + X`, one has `φ(X) = X [p]_q` and
  `φ(a X ^ n) = φ(a) X ^ n [p]_q ^ n`, and `φ` preserves the ideals `(X ^ n)`.
* `TauCeti.DeltaRing.frobenius_powerSeries`, `TauCeti.DeltaRing.delta_X_powerSeries`: the
  Frobenius of `TauCeti.DeltaRing.powerSeries` and `δ X = 0`.
* `TauCeti.DeltaRing.isDeltaMap_C_powerSeries`,
  `TauCeti.DeltaRing.isDeltaMap_constantCoeff_powerSeries`: constants and the constant coefficient
  are `δ`-maps.
* `TauCeti.DeltaRing.frobenius_powerSeriesOneAddX`,
  `TauCeti.DeltaRing.frobenius_one_add_X_powerSeriesOneAddX`,
  `TauCeti.DeltaRing.delta_one_add_X_powerSeriesOneAddX`,
  `TauCeti.DeltaRing.isDeltaMap_C_powerSeriesOneAddX`,
  `TauCeti.DeltaRing.isDeltaMap_algebraMap_powerSeriesOneAddX`,
  `TauCeti.DeltaRing.isDeltaMap_constantCoeff_powerSeriesOneAddX`,
  `TauCeti.DeltaRing.constantCoeff_delta_powerSeriesOneAddX`: the same for
  `TauCeti.DeltaRing.powerSeriesOneAddX`, with `δ (1 + X) = 0`.
* `TauCeti.DeltaRing.isDeltaMap_map_powerSeries`: applying a `δ`-map to the coefficients is a
  `δ`-map, for `δ`-structures on the power series rings that extend those of the coefficients and
  satisfy `δ (1 + X) = 0`.
* `TauCeti.DeltaRing.isDistinguished_powerSeries_iff`,
  `TauCeti.DeltaRing.isDistinguished_powerSeriesOneAddX_iff`,
  `TauCeti.DeltaRing.isDistinguished_of_constantCoeff_eq_mul`: distinguished power series.
* `TauCeti.DeltaRing.not_isPerfect_powerSeries`,
  `TauCeti.DeltaRing.not_isPerfect_powerSeriesOneAddX`: neither `δ`-structure is perfect, since
  `X` is not in the image of the Frobenius; for the second, `p` must not be a unit.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 2.20 (4).
-/

public section

open scoped PowerSeries

namespace TauCeti.DeltaRing

variable {p : ℕ} {A : Type*} [CommRing A]

/-- An endomorphism `φ` of `A⟦X⟧` is a Frobenius lift if it reduces to the `p`-th power map in
`(A ⧸ p)⟦X⟧`. -/
theorem isFrobeniusLift_of_map_mk_eq_pow {φ : A⟦X⟧ →+* A⟦X⟧}
    (h : ∀ f, PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : A)})) (φ f) =
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : A)})) f ^ p) :
    IsFrobeniusLift p φ :=
  (isFrobeniusLift_iff φ).mpr fun f ↦ by
    rw [← map_natCast PowerSeries.C, PowerSeries.C_dvd_iff_map_mk_eq_zero, map_sub, map_pow, h,
      sub_self]

variable [hp : Fact p.Prime]

/-- If `σ` is a Frobenius lift on `A`, then `∑ aₙ Xⁿ ↦ ∑ σ(aₙ) X ^ (p n)` is a Frobenius lift on
`A⟦X⟧`. -/
theorem IsFrobeniusLift.powerSeries {σ : A →+* A} (hσ : IsFrobeniusLift p σ) :
    IsFrobeniusLift p
      ((PowerSeries.map σ).comp (PowerSeries.expand p hp.out.ne_zero : A⟦X⟧ →ₐ[A] A⟦X⟧)) :=
  -- `PowerSeries.map` and `PowerSeries.expand` are the operations of `MvPowerSeries Unit A` by
  -- definition.
  hσ.mvPowerSeries

/-- If `σ` is a Frobenius lift on `A`, then `f ↦ f^σ((1 + X) ^ p - 1)` is a Frobenius lift on
`A⟦X⟧`. -/
theorem IsFrobeniusLift.frobeniusSubst {σ : A →+* A} (hσ : IsFrobeniusLift p σ) :
    IsFrobeniusLift p ((PowerSeries.frobeniusSubst A p : A⟦X⟧ →+* A⟦X⟧).comp
      (PowerSeries.map σ)) := by
  refine (isFrobeniusLift_iff _).mpr fun f ↦ ?_
  -- Modulo `p`, `(1 + X) ^ p - 1` is `X ^ p`.
  have hX := PowerSeries.natCast_dvd_frobeniusSubst_sub_expand p (PowerSeries.X : A⟦X⟧)
  simpa [PowerSeries.frobeniusSubst_apply, dvd_sub_comm] using
    PowerSeries.natCast_dvd_pow_sub_subst_map p ((isFrobeniusLift_iff σ).mp hσ)
      (PowerSeries.hasSubst_one_add_X_pow_sub_one p) (by simpa using hX) f

/-- If `σ` is a Frobenius lift on a `ℤ_[p]`-algebra `O`, then the cyclotomic Frobenius
`f ↦ f^σ((1 + X) ^ p - 1)` is a Frobenius lift on `O⟦X⟧`. -/
theorem IsFrobeniusLift.cyclotomicFrobenius {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    {σ : O →ₐ[ℤ_[p]] O} (hσ : IsFrobeniusLift p (σ : O →+* O)) :
    IsFrobeniusLift p (TauCeti.cyclotomicFrobenius p σ) := by
  rw [cyclotomicFrobenius_eq_frobeniusSubst_comp_map]
  exact hσ.frobeniusSubst

section DeltaOneAddX

variable [DeltaRing p A⟦X⟧] (hq : delta p (1 + PowerSeries.X : A⟦X⟧) = 0)
include hq

/-- For a `δ`-structure on `A⟦X⟧` with `δ q = 0`, where `q = 1 + X`, the Frobenius sends `X = q - 1`
to `X [p]_q`. -/
theorem frobenius_X_of_delta_one_add_X_eq_zero :
    frobenius p A⟦X⟧ PowerSeries.X = PowerSeries.X * QCrys.qInteger (1 + PowerSeries.X) p := by
  simpa [mul_comm] using QCrys.frobenius_sub_one_of_delta_eq_zero hq

/-- For a `δ`-structure on `A⟦X⟧` with `δ q = 0`, where `q = 1 + X`, the Frobenius sends `a X ^ n`
to `φ(a) X ^ n [p]_q ^ n`. -/
theorem frobenius_monomial_of_delta_one_add_X_eq_zero (n : ℕ) (a : A) :
    frobenius p A⟦X⟧ (PowerSeries.monomial n a) = frobenius p A⟦X⟧ (PowerSeries.C a) *
      PowerSeries.X ^ n * QCrys.qInteger (1 + PowerSeries.X) p ^ n := by
  rw [PowerSeries.monomial_eq_C_mul_X_pow, map_mul, map_pow,
    frobenius_X_of_delta_one_add_X_eq_zero hq, mul_pow, mul_assoc]

/-- For a `δ`-structure on `A⟦X⟧` with `δ (1 + X) = 0`, the Frobenius preserves the ideals
`(X ^ n)`. -/
theorem X_pow_dvd_frobenius_of_delta_one_add_X_eq_zero {n : ℕ} {f : A⟦X⟧}
    (hf : PowerSeries.X ^ n ∣ f) : PowerSeries.X ^ n ∣ frobenius p A⟦X⟧ f := by
  simpa using QCrys.sub_one_pow_dvd_frobenius_of_delta_eq_zero hq (n := n) (x := f)
    (by simpa using hf)

end DeltaOneAddX

variable [DeltaRing p A]

variable (p A) in
/-- **The `δ`-structure on power series** over a `δ`-ring `A` on which `p` is a nonzerodivisor:
its Frobenius applies the Frobenius of `A` to the coefficients and sends `X` to `X ^ p`, so
`∑ aₙ Xⁿ ↦ ∑ φ(aₙ) X ^ (p n)`. -/
@[instance_reducible]
noncomputable def powerSeries (hA : IsRegular (p : A)) : DeltaRing p A⟦X⟧ :=
  mvPowerSeries p Unit A hA

variable (hA : IsRegular (p : A))

/-- The Frobenius of `TauCeti.DeltaRing.powerSeries` applies the Frobenius of `A` to the
coefficients and substitutes `X ^ p` for `X`. -/
theorem frobenius_powerSeries :
    letI := powerSeries p A hA
    frobenius p A⟦X⟧ =
      (PowerSeries.map (frobenius p A)).comp
        (PowerSeries.expand p hp.out.ne_zero : A⟦X⟧ →ₐ[A] A⟦X⟧) :=
  -- `PowerSeries.map` and `PowerSeries.expand` are the operations of `MvPowerSeries Unit A` by
  -- definition.
  frobenius_mvPowerSeries hA

/-- The Frobenius of `TauCeti.DeltaRing.powerSeries` sends `X` to `X ^ p`. -/
theorem frobenius_X_powerSeries :
    letI := powerSeries p A hA
    frobenius p A⟦X⟧ PowerSeries.X = PowerSeries.X ^ p := by
  rw [frobenius_powerSeries hA]
  simp

/-- For `TauCeti.DeltaRing.powerSeries`, `δ X = 0`. -/
theorem delta_X_powerSeries :
    letI := powerSeries p A hA
    delta p (PowerSeries.X : A⟦X⟧) = 0 :=
  -- `PowerSeries.X` is the variable of `MvPowerSeries Unit A` by definition.
  delta_X_mvPowerSeries hA ()

/-- The constants `A → A⟦X⟧` form a `δ`-map for `TauCeti.DeltaRing.powerSeries`. -/
theorem isDeltaMap_C_powerSeries :
    letI := powerSeries p A hA
    IsDeltaMap p (PowerSeries.C (R := A)) :=
  -- `PowerSeries.C` is the constant map of `MvPowerSeries Unit A` by definition.
  isDeltaMap_C_mvPowerSeries hA

/-- The constant coefficient `A⟦X⟧ → A` is a `δ`-map for `TauCeti.DeltaRing.powerSeries`. -/
theorem isDeltaMap_constantCoeff_powerSeries :
    letI := powerSeries p A hA
    IsDeltaMap p (PowerSeries.constantCoeff (R := A)) :=
  -- `PowerSeries.constantCoeff` is `MvPowerSeries.constantCoeff` by definition.
  isDeltaMap_constantCoeff_mvPowerSeries hA

/-- For `TauCeti.DeltaRing.powerSeries`, the constant coefficient of `δ f` is `δ` of the constant
coefficient of `f`. -/
theorem constantCoeff_delta_powerSeries (f : A⟦X⟧) :
    letI := powerSeries p A hA
    PowerSeries.constantCoeff (delta p f) = delta p (PowerSeries.constantCoeff f) := by
  let := powerSeries p A hA
  exact (isDeltaMap_constantCoeff_powerSeries hA).map_delta f

/-- **Distinguished power series.** For `TauCeti.DeltaRing.powerSeries`, a power series is
distinguished exactly when its constant coefficient is: `δ f` is a unit exactly when its constant
coefficient `δ (f 0)` is. -/
theorem isDistinguished_powerSeries_iff (f : A⟦X⟧) :
    letI := powerSeries p A hA
    IsDistinguished p f ↔ IsDistinguished p (PowerSeries.constantCoeff f) := by
  let := powerSeries p A hA
  exact (isDistinguished_map_iff (isDeltaMap_constantCoeff_powerSeries hA)).symm

/-- Over a `δ`-ring `A` on which `p` is a nonzerodivisor and lies in the Jacobson radical, a power
series whose constant coefficient is a unit multiple of `p` is distinguished for
`TauCeti.DeltaRing.powerSeries`. -/
theorem isDistinguished_of_constantCoeff_eq_mul (hpJ : (p : A) ∈ Ring.jacobson A) {f : A⟦X⟧}
    {u : A} (hu : IsUnit u) (hf : PowerSeries.constantCoeff f = u * p) :
    letI := powerSeries p A hA
    IsDistinguished p f := by
  rw [isDistinguished_powerSeries_iff, hf]
  exact (isDistinguished_natCast_self hpJ).unit_mul hu hpJ

/-- **`TauCeti.DeltaRing.powerSeries` is not perfect**: `X` is not in the image of its Frobenius.
-/
theorem not_isPerfect_powerSeries [Nontrivial A] :
    letI := powerSeries p A hA
    ¬ IsPerfect p A⟦X⟧ := by
  let := powerSeries p A hA
  intro h
  refine PowerSeries.X_notMem_range_map_comp_expand (frobenius p A) hp.out.ne_zero hp.out.ne_one ?_
  rw [← frobenius_powerSeries hA]
  exact h.bijective.surjective _

variable (p A) in
/-- **The `q`-deformed `δ`-structure on power series** over a `δ`-ring `A` on which `p` is a
nonzerodivisor. With `q = 1 + X`, so that `A⟦X⟧ = A⟦q - 1⟧`, its Frobenius applies the Frobenius
of `A` to the coefficients and sends `q` to `q ^ p`. It extends the `δ`-structure of `A` by
`δ q = 0`. -/
@[instance_reducible]
noncomputable def powerSeriesOneAddX (hA : IsRegular (p : A)) : DeltaRing p A⟦X⟧ :=
  ofFrobeniusLift (PowerSeries.isRegular_natCast_iff.mpr hA) _
    (isFrobeniusLift_frobenius p A).frobeniusSubst

/-- The Frobenius of `TauCeti.DeltaRing.powerSeriesOneAddX` applies the Frobenius of `A` to the
coefficients and substitutes `(1 + X) ^ p - 1` for `X`. -/
theorem frobenius_powerSeriesOneAddX :
    letI := powerSeriesOneAddX p A hA
    frobenius p A⟦X⟧ = (PowerSeries.frobeniusSubst A p : A⟦X⟧ →+* A⟦X⟧).comp
      (PowerSeries.map (frobenius p A)) :=
  frobenius_ofFrobeniusLift _ _ _

/-- For `TauCeti.DeltaRing.powerSeriesOneAddX`, `φ(q) = q ^ p`, where `q = 1 + X`. -/
theorem frobenius_one_add_X_powerSeriesOneAddX :
    letI := powerSeriesOneAddX p A hA
    frobenius p A⟦X⟧ (1 + PowerSeries.X) = (1 + PowerSeries.X) ^ p := by
  rw [frobenius_powerSeriesOneAddX hA]
  simp

/-- For `TauCeti.DeltaRing.powerSeriesOneAddX`, `δ q = 0`, where `q = 1 + X`. -/
theorem delta_one_add_X_powerSeriesOneAddX :
    letI := powerSeriesOneAddX p A hA
    delta p (1 + PowerSeries.X : A⟦X⟧) = 0 := by
  let := powerSeriesOneAddX p A hA
  rw [← (PowerSeries.isRegular_natCast_iff.mpr hA).left.mul_left_eq_zero_iff, ← frobenius_sub_pow,
    frobenius_one_add_X_powerSeriesOneAddX, sub_self]

/-- The constants `A → A⟦X⟧` form a `δ`-map for `TauCeti.DeltaRing.powerSeriesOneAddX`. -/
theorem isDeltaMap_C_powerSeriesOneAddX :
    letI := powerSeriesOneAddX p A hA
    IsDeltaMap p (PowerSeries.C (R := A)) := by
  let := powerSeriesOneAddX p A hA
  rw [isDeltaMap_iff_comp_frobenius (PowerSeries.isRegular_natCast_iff.mpr hA),
    frobenius_powerSeriesOneAddX]
  ext a : 1
  simp

/-- If `A` is a `δ`-ring over `R`, then `R → A⟦X⟧` is a `δ`-map for
`TauCeti.DeltaRing.powerSeriesOneAddX`. -/
theorem isDeltaMap_algebraMap_powerSeriesOneAddX {R : Type*} [CommRing R] [DeltaRing p R]
    [Algebra R A] (hRA : IsDeltaMap p (algebraMap R A)) :
    letI := powerSeriesOneAddX p A hA
    IsDeltaMap p (algebraMap R A⟦X⟧) := by
  let := powerSeriesOneAddX p A hA
  rw [IsScalarTower.algebraMap_eq R A A⟦X⟧, PowerSeries.algebraMap_eq]
  exact (isDeltaMap_C_powerSeriesOneAddX hA).comp hRA

/-- The constant coefficient `A⟦X⟧ → A`, that is `q ↦ 1`, is a `δ`-map for
`TauCeti.DeltaRing.powerSeriesOneAddX`. -/
theorem isDeltaMap_constantCoeff_powerSeriesOneAddX :
    letI := powerSeriesOneAddX p A hA
    IsDeltaMap p (PowerSeries.constantCoeff (R := A)) := by
  let := powerSeriesOneAddX p A hA
  rw [isDeltaMap_iff_comp_frobenius hA, frobenius_powerSeriesOneAddX]
  ext f : 1
  simp

/-- For `TauCeti.DeltaRing.powerSeriesOneAddX`, the constant coefficient of `δ f` is `δ` of the
constant coefficient of `f`. -/
theorem constantCoeff_delta_powerSeriesOneAddX (f : A⟦X⟧) :
    letI := powerSeriesOneAddX p A hA
    PowerSeries.constantCoeff (delta p f) = delta p (PowerSeries.constantCoeff f) := by
  let := powerSeriesOneAddX p A hA
  exact (isDeltaMap_constantCoeff_powerSeriesOneAddX hA).map_delta f

/-- For `TauCeti.DeltaRing.powerSeriesOneAddX`, a power series is distinguished exactly when its
constant coefficient, its value at `q = 1`, is. -/
theorem isDistinguished_powerSeriesOneAddX_iff (f : A⟦X⟧) :
    letI := powerSeriesOneAddX p A hA
    IsDistinguished p f ↔ IsDistinguished p (PowerSeries.constantCoeff f) := by
  let := powerSeriesOneAddX p A hA
  exact (isDistinguished_map_iff (isDeltaMap_constantCoeff_powerSeriesOneAddX hA)).symm

/-- **`TauCeti.DeltaRing.powerSeriesOneAddX` is not perfect** when `p` is not a unit of `A`: the
linear coefficient of a Frobenius image is divisible by `p`, so `X` is not in the image. -/
theorem not_isPerfect_powerSeriesOneAddX (hpA : ¬ IsUnit (p : A)) :
    letI := powerSeriesOneAddX p A hA
    ¬ IsPerfect p A⟦X⟧ := by
  let := powerSeriesOneAddX p A hA
  intro h
  obtain ⟨f, hf⟩ := h.bijective.surjective PowerSeries.X
  rw [frobenius_powerSeriesOneAddX hA, RingHom.comp_apply, RingHom.coe_coe] at hf
  -- Modulo `p` the Frobenius image is a series in `X ^ p`, which has no linear term.
  have hdvd := PowerSeries.natCast_dvd_frobeniusSubst_sub_expand p
    (PowerSeries.map (frobenius p A) f)
  rw [hf, ← map_natCast PowerSeries.C, PowerSeries.C_dvd_iff_dvd_coeff] at hdvd
  refine hpA (isUnit_of_dvd_one ?_)
  simpa [PowerSeries.coeff_expand_of_not_dvd _ _ _ (Nat.dvd_one.not.mpr hp.out.ne_one)] using hdvd 1

omit hp in
/-- **Coefficientwise application of a `δ`-map `A → B` is a `δ`-map**, for any `δ`-structures on
`A⟦X⟧` and `B⟦X⟧` which extend those of `A` and `B` by `δ q = 0`, where `q = 1 + X`, for instance
`TauCeti.DeltaRing.powerSeriesOneAddX`. No continuity of these structures is assumed. -/
theorem isDeltaMap_map_powerSeries {B : Type*} [CommRing B] [DeltaRing p B] [DeltaRing p A⟦X⟧]
    [DeltaRing p B⟦X⟧] (hCA : IsDeltaMap p (PowerSeries.C (R := A)))
    (hCB : IsDeltaMap p (PowerSeries.C (R := B)))
    (hXA : delta p (1 + PowerSeries.X : A⟦X⟧) = 0) (hXB : delta p (1 + PowerSeries.X : B⟦X⟧) = 0)
    {f : A →+* B} (hf : IsDeltaMap p f) :
    IsDeltaMap p (PowerSeries.map f) := by
  -- `δ X` is a polynomial in `X` without constant term, the same for `A` and for `B`
  rw [add_comm, delta_add, delta_one, add_zero, add_eq_zero_iff_eq_neg] at hXA hXB
  -- `A⟦X⟧` is `MvPowerSeries Unit A` by definition, with the same `C`, `X` and `map`
  refine (isDeltaMap_mvPowerSeries_iff (σ := Unit) hCA (fun _ ↦ ?_)
    (J := Ideal.span {(PowerSeries.X : B⟦X⟧)}) (g := PowerSeries.map f) fun _ ↦ ?_).mpr
      ⟨?_, fun _ ↦ ?_⟩
  · exact hXA ▸ neg_mem (addCorrection_mem_of_mem_left _ (Ideal.subset_span ⟨(), rfl⟩))
  · exact (PowerSeries.map_X f).symm ▸ Ideal.mem_span_singleton_self _
  · have h : (PowerSeries.map f).comp PowerSeries.C = PowerSeries.C.comp f := by ext; simp
    exact h ▸ hCB.comp hf
  · -- only `X` has to be recognised as the variable of `PowerSeries`, for the `simp` lemmas below
    change PowerSeries.map f (delta p PowerSeries.X) = delta p (PowerSeries.map f PowerSeries.X)
    simp [hXA, hXB, map_addCorrection]

end TauCeti.DeltaRing
