/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.NumberTheory.Padics.CyclotomicPowerSeries
public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.DeltaRing.Distinguished
public import TauCeti.RingTheory.PowerSeries.Frobenius.Basis
import TauCeti.RingTheory.PowerSeries.Dvd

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

Modulo `p` the claim is the identity `(∑ bₙ Xⁿ) ^ p = ∑ bₙ ^ p X ^ (p n)` in characteristic `p`
(Mathlib's `PowerSeries.map_frobenius_expand`).

This Frobenius lift is not surjective: `X` is not in its image
(`PowerSeries.X_notMem_range_map_comp_expand`), so the Breuil–Kisin prism is not perfect.

For prime `p`, the substitution `(1 + X) ^ p - 1` reduces to `X ^ p` modulo `p`.
Thus `PowerSeries.natCast_dvd_frobeniusSubst_map_sub_pow` gives the cyclotomic
congruence over any commutative ring with a coefficient Frobenius lift. Over a
`ℤ_[p]`-algebra this proves `TauCeti.DeltaRing.IsFrobeniusLift.cyclotomicFrobenius`.

When `A` is a `δ`-ring on which `p` is a nonzerodivisor, so is `A⟦X⟧`, and the Frobenius lift
built from the Frobenius of `A` is the Frobenius of a `δ`-structure on `A⟦X⟧`
(`TauCeti.DeltaRing.powerSeries`). For it the constants `A → A⟦X⟧` and the constant coefficient
`A⟦X⟧ → A` are `δ`-maps and `δ X = 0`. Since a power series is a unit exactly when its constant
coefficient is, a power series is distinguished exactly when its constant coefficient is
(`TauCeti.DeltaRing.isDistinguished_powerSeries_iff`). In particular, if moreover `p` lies in the
Jacobson radical of `A`, a power series whose constant coefficient is a unit multiple of `p` is
distinguished (`TauCeti.DeltaRing.isDistinguished_of_constantCoeff_eq_mul`).

## Main definitions

* `TauCeti.DeltaRing.powerSeries`: the `δ`-structure on `A⟦X⟧` with `φ(X) = X ^ p`.

## Main results

* `TauCeti.DeltaRing.IsFrobeniusLift.powerSeries`: `∑ aₙ Xⁿ ↦ ∑ σ(aₙ) X ^ (p n)` lifts
  Frobenius.
* `PowerSeries.natCast_dvd_frobeniusSubst_map_sub_pow` gives the cyclotomic congruence
  for a Frobenius lift on any commutative ring.
* `TauCeti.DeltaRing.IsFrobeniusLift.cyclotomicFrobenius`: the cyclotomic Frobenius lifts
  Frobenius.
* `TauCeti.DeltaRing.frobenius_powerSeries`, `TauCeti.DeltaRing.delta_X_powerSeries`: the
  Frobenius of `TauCeti.DeltaRing.powerSeries` and `δ X = 0`.
* `TauCeti.DeltaRing.isDeltaMap_C_powerSeries`,
  `TauCeti.DeltaRing.isDeltaMap_constantCoeff_powerSeries`: constants and the constant coefficient
  are `δ`-maps.
* `TauCeti.DeltaRing.isDistinguished_powerSeries_iff`,
  `TauCeti.DeltaRing.isDistinguished_of_constantCoeff_eq_mul`: distinguished power series.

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
      ((PowerSeries.map σ).comp (PowerSeries.expand p hp.out.ne_zero : A⟦X⟧ →ₐ[A] A⟦X⟧)) := by
  by_cases hu : IsUnit (p : A)
  · exact ⟨fun f ↦ (map_natCast (PowerSeries.C (R := A)) p ▸ hu.map PowerSeries.C).dvd⟩
  have := CharP.quotient A p hu
  set q := Ideal.Quotient.mk (Ideal.span {(p : A)})
  have hq : q.comp σ = (_root_.frobenius _ p).comp q :=
    RingHom.ext fun a ↦ by simpa [q, frobenius_def] using hσ.mk_eq a
  -- Modulo `p`, `φ f` is `(f mod p) ^ p` by Mathlib's `PowerSeries.map_frobenius_expand`.
  have hp₀ : p ≠ 0 := hp.out.ne_zero
  refine isFrobeniusLift_of_map_mk_eq_pow fun f ↦ ?_
  calc
    PowerSeries.map q ((PowerSeries.map σ).comp (PowerSeries.expand p hp₀ : A⟦X⟧ →ₐ[A] A⟦X⟧) f) =
        PowerSeries.map (_root_.frobenius _ p)
          (PowerSeries.map q (PowerSeries.expand p hp₀ f)) := by
      rw [← RingHom.comp_apply (PowerSeries.map (_root_.frobenius _ p)), ← PowerSeries.map_comp,
        ← hq, PowerSeries.map_comp]
      simp
    _ = PowerSeries.map q f ^ p := by
      rw [PowerSeries.map_expand, PowerSeries.map_frobenius_expand]

open PowerSeries in
/-- For prime `p` and a coefficient Frobenius lift `σ`, substituting `(1 + X) ^ p - 1`
into `map σ f` gives `f ^ p` modulo `p`. -/
theorem _root_.PowerSeries.natCast_dvd_frobeniusSubst_map_sub_pow {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] (σ : R →+* R) (hσ : IsFrobeniusLift p σ)
    (f : R⟦X⟧) : (p : R⟦X⟧) ∣ frobeniusSubst R p (map σ f) - f ^ p := by
  have hp₀ : (p : R ⧸ Ideal.span {(p : R)}) = 0 := by
    simpa using Ideal.Quotient.mk_singleton_self (p : R)
  have hd := hσ.powerSeries.dvd_sub_pow f
  rw [RingHom.comp_apply, AlgHom.coe_toRingHom, map_expand] at hd
  rw [← map_natCast C, C_dvd_iff_map_mk_eq_zero, map_sub] at hd ⊢
  rwa [map_frobeniusSubst, frobeniusSubst_eq_expand p hp₀, ← map_expand]

/-- If `σ` is a Frobenius lift on a `ℤ_[p]`-algebra `O`, then the cyclotomic Frobenius
`f ↦ f^σ((1 + X) ^ p - 1)` is a Frobenius lift on `O⟦X⟧`. -/
theorem IsFrobeniusLift.cyclotomicFrobenius {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    {σ : O →ₐ[ℤ_[p]] O} (hσ : IsFrobeniusLift p (σ : O →+* O)) :
    IsFrobeniusLift p (TauCeti.cyclotomicFrobenius p σ) := by
  refine ⟨fun f ↦ ?_⟩
  rw [cyclotomicFrobenius_apply, ← PowerSeries.frobeniusSubst_apply]
  exact PowerSeries.natCast_dvd_frobeniusSubst_map_sub_pow p _ hσ f

variable [DeltaRing p A]

variable (p A) in
/-- **The `δ`-structure on power series** over a `δ`-ring `A` on which `p` is a nonzerodivisor:
its Frobenius applies the Frobenius of `A` to the coefficients and sends `X` to `X ^ p`, so
`∑ aₙ Xⁿ ↦ ∑ φ(aₙ) X ^ (p n)`. -/
@[instance_reducible]
noncomputable def powerSeries (hA : IsRegular (p : A)) : DeltaRing p A⟦X⟧ :=
  ofFrobeniusLift (PowerSeries.isRegular_natCast_iff.mpr hA) _
    (isFrobeniusLift_frobenius p A).powerSeries

variable (hA : IsRegular (p : A))

/-- The Frobenius of `TauCeti.DeltaRing.powerSeries` applies the Frobenius of `A` to the
coefficients and substitutes `X ^ p` for `X`. -/
theorem frobenius_powerSeries :
    letI := powerSeries p A hA
    frobenius p A⟦X⟧ =
      (PowerSeries.map (frobenius p A)).comp
        (PowerSeries.expand p hp.out.ne_zero : A⟦X⟧ →ₐ[A] A⟦X⟧) :=
  frobenius_ofFrobeniusLift _ _ _

/-- The Frobenius of `TauCeti.DeltaRing.powerSeries` sends `X` to `X ^ p`. -/
theorem frobenius_X_powerSeries :
    letI := powerSeries p A hA
    frobenius p A⟦X⟧ PowerSeries.X = PowerSeries.X ^ p := by
  rw [frobenius_powerSeries hA]
  simp

/-- For `TauCeti.DeltaRing.powerSeries`, `δ X = 0`. -/
theorem delta_X_powerSeries :
    letI := powerSeries p A hA
    delta p (PowerSeries.X : A⟦X⟧) = 0 := by
  apply (PowerSeries.isRegular_natCast_iff.mpr hA).left
  dsimp only
  rw [mul_zero, natCast_mul_delta_ofFrobeniusLift, ← frobenius_powerSeries hA,
    frobenius_X_powerSeries, sub_self]

/-- The constants `A → A⟦X⟧` form a `δ`-map for `TauCeti.DeltaRing.powerSeries`. -/
theorem isDeltaMap_C_powerSeries :
    letI := powerSeries p A hA
    IsDeltaMap p (PowerSeries.C (R := A)) := by
  let := powerSeries p A hA
  rw [isDeltaMap_iff_comp_frobenius (PowerSeries.isRegular_natCast_iff.mpr hA),
    frobenius_powerSeries]
  ext a : 1
  simp [PowerSeries.expand_C]

/-- The constant coefficient `A⟦X⟧ → A` is a `δ`-map for `TauCeti.DeltaRing.powerSeries`. -/
theorem isDeltaMap_constantCoeff_powerSeries :
    letI := powerSeries p A hA
    IsDeltaMap p (PowerSeries.constantCoeff (R := A)) := by
  let := powerSeries p A hA
  rw [isDeltaMap_iff_comp_frobenius hA, frobenius_powerSeries]
  ext f : 1
  simpa using PowerSeries.coeff_map (frobenius p A) 0 (PowerSeries.expand p hp.out.ne_zero f)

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
  rw [isDistinguished_iff, isDistinguished_iff, PowerSeries.isUnit_iff_constantCoeff,
    constantCoeff_delta_powerSeries]

/-- Over a `δ`-ring `A` on which `p` is a nonzerodivisor and lies in the Jacobson radical, a power
series whose constant coefficient is a unit multiple of `p` is distinguished for
`TauCeti.DeltaRing.powerSeries`. -/
theorem isDistinguished_of_constantCoeff_eq_mul (hpJ : (p : A) ∈ Ring.jacobson A) {f : A⟦X⟧}
    {u : A} (hu : IsUnit u) (hf : PowerSeries.constantCoeff f = u * p) :
    letI := powerSeries p A hA
    IsDistinguished p f := by
  rw [isDistinguished_powerSeries_iff, hf]
  exact (isDistinguished_natCast_self hpJ).unit_mul hu hpJ

end TauCeti.DeltaRing
