/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import TauCeti.RingTheory.DeltaRing.PowerSeries
public import TauCeti.RingTheory.DeltaRing.WittVector

/-!
# The Breuil–Kisin `δ`-ring and its distinguished Eisenstein polynomials

For a perfect ring `k` of characteristic `p`, the Breuil–Kisin ring `𝔖 = W(k)⟦u⟧` carries the
`δ`-structure whose Frobenius applies the Witt vector Frobenius to the coefficients and sends `u`
to `u ^ p` (`TauCeti.instDeltaRingPowerSeriesWittVector`, an instance of
`TauCeti.DeltaRing.powerSeries`).

For a perfect field `k`, every Eisenstein polynomial `E ∈ W(k)[u]` at `(p)` of positive degree is
distinguished in `W(k)⟦u⟧` (`TauCeti.isDistinguished_coe_of_isEisensteinAt`): its constant
coefficient is `p` times a unit of `W(k)`, so `δ` of the constant coefficient is a unit, and a
power series is distinguished exactly when its constant coefficient is. Consequently
`p ∈ (E, φ(E))`, the condition `p ∈ I + φ(I) A` on the ideal `I = (E)` of the Breuil–Kisin prism.

The underlying general fact (`TauCeti.DeltaRing.isDistinguished_of_constantCoeff_eq_mul`) is that
over a `δ`-ring `A` with `p` in its Jacobson radical, a power series whose constant coefficient is
a unit multiple of `p` is distinguished.

## Main definitions

* `TauCeti.instDeltaRingPowerSeriesWittVector`: the `δ`-structure on `W(k)⟦u⟧`.

## Main results

* `TauCeti.frobenius_powerSeries_wittVector`, `TauCeti.frobenius_X_powerSeries_wittVector`: its
  Frobenius `∑ aₙ uⁿ ↦ ∑ σ(aₙ) u ^ (p n)` and `φ(u) = u ^ p`.
* `TauCeti.isDistinguished_coe_of_isEisensteinAt`: Eisenstein polynomials are distinguished.
* `TauCeti.natCast_mem_span_frobenius_of_isEisensteinAt`: `p ∈ (E, φ(E))`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 2.20 (4).
-/

public section

noncomputable section

open scoped PowerSeries

namespace TauCeti

namespace DeltaRing

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]

/-- Over a `δ`-ring `A` on which `p` is a nonzerodivisor and lies in the Jacobson radical, a power
series whose constant coefficient is a unit multiple of `p` is distinguished for
`TauCeti.DeltaRing.powerSeries`. -/
theorem isDistinguished_of_constantCoeff_eq_mul (hA : IsRegular (p : A))
    (hpJ : (p : A) ∈ Ring.jacobson A) {f : A⟦X⟧} {u : A} (hu : IsUnit u)
    (hf : PowerSeries.constantCoeff f = u * p) :
    letI := powerSeries p A hA
    IsDistinguished p f := by
  rw [isDistinguished_powerSeries_iff, hf]
  exact (isDistinguished_natCast_self hpJ).unit_mul hu hpJ

end DeltaRing

open DeltaRing

section PerfectRing

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- `p` is a nonzerodivisor on `W(k)`. -/
theorem isRegular_natCast_wittVector : IsRegular (p : WittVector p k) :=
  isRegular_iff_mem_nonZeroDivisors.mpr WittVector.p_mem_nonZeroDivisors

/-- The `δ`-structure on the Breuil–Kisin ring `W(k)⟦u⟧`, whose Frobenius applies the Witt vector
Frobenius to the coefficients and sends `u` to `u ^ p`. -/
noncomputable instance instDeltaRingPowerSeriesWittVector : DeltaRing p (WittVector p k)⟦X⟧ :=
  powerSeries p _ isRegular_natCast_wittVector

/-- The Frobenius of `W(k)⟦u⟧` is `∑ aₙ uⁿ ↦ ∑ σ(aₙ) u ^ (p n)`, for the Witt vector
Frobenius `σ`. -/
theorem frobenius_powerSeries_wittVector :
    frobenius p (WittVector p k)⟦X⟧ =
      (PowerSeries.map WittVector.frobenius).comp
        (PowerSeries.expand p hp.out.ne_zero :
          (WittVector p k)⟦X⟧ →ₐ[WittVector p k] (WittVector p k)⟦X⟧) := by
  rw [← frobenius_wittVector]
  exact frobenius_powerSeries isRegular_natCast_wittVector

/-- The Frobenius of `W(k)⟦u⟧` sends `u` to `u ^ p`. -/
@[simp]
theorem frobenius_X_powerSeries_wittVector :
    frobenius p (WittVector p k)⟦X⟧ PowerSeries.X = PowerSeries.X ^ p :=
  frobenius_X_powerSeries isRegular_natCast_wittVector

/-- In `W(k)⟦u⟧`, `δ u = 0`. -/
@[simp]
theorem delta_X_powerSeries_wittVector :
    delta p (PowerSeries.X : (WittVector p k)⟦X⟧) = 0 :=
  delta_X_powerSeries isRegular_natCast_wittVector

/-- The constants `W(k) → W(k)⟦u⟧` form a `δ`-map. -/
theorem isDeltaMap_C_powerSeries_wittVector :
    IsDeltaMap p (PowerSeries.C (R := WittVector p k)) :=
  isDeltaMap_C_powerSeries isRegular_natCast_wittVector

/-- The constant coefficient `W(k)⟦u⟧ → W(k)` is a `δ`-map. -/
theorem isDeltaMap_constantCoeff_powerSeries_wittVector :
    IsDeltaMap p (PowerSeries.constantCoeff (R := WittVector p k)) :=
  isDeltaMap_constantCoeff_powerSeries isRegular_natCast_wittVector

end PerfectRing

section PerfectField

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

/-- In `W(k)` for a perfect field `k`, an element of `(p)` outside `(p) ^ 2` is `p` times a
unit. -/
private theorem exists_isUnit_eq_mul_of_mem {c : WittVector p k}
    (hc : c ∈ Ideal.span {(p : WittVector p k)})
    (hc₂ : c ∉ Ideal.span {(p : WittVector p k)} ^ 2) :
    ∃ u : WittVector p k, IsUnit u ∧ c = u * p := by
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact hc₂ (Ideal.zero_mem _)
  obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' c hc₀
  have hnu : ¬IsUnit (p : WittVector p k) := (WittVector.irreducible p).not_isUnit
  rcases m with _ | _ | m
  · rw [pow_zero, one_mul, Ideal.mem_span_singleton] at hc
    exact (hnu (isUnit_of_dvd_unit hc b.isUnit)).elim
  · exact ⟨b, b.isUnit, by rw [pow_one, mul_comm]⟩
  · refine (hc₂ ?_).elim
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _

/-- In `W(k)` for a perfect field `k`, `p` lies in the Jacobson radical. -/
private theorem natCast_mem_jacobson_wittVector :
    (p : WittVector p k) ∈ Ring.jacobson (WittVector p k) := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact (IsLocalRing.mem_maximalIdeal _).2 (WittVector.irreducible p).not_isUnit

/-- **Eisenstein polynomials are distinguished.** For a perfect field `k` of characteristic `p`,
an Eisenstein polynomial `E ∈ W(k)[u]` at `(p)` of positive degree is distinguished in the
Breuil–Kisin `δ`-ring `W(k)⟦u⟧`: its constant coefficient is `p` times a unit. -/
theorem isDistinguished_coe_of_isEisensteinAt {E : Polynomial (WittVector p k)}
    (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree) :
    IsDistinguished p (E : (WittVector p k)⟦X⟧) := by
  obtain ⟨u, hu, hcu⟩ := exists_isUnit_eq_mul_of_mem (hE.mem hE₀) hE.notMem
  exact isDistinguished_of_constantCoeff_eq_mul isRegular_natCast_wittVector
    natCast_mem_jacobson_wittVector hu (by rw [Polynomial.constantCoeff_coe, hcu])

/-- For an Eisenstein polynomial `E` of positive degree over `W(k)`, `p ∈ (E, φ(E))` in the
Breuil–Kisin `δ`-ring `W(k)⟦u⟧`: the condition `p ∈ I + φ(I) A` for `I = (E)`. -/
theorem natCast_mem_span_frobenius_of_isEisensteinAt {E : Polynomial (WittVector p k)}
    (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree) :
    (p : (WittVector p k)⟦X⟧) ∈
      Ideal.span {(E : (WittVector p k)⟦X⟧), frobenius p (WittVector p k)⟦X⟧ E} :=
  (isDistinguished_coe_of_isEisensteinAt hE hE₀).natCast_mem_span_frobenius

end PerfectField

end TauCeti
