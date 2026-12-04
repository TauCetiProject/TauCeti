/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.Domain
public import TauCeti.RingTheory.Prismatic.BreuilKisin.Basic
public import TauCeti.RingTheory.Prismatic.Orientation
public import TauCeti.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.PowerSeries.DerivedComplete
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DistinguishedQuotient
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.Polynomial.Eisenstein.LocalRing

/-!
# The Breuil–Kisin prism

For a perfect field `k` of characteristic `p` and an Eisenstein polynomial `E ∈ W(k)[u]` at `(p)`
of positive degree, `(W(k)⟦u⟧, (E))` is an oriented prism, the **Breuil–Kisin prism** (Bhatt and
Scholze, Example 2.20 (4) and Example 3.3; `TauCeti.Prism.breuilKisin`), with Frobenius
`φ(u) = u ^ p` on the `δ`-ring `W(k)⟦u⟧` of `TauCeti.instDeltaRingPowerSeriesWittVector`. The
prism conditions:

* `E` is a nonzerodivisor, since `W(k)⟦u⟧` is a domain and `E ≠ 0`, so `(E)` is invertible;
* `E` is distinguished (`TauCeti.isDistinguished_coe_of_isEisensteinAt`), so `p ∈ (E, φ(E))`;
* `W(k)⟦u⟧` is derived `(p, E)`-complete (`TauCeti.isDerivedComplete_powerSeries`), since
  `W(k)` is `p`-adically complete and the constant coefficient of `E` lies in `(p)`.

The general construction is `TauCeti.Prism.ofIsDistinguished`. The prism is transversal, hence
bounded: after scaling `E` by the inverse of its leading coefficient, a unit of `W(k)`, it is a
distinguished polynomial (`Polynomial.IsWeaklyEisensteinAt.isDistinguishedAt_C_mul`), so `p` is a
nonzerodivisor on `W(k)⟦u⟧ ⧸ (E)` by
`Polynomial.IsDistinguishedAt.isLeftRegular_algebraMap_quotient_span_coe`.

## Main definitions

* `TauCeti.Prism.breuilKisin`: the Breuil–Kisin prism `(W(k)⟦u⟧, (E))`.
* `TauCeti.Prism.Orientation.breuilKisin`: its orientation `E`.

## Main results

* `TauCeti.Prism.breuilKisin_ideal`: the ideal of the Breuil–Kisin prism is `(E)`.
* `TauCeti.Prism.isOrientable_breuilKisin`: it is orientable.
* `TauCeti.Prism.isTransversal_breuilKisin`, `TauCeti.Prism.isBounded_breuilKisin`: it is
  transversal (`p` is a nonzerodivisor on `W(k)⟦u⟧ ⧸ (E)`, by
  `TauCeti.isLeftRegular_natCast_quotient_span_coe_of_isEisensteinAt`), hence bounded.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 2.20 (4) and Example 3.3.
-/

public section

noncomputable section

open scoped PowerSeries

namespace TauCeti

open DeltaRing

section PerfectField

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {E : Polynomial (WittVector p k)}

variable (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree)

include hE in
omit hE₀ in
/-- `p` is a nonzerodivisor on `W(k)⟦u⟧ ⧸ (E)` for an Eisenstein polynomial `E` at `(p)` over a
perfect field `k`. -/
theorem isLeftRegular_natCast_quotient_span_coe_of_isEisensteinAt :
    IsLeftRegular (p : (WittVector p k)⟦X⟧ ⧸ Ideal.span {(E : (WittVector p k)⟦X⟧)}) := by
  have hE' : E.IsEisensteinAt (IsLocalRing.maximalIdeal (WittVector p k)) :=
    (WittVector.irreducible p (k := k)).maximalIdeal_eq ▸ hE
  obtain ⟨u, hu⟩ := hE'.isUnit_leadingCoeff
  have hF := hE.isWeaklyEisensteinAt.isDistinguishedAt_C_mul (u := ↑u⁻¹) (by simp [← hu])
  have hspan : Ideal.span {((Polynomial.C (↑u⁻¹ : WittVector p k) * E : Polynomial _) :
      (WittVector p k)⟦X⟧)} = Ideal.span {(E : (WittVector p k)⟦X⟧)} := by
    rw [Polynomial.coe_mul, Polynomial.coe_C, Ideal.span_singleton_mul_left_unit]
    exact (Units.isUnit _).map PowerSeries.C
  rw [← hspan, ← map_natCast (algebraMap (WittVector p k) _)]
  exact hF.isLeftRegular_algebraMap_quotient_span_coe WittVector.isRegular_natCast

namespace Prism

/-- **The Breuil–Kisin prism** `(W(k)⟦u⟧, (E))` for a perfect field `k` of characteristic `p`
and an Eisenstein polynomial `E` at `(p)` of positive degree (Bhatt and Scholze,
Example 2.20 (4)). -/
def breuilKisin : Prism p (WittVector p k)⟦X⟧ :=
  ofIsDistinguished (Polynomial.isRegular_coe_of_ne_zero (Polynomial.ne_zero_of_natDegree_gt hE₀))
    (isDistinguished_coe_of_isEisensteinAt hE hE₀)
    (isDerivedComplete_powerSeries p (by rw [Polynomial.constantCoeff_coe]; exact hE.mem hE₀))

/-- The ideal of the Breuil–Kisin prism is `(E)`. -/
@[simp]
theorem breuilKisin_ideal :
    (breuilKisin hE hE₀).ideal = Ideal.span {(E : (WittVector p k)⟦X⟧)} :=
  ofIsDistinguished_ideal _ _ _

/-- The orientation `E` of the Breuil–Kisin prism. -/
def Orientation.breuilKisin : Orientation (breuilKisin hE hE₀) :=
  Orientation.ofIsDistinguished _ _ _

@[simp]
theorem Orientation.breuilKisin_gen :
    (Orientation.breuilKisin hE hE₀).gen = (E : (WittVector p k)⟦X⟧) :=
  Orientation.ofIsDistinguished_gen _ _ _

/-- The Breuil–Kisin prism is orientable. -/
theorem isOrientable_breuilKisin : (breuilKisin hE hE₀).IsOrientable :=
  (Orientation.breuilKisin hE hE₀).isOrientable

/-- **The Breuil–Kisin prism is transversal**: `p` is a nonzerodivisor on `W(k)⟦u⟧ ⧸ (E)`. -/
theorem isTransversal_breuilKisin : (breuilKisin hE hE₀).IsTransversal := by
  rw [isTransversal_iff, breuilKisin_ideal]
  exact isLeftRegular_natCast_quotient_span_coe_of_isEisensteinAt hE

/-- **The Breuil–Kisin prism is bounded.** -/
theorem isBounded_breuilKisin : (breuilKisin hE hE₀).IsBounded :=
  (isTransversal_breuilKisin hE hE₀).isBounded

end Prism

end PerfectField

end TauCeti
