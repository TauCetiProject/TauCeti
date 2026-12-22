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
bounded: the leading coefficient of `E` is a unit of `W(k)`, so `p` is a nonzerodivisor on
`W(k)⟦u⟧ ⧸ (E)` by `Polynomial.IsWeaklyEisensteinAt.isLeftRegular_algebraMap_quotient_span_coe`.

## Main definitions

* `TauCeti.Prism.breuilKisin`: the Breuil–Kisin prism `(W(k)⟦u⟧, (E))`.
* `TauCeti.Prism.Orientation.breuilKisin`: its orientation `E`.

## Main results

* `TauCeti.Prism.breuilKisin_ideal`: the ideal of the Breuil–Kisin prism is `(E)`.
* `TauCeti.Prism.map_ideal_breuilKisin_le_iff`: a ring map out of `W(k)⟦u⟧` carries `(E)` into `J`
  exactly when it sends `E` into `J`.
* `TauCeti.Prism.isOrientable_breuilKisin`: it is orientable.
* `TauCeti.Prism.isTransversal_breuilKisin`, `TauCeti.Prism.isBounded_breuilKisin`: it is
  transversal (`p` is a nonzerodivisor on `W(k)⟦u⟧ ⧸ (E)`), hence bounded.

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

namespace Prism

/-- **The Breuil–Kisin prism** `(W(k)⟦u⟧, (E))` for a perfect field `k` of characteristic `p`
and an Eisenstein polynomial `E` at `(p)` of positive degree (Bhatt and Scholze,
Example 2.20 (4)). -/
def breuilKisin : Prism p (WittVector p k)⟦X⟧ :=
  ofIsDistinguished (Polynomial.isRegular_coe_of_ne_zero (Polynomial.ne_zero_of_natDegree_gt hE₀))
    (isDistinguished_coe_of_isEisensteinAt hE hE₀)
    (by
      simpa only [map_natCast] using isDerivedComplete_powerSeries (p : WittVector p k)
        (by rw [Polynomial.constantCoeff_coe]; exact hE.mem hE₀))

/-- The ideal of the Breuil–Kisin prism is `(E)`. -/
@[simp]
theorem breuilKisin_ideal :
    (breuilKisin hE hE₀).ideal = Ideal.span {(E : (WittVector p k)⟦X⟧)} :=
  ofIsDistinguished_ideal _ _ _

/-- A ring homomorphism out of `W(k)⟦u⟧` carries the ideal `(E)` of the Breuil–Kisin prism into an
ideal `J` exactly when it sends `E` into `J`. -/
theorem map_ideal_breuilKisin_le_iff {B : Type*} [CommRing B] (f : (WittVector p k)⟦X⟧ →+* B)
    (J : Ideal B) : (breuilKisin hE hE₀).ideal.map f ≤ J ↔ f E ∈ J := by
  simp [Ideal.map_span, Ideal.span_le]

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
  have hE' : E.IsEisensteinAt (IsLocalRing.maximalIdeal (WittVector p k)) :=
    (WittVector.irreducible p (k := k)).maximalIdeal_eq ▸ hE
  rw [isTransversal_iff, breuilKisin_ideal, ← map_natCast (algebraMap (WittVector p k) _)]
  exact hE.isWeaklyEisensteinAt.isLeftRegular_algebraMap_quotient_span_coe
    hE'.isUnit_leadingCoeff WittVector.isRegular_natCast

/-- **The Breuil–Kisin prism is bounded.** -/
theorem isBounded_breuilKisin : (breuilKisin hE hE₀).IsBounded :=
  (isTransversal_breuilKisin hE hE₀).isBounded

end Prism

end PerfectField

end TauCeti
