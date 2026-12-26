/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.RingTheory.DeltaRing.Distinguished
public import TauCeti.RingTheory.DeltaRing.PadicInt
public import TauCeti.RingTheory.DeltaRing.PowerSeries
import TauCeti.RingTheory.PowerSeries.QInteger

/-!
# The `δ`-structure of the `q`-de Rham prism

Write `t` for the variable of `ℤ_[p]⟦t⟧` and `q = 1 + t`, so that `ℤ_[p]⟦t⟧ = ℤ_[p]⟦q - 1⟧`. The
`δ`-ring of the `q`-de Rham prism (`TauCeti.DeltaRing.qDeRham`) is the case `A = ℤ_[p]` of the
`δ`-structure `TauCeti.DeltaRing.powerSeriesOneAddX` on `A⟦q - 1⟧`. The Frobenius of `ℤ_[p]` is the
identity, so that of `ℤ_[p]⟦t⟧` is the cyclotomic Frobenius
`TauCeti.cyclotomicFrobenius p (AlgHom.id ℤ_[p] ℤ_[p])`,

`φ f = f((1 + t) ^ p - 1)`,

which substitutes `(1 + t) ^ p - 1` for `t`, so that `φ(q) = q ^ p`. For this `δ`-structure
`δ(q) = 0`, the constant coefficient `ℤ_[p]⟦t⟧ → ℤ_[p]`, that is `q ↦ 1`, is a `δ`-map, and the
`q`-integer `[p]_q = 1 + q + ⋯ + q ^ (p - 1)` is distinguished
(`TauCeti.DeltaRing.isDistinguished_qInteger_qDeRham`), since its constant coefficient is `p`.

## Main definitions

* `TauCeti.DeltaRing.qDeRham`: the `δ`-structure on `ℤ_[p]⟦q - 1⟧` with `φ(q) = q ^ p`.

## Main results

* `TauCeti.DeltaRing.frobenius_qDeRham`, `TauCeti.DeltaRing.natCast_mul_delta_qDeRham`,
  `TauCeti.DeltaRing.delta_one_add_X_qDeRham`: `φ`, `p * δ f = φ f - f ^ p` and `δ(q) = 0`.
* `TauCeti.DeltaRing.isDeltaMap_constantCoeff_qDeRham`: `q ↦ 1` is a `δ`-map.
* `TauCeti.DeltaRing.isDistinguished_qInteger_qDeRham`: `[p]_q` is distinguished.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 2.20 (2) and Notation 16.1.
-/

public section

noncomputable section

open scoped PowerSeries

namespace TauCeti.DeltaRing

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- **The `δ`-structure of the `q`-de Rham prism** on `ℤ_[p]⟦q - 1⟧`, with variable `t = q - 1`:
its Frobenius is `f(t) ↦ f((1 + t) ^ p - 1)`, so that `φ(q) = q ^ p`. It is the case `A = ℤ_[p]` of
`TauCeti.DeltaRing.powerSeriesOneAddX`. -/
@[instance_reducible]
def qDeRham : DeltaRing p ℤ_[p]⟦X⟧ :=
  powerSeriesOneAddX p ℤ_[p] PadicInt.isRegular_natCast_p

/-- The Frobenius of `TauCeti.DeltaRing.qDeRham` is the cyclotomic Frobenius, which substitutes
`(1 + t) ^ p - 1` for `t`. -/
theorem frobenius_qDeRham :
    letI := qDeRham p
    frobenius p ℤ_[p]⟦X⟧ = cyclotomicFrobenius p (AlgHom.id ℤ_[p] ℤ_[p]) := by
  rw [frobenius_powerSeriesOneAddX, frobenius_padicInt]
  ext f : 1
  simp [cyclotomicFrobenius_apply, PowerSeries.frobeniusSubst_apply]

/-- For `TauCeti.DeltaRing.qDeRham`, `φ(q) = q ^ p`. -/
theorem frobenius_one_add_X_qDeRham :
    letI := qDeRham p
    frobenius p ℤ_[p]⟦X⟧ (1 + PowerSeries.X) = (1 + PowerSeries.X) ^ p :=
  frobenius_one_add_X_powerSeriesOneAddX _

/-- For `TauCeti.DeltaRing.qDeRham`, `δ f` is characterised by `p * δ f = φ f - f ^ p`, where `φ`
is the cyclotomic Frobenius. -/
theorem natCast_mul_delta_qDeRham (f : ℤ_[p]⟦X⟧) :
    letI := qDeRham p
    (p : ℤ_[p]⟦X⟧) * delta p f = cyclotomicFrobenius p (AlgHom.id ℤ_[p] ℤ_[p]) f - f ^ p := by
  let := qDeRham p
  rw [← frobenius_qDeRham, frobenius_sub_pow]

/-- For `TauCeti.DeltaRing.qDeRham`, `δ(q) = 0`. -/
theorem delta_one_add_X_qDeRham :
    letI := qDeRham p
    delta p (1 + PowerSeries.X : ℤ_[p]⟦X⟧) = 0 :=
  delta_one_add_X_powerSeriesOneAddX _

/-- For `TauCeti.DeltaRing.qDeRham`, the constant coefficient `ℤ_[p]⟦q - 1⟧ → ℤ_[p]`, that is
`q ↦ 1`, is a `δ`-map. -/
theorem isDeltaMap_constantCoeff_qDeRham :
    letI := qDeRham p
    IsDeltaMap p (PowerSeries.constantCoeff (R := ℤ_[p])) :=
  isDeltaMap_constantCoeff_powerSeriesOneAddX _

/-- For `TauCeti.DeltaRing.qDeRham`, a power series is distinguished exactly when its constant
coefficient is. -/
theorem isDistinguished_qDeRham_iff (f : ℤ_[p]⟦X⟧) :
    letI := qDeRham p
    IsDistinguished p f ↔ IsDistinguished p (PowerSeries.constantCoeff f) :=
  isDistinguished_powerSeriesOneAddX_iff _ f

/-- **`[p]_q` is distinguished** for `TauCeti.DeltaRing.qDeRham`: its constant coefficient is
`p`, which is distinguished in `ℤ_[p]`. -/
theorem isDistinguished_qInteger_qDeRham :
    letI := qDeRham p
    IsDistinguished p (QCrys.qInteger (1 + PowerSeries.X : ℤ_[p]⟦X⟧) p) := by
  let := qDeRham p
  rw [isDistinguished_qDeRham_iff, constantCoeff_qInteger_one_add_X]
  refine isDistinguished_natCast_self ?_
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _

end TauCeti.DeltaRing
