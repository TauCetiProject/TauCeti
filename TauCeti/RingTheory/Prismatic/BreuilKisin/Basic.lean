/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import TauCeti.RingTheory.DeltaRing.Log.MonoidFrobenius
public import TauCeti.RingTheory.DeltaRing.PowerSeries
public import TauCeti.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
public import TauCeti.RingTheory.WittVector.KisinMap
public import TauCeti.RingTheory.WittVector.Units

/-!
# The Breuil–Kisin `δ`-ring and its distinguished Eisenstein polynomials

For a perfect ring `k` of characteristic `p`, the Breuil–Kisin ring `𝔖 = W(k)⟦u⟧` carries the
`δ`-structure whose Frobenius applies the Witt vector Frobenius to the coefficients and sends `u`
to `u ^ p` (`TauCeti.instDeltaRingPowerSeriesWittVector`, an instance of
`TauCeti.DeltaRing.powerSeries`). The prelog chart `ℕ → 𝔖`, `n ↦ u ^ n`, has a rank-one
`δ_log`-structure and intertwines multiplication by `p` on `ℕ` with the ring Frobenius.

For a perfect field `k`, every Eisenstein polynomial `E ∈ W(k)[u]` at `(p)` of positive degree is
distinguished in `W(k)⟦u⟧` (`TauCeti.isDistinguished_coe_of_isEisensteinAt`): `W(k)` is a
discrete valuation ring with uniformizer `p`, so the constant coefficient of `E` is `p` times a
unit, and `δ` of it is a unit. By the general criterion
`TauCeti.DeltaRing.isDistinguished_of_constantCoeff_eq_mul` (over a `δ`-ring on which `p` is a
nonzerodivisor and lies in the Jacobson radical, a power series whose constant coefficient is a
unit multiple of `p` is distinguished), `E` is distinguished. Consequently `p ∈ (E, φ(E))`, the
condition `p ∈ I + φ(I) A` on the ideal `I = (E)` of the Breuil–Kisin prism.

## Main definitions

* `TauCeti.instDeltaRingPowerSeriesWittVector`: the `δ`-structure on `W(k)⟦u⟧`.
* `TauCeti.BreuilKisin.prelogChart`: the power chart `n ↦ u ^ n`.
* `TauCeti.BreuilKisin.deltaLogStructure`: the `δ_log`-structure with `δ_log = 0` on this chart.

## Main results

* `TauCeti.frobenius_powerSeries_wittVector`, `TauCeti.frobenius_X_powerSeries_wittVector`: its
  Frobenius `∑ aₙ uⁿ ↦ ∑ σ(aₙ) u ^ (p n)` and `φ(u) = u ^ p`.
* `TauCeti.not_isPerfect_powerSeries_wittVector`: for `k ≠ 0` it is not perfect.
* `TauCeti.BreuilKisin.deltaLogStructure_deltaLog_apply` computes the logarithmic delta as zero;
  `TauCeti.BreuilKisin.isRankOne_deltaLogStructure` shows that the structure is rank one.
* `TauCeti.BreuilKisin.prelogChart_comp_powMonoidHom` applies
  `TauCeti.DeltaLogStructure.IsRankOne.comp_powMonoidHom` to show that the chart intertwines
  the `p`-th power map (multiplication by `p` on `ℕ`) with the ring Frobenius.
* `TauCeti.isDistinguished_powerSeries_wittVector_iff`: a power series over `W(k)` is
  distinguished exactly when its constant coefficient is.
* `TauCeti.WittVector.isDeltaMap_kisinMap`: the Kisin map `W(k)⟦u⟧ → W(R)`, `u ↦ [ϖ]`, is a map
  of `δ`-rings.
* `TauCeti.isDistinguished_coe_of_isEisensteinAt`: Eisenstein polynomials are distinguished.
* `TauCeti.natCast_mem_span_frobenius_of_isEisensteinAt`: `p ∈ (E, φ(E))`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 2.20 (4).
* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037v3 (2022),
  §2, Remark 2.3.
-/

public section

noncomputable section

open scoped PowerSeries

namespace TauCeti

open DeltaRing

section PerfectRing

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- The `δ`-structure on the Breuil–Kisin ring `W(k)⟦u⟧`, whose Frobenius applies the Witt vector
Frobenius to the coefficients and sends `u` to `u ^ p`. -/
noncomputable instance instDeltaRingPowerSeriesWittVector : DeltaRing p (WittVector p k)⟦X⟧ :=
  powerSeries p _ WittVector.isRegular_natCast

/-- The Frobenius of `W(k)⟦u⟧` is `∑ aₙ uⁿ ↦ ∑ σ(aₙ) u ^ (p n)`, for the Witt vector
Frobenius `σ`. -/
theorem frobenius_powerSeries_wittVector :
    frobenius p (WittVector p k)⟦X⟧ =
      (PowerSeries.map WittVector.frobenius).comp
        (PowerSeries.expand p hp.out.ne_zero :
          (WittVector p k)⟦X⟧ →ₐ[WittVector p k] (WittVector p k)⟦X⟧) := by
  rw [← frobenius_wittVector]
  exact frobenius_powerSeries WittVector.isRegular_natCast

/-- The Frobenius of `W(k)⟦u⟧` sends `u` to `u ^ p`. -/
@[simp]
theorem frobenius_X_powerSeries_wittVector :
    frobenius p (WittVector p k)⟦X⟧ PowerSeries.X = PowerSeries.X ^ p :=
  frobenius_X_powerSeries WittVector.isRegular_natCast

/-- In `W(k)⟦u⟧`, `δ u = 0`. -/
@[simp]
theorem delta_X_powerSeries_wittVector :
    delta p (PowerSeries.X : (WittVector p k)⟦X⟧) = 0 :=
  delta_X_powerSeries WittVector.isRegular_natCast

/-- In `W(k)⟦u⟧`, the constant coefficient of `δ f` is `δ` of the constant coefficient of `f`. -/
@[simp]
theorem constantCoeff_delta_powerSeries_wittVector (f : (WittVector p k)⟦X⟧) :
    PowerSeries.constantCoeff (delta p f) = delta p (PowerSeries.constantCoeff f) :=
  constantCoeff_delta_powerSeries WittVector.isRegular_natCast f

/-- A power series over `W(k)` is distinguished exactly when its constant coefficient is. -/
theorem isDistinguished_powerSeries_wittVector_iff (f : (WittVector p k)⟦X⟧) :
    IsDistinguished p f ↔ IsDistinguished p (PowerSeries.constantCoeff f) :=
  isDistinguished_powerSeries_iff WittVector.isRegular_natCast f

/-- **The Breuil–Kisin `δ`-ring is not perfect**: `u` is not in the image of the Frobenius of
`W(k)⟦u⟧`. -/
theorem not_isPerfect_powerSeries_wittVector [Nontrivial k] :
    ¬ IsPerfect p (WittVector p k)⟦X⟧ :=
  not_isPerfect_powerSeries WittVector.isRegular_natCast

/-- **The Kisin map is a map of `δ`-rings** `W(k)⟦u⟧ → W(R)`, `u ↦ [ϖ]`: it intertwines the
Frobenius of `W(k)⟦u⟧`, which sends `u` to `u ^ p`, with the Witt vector Frobenius of `W(R)`, and
`p` is a nonzerodivisor on `W(R)`. -/
theorem WittVector.isDeltaMap_kisinMap {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]
    (σ : k →+* R) (ϖ : R) [IsAdicComplete (Ideal.span {ϖ}) R] :
    IsDeltaMap p (WittVector.kisinMap p σ ϖ) := by
  refine (isDeltaMap_iff_comp_frobenius _root_.WittVector.isRegular_natCast _).2
    (RingHom.ext fun f ↦ ?_)
  simp [WittVector.frobenius_kisinMap, frobenius_powerSeries_wittVector]

end PerfectRing

namespace BreuilKisin

/-- The prelog chart of `W(k)⟦u⟧` sends `n` to `u ^ n`. -/
def prelogChart (p : ℕ) (k : Type*) [Fact p.Prime] [CommRing k] :
    Multiplicative ℕ →* (WittVector p k)⟦X⟧ :=
  powersHom _ PowerSeries.X

/-- Evaluating the chart at `n` gives the corresponding power of `u`. -/
@[simp]
theorem prelogChart_apply (p : ℕ) (k : Type*) [Fact p.Prime] [CommRing k]
    (n : Multiplicative ℕ) : prelogChart p k n = PowerSeries.X ^ n.toAdd :=
  powersHom_apply _ _

/-- For a perfect ring `k` of characteristic `p`, the Breuil–Kisin chart has the
`δ_log`-structure with `δ_log = 0` because `δ` vanishes on all powers of `u`. -/
def deltaLogStructure (p : ℕ) (k : Type*) [Fact p.Prime] [CommRing k] [CharP k p]
    [PerfectRing k p] : DeltaLogStructure p (prelogChart p k) :=
  DeltaLogStructure.ofDeltaEqZero fun n => by
    simpa only [prelogChart_apply] using delta_pow_eq_zero delta_X_powerSeries_wittVector n.toAdd

/-- The logarithmic delta of every element of the Breuil–Kisin chart is zero. -/
@[simp]
theorem deltaLogStructure_deltaLog_apply (p : ℕ) (k : Type*) [Fact p.Prime] [CommRing k]
    [CharP k p] [PerfectRing k p] (n : Multiplicative ℕ) :
    (deltaLogStructure p k).deltaLog n = 0 :=
  DeltaLogStructure.deltaLog_ofDeltaEqZero _ n

/-- The Breuil–Kisin `δ_log`-structure is rank one. -/
theorem isRankOne_deltaLogStructure (p : ℕ) (k : Type*) [Fact p.Prime] [CommRing k]
    [CharP k p] [PerfectRing k p] : (deltaLogStructure p k).IsRankOne :=
  DeltaLogStructure.isRankOne_ofDeltaEqZero _

/-- The Breuil–Kisin chart intertwines the `p`-th power map of the monoid with Frobenius on
`W(k)⟦u⟧` for perfect `k` of characteristic `p` (Koshikawa, *Logarithmic prismatic
cohomology I*, Remark 2.3). -/
theorem prelogChart_comp_powMonoidHom (p : ℕ) (k : Type*) [Fact p.Prime] [CommRing k]
    [CharP k p] [PerfectRing k p] :
    (prelogChart p k).comp (powMonoidHom p) =
      (frobenius p (WittVector p k)⟦X⟧ : _ →* _).comp (prelogChart p k) :=
  (isRankOne_deltaLogStructure p k).comp_powMonoidHom

end BreuilKisin

section PerfectField

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

/-- **Eisenstein polynomials are distinguished.** For a perfect field `k` of characteristic `p`,
an Eisenstein polynomial `E ∈ W(k)[u]` at `(p)` of positive degree is distinguished in the
Breuil–Kisin `δ`-ring `W(k)⟦u⟧`: its constant coefficient is `p` times a unit. -/
theorem isDistinguished_coe_of_isEisensteinAt {E : Polynomial (WittVector p k)}
    (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree) :
    IsDistinguished p (E : (WittVector p k)⟦X⟧) := by
  have hirr := WittVector.irreducible p (k := k)
  obtain ⟨u, hu⟩ := hirr.associated_of_dvd
    ((hirr.maximalIdeal_eq ▸ hE).irreducible_coeff_zero hE₀)
    (Ideal.mem_span_singleton.mp (hE.mem hE₀))
  exact isDistinguished_of_constantCoeff_eq_mul WittVector.isRegular_natCast
    WittVector.p_mem_jacobson u.isUnit (by rw [Polynomial.constantCoeff_coe, ← hu, mul_comm])

/-- For an Eisenstein polynomial `E` of positive degree over `W(k)`, `p ∈ (E, φ(E))` in the
Breuil–Kisin `δ`-ring `W(k)⟦u⟧`: the condition `p ∈ I + φ(I) A` for `I = (E)`. -/
theorem natCast_mem_span_frobenius_of_isEisensteinAt {E : Polynomial (WittVector p k)}
    (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree) :
    (p : (WittVector p k)⟦X⟧) ∈
      Ideal.span {(E : (WittVector p k)⟦X⟧), frobenius p (WittVector p k)⟦X⟧ E} :=
  (isDistinguished_coe_of_isEisensteinAt hE hE₀).natCast_mem_span_frobenius

end PerfectField

end TauCeti
