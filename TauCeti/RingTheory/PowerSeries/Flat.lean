/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.Flat.AdicComplete
public import TauCeti.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Flat modules over power series over a discrete valuation ring

Let `R` be a commutative ring and `π ∈ R` an element generating a maximal ideal, for instance a
uniformizer of a discrete valuation ring such as `ℤ_p` or the Witt vectors `W(k)` of a perfect
field. Reducing coefficients modulo `π` identifies `R⟦X⟧ ⧸ (C π)` with `(R ⧸ (π))⟦X⟧`
(`PowerSeries.quotientMapCEquiv`), a power series ring over a field, hence a discrete valuation
ring with uniformizer `X`. Over it a module is flat exactly when `X` acts injectively
(`PowerSeries.flat_quotient_span_C_iff`).

Combined with the criterion `Module.Flat.of_flat_quotSMulTop_of_isAdicComplete` of
Bhatt–Morrow–Scholze, Remark 4.31, this gives a flatness criterion over `R⟦X⟧` for `R`
noetherian: a module `M` that is `π`-adically complete and on which `π` is a nonzerodivisor is
flat over `R⟦X⟧` exactly when `X` is a nonzerodivisor on `M ⧸ π M`
(`PowerSeries.flat_iff_isSMulRegular_quotSMulTop`). No finiteness of `M` is assumed. This is how
one shows that `A_inf = W(O_C♭)` is flat over `ℤ_p⟦T⟧` along `T ↦ [ε] - 1`, although `A_inf` is
not noetherian: modulo `p` the question becomes whether `ε - 1` is a nonzerodivisor of `O_C♭`.

## Main results

* `PowerSeries.flat_quotient_span_C_iff`: if `(π)` is maximal, a module over `R⟦X⟧ ⧸ (C π)` is
  flat exactly when the class of `X` acts injectively on it.
* `PowerSeries.flat_iff_isSMulRegular_quotSMulTop`: if moreover `R` is noetherian, a `π`-adically
  complete `R⟦X⟧`-module without `π`-torsion is flat exactly when `X` is a nonzerodivisor on
  `M ⧸ π M`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128
  (2018), Remark 4.31 and the proof of Lemma 4.30.
-/

public section

namespace PowerSeries

open Ideal Module

variable {R : Type*} [CommRing R] {π : R}

/-- **Flatness over `(R ⧸ (π))⟦X⟧`.** If `(π)` is a maximal ideal of `R`, then
`R⟦X⟧ ⧸ (C π) ≅ (R ⧸ (π))⟦X⟧` is a discrete valuation ring with uniformizer `X`, so a module over
it is flat exactly when `X` acts on it injectively. -/
theorem flat_quotient_span_C_iff (hπ : (span {π}).IsMaximal) {N : Type*} [AddCommGroup N]
    [Module (R⟦X⟧ ⧸ span {C π}) N] :
    Flat (R⟦X⟧ ⧸ span {C π}) N ↔ IsSMulRegular N (Ideal.Quotient.mk (span {C π}) X) := by
  -- `(C π) = (π).map C`, so `R⟦X⟧ ⧸ (C π) ≅ (R ⧸ (π))⟦X⟧`.
  have hfg : (span {π}).FG := Submodule.fg_span_singleton π
  let e := (quotEquivOfEq (by rw [map_span, Set.image_singleton])).trans
    (quotientMapCEquiv (span {π}) hfg)
  have he : e.symm X = Ideal.Quotient.mk (span {C π}) X := by simp [e]
  let : Field (R ⧸ span {π}) := Quotient.field _
  have : IsDomain (R⟦X⟧ ⧸ span {C π}) := e.toMulEquiv.isDomain
  have : IsPrincipalIdealRing (R⟦X⟧ ⧸ span {C π}) :=
    .of_surjective e.symm.toRingHom e.symm.surjective
  refine ⟨fun _ ↦ Flat.isSMulRegular_of_isRegular (isRegular_iff_ne_zero.mpr ?_), fun h ↦ ?_⟩
  · rw [← he]
    exact (map_ne_zero_iff _ e.symm.injective).mpr X_ne_zero
  -- A nonzero element of `(R ⧸ (π))⟦X⟧` is a power of `X` times a unit.
  have : IsTorsionFree (R⟦X⟧ ⧸ span {C π}) N := ⟨fun r hr ↦ by
    have hr0 : e r ≠ 0 := by simpa using hr.ne_zero
    rw [← e.symm_apply_apply r, ← X_pow_order_mul_divXPowOrder (f := e r), map_mul, map_pow, he]
    refine (h.pow _).mul (IsUnit.isSMulRegular _ (IsUnit.map _ ?_))
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, ne_eq, constantCoeff_divXPowOrder_eq_zero_iff]
    exact hr0⟩
  infer_instance

/-- **Flatness over power series from flatness modulo `π`.** Let `R` be noetherian and `(π)` a
maximal ideal of `R`. An `R⟦X⟧`-module `M` that is `π`-adically complete and on which `π` is a
nonzerodivisor is flat over `R⟦X⟧` exactly when `X` is a nonzerodivisor on `M ⧸ π M`. -/
theorem flat_iff_isSMulRegular_quotSMulTop [IsNoetherianRing R] (hπ : (span {π}).IsMaximal)
    {M : Type*} [AddCommGroup M] [Module R⟦X⟧ M] [IsAdicComplete (span {C π}) M]
    (hreg : IsSMulRegular M (C π)) :
    Flat R⟦X⟧ M ↔ IsSMulRegular (QuotSMulTop (C π) M) (X : R⟦X⟧) := by
  rw [← flat_quotSMulTop_iff_flat_of_isAdicComplete hreg, flat_quotient_span_C_iff hπ]
  exact isSMulRegular_algebraMap_iff _

end PowerSeries
