/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart.Existence

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing

/-!
# Charts in `A_inf` from Eisenstein polynomials

Over a discrete valuation ring `R` with uniformizer `ϖ`, every monic Eisenstein polynomial
`f ∈ R[X]` of positive degree `e` can be written as `f = X ^ e + ϖ · Q` with `Q(0) ∈ Rˣ`.
Inverting `Q` in the power series ring `R⟦X⟧` produces a unit `A ∈ R⟦X⟧ˣ` satisfying
`X ^ e · A + ϖ = A · f`, so `X ^ e · A + ϖ` is a unit multiple of `f` in `R⟦X⟧`
(`Polynomial.IsEisensteinAt.exists_unitSeries_X_pow_mul_add_C_eq`).

Specializing to the constant ring `Λ = W(𝔽_[A, p, f])` of a `p`-adically complete integral
perfectoid ring `A` whose pretilt `A♭` is a domain, any monic Eisenstein polynomial `E ∈ Λ[X]`
killed by `θ ∘ kisinMap` at a uniformizer `u ∈ A♭` yields a chart `c : Chart p A f` whose
`seriesMap` is `TauCeti.WittVector.kisinMap`, whose ramification degree is `E.natDegree`, whose
distinguished element `c.E = z ^ e · A(z) + p` is a unit multiple of the image of `E`, and whose
unit series satisfies `u♯ ^ e · θ(A(z)) = -p` (`TauCeti.Perfectoid.Chart.exists_of_isEisensteinAt`).
In the unramified case `u♯ = -p` (`E(X) = X + p`), the unit series is `1` and `c.E = z + p`
(`TauCeti.Perfectoid.Chart.ofUntiltEqNeg`).

## Main definitions

* `TauCeti.Perfectoid.Chart.ofUntiltEqNeg`: the unramified chart (`e = 1`, `unitSeries = 1`,
  `E = z + p`) from `u.untilt = -p`.

## Main results

* `Polynomial.IsEisensteinAt.exists_unitSeries_X_pow_mul_add_C_eq`: for a monic Eisenstein
  polynomial `f` of positive degree over a DVR `R` with uniformizer `ϖ`, there exists a unit
  `A : R⟦X⟧ˣ` with `X ^ f.natDegree * A + C ϖ = A * f`.
* `TauCeti.Perfectoid.Chart.exists_of_isEisensteinAt`: constructs a `Chart p A f` from a monic
  Eisenstein polynomial `E ∈ Λ[X]` killed by `θ ∘ kisinMap`, with `c.E` a unit multiple of
  `kisinMap E` and `u.untilt ^ E.natDegree * θ(c.seriesMap c.unitSeries) = -p`.
* `TauCeti.Perfectoid.Chart.ofUntiltEqNeg_seriesMap`, `ofUntiltEqNeg_uniformizer`,
  `ofUntiltEqNeg_e`, `ofUntiltEqNeg_unitSeries`, `ofUntiltEqNeg_E`: characterizing lemmas for
  `ofUntiltEqNeg`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §1.1.1 and §2.1.1.
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  §4.
-/

public section

open Ideal Polynomial PowerSeries _root_.WittVector

namespace Polynomial.IsEisensteinAt

/-- Over a discrete valuation ring `R` with uniformizer `ϖ`, every monic Eisenstein polynomial
`f : R[X]` of positive degree becomes a unit multiple of `X ^ f.natDegree * A + C ϖ` in `R⟦X⟧` for
some unit `A : R⟦X⟧ˣ`. -/
theorem exists_unitSeries_X_pow_mul_add_C_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) {f : R[X]}
    (hf : f.IsEisensteinAt (IsLocalRing.maximalIdeal R)) (hmo : f.Monic)
    (hdeg : 0 < f.natDegree) :
    ∃ A : R⟦X⟧ˣ,
      PowerSeries.X ^ f.natDegree * (A : R⟦X⟧) + PowerSeries.C ϖ = (A : R⟦X⟧) * (f : R⟦X⟧) := by
  obtain ⟨g, hg0, hfg⟩ := hf.exists_eq_X_pow_add_C_coeff_zero_mul hmo hdeg
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.associated_of_irreducible R hϖ
    (hf.irreducible_coeff_zero hdeg)
  have hQ : IsUnit (PowerSeries.C (w : R) * (g : R⟦X⟧)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, PowerSeries.constantCoeff_C,
      Polynomial.constantCoeff_coe, hg0, mul_one]
    exact w.isUnit
  refine ⟨hQ.unit⁻¹, ?_⟩
  have hfeq : (f : R⟦X⟧) = PowerSeries.X ^ f.natDegree + PowerSeries.C ϖ * (hQ.unit : R⟦X⟧) := by
    have hcoe := congrArg (Polynomial.coeToPowerSeries.ringHom (R := R)) hfg
    simpa [← hw, hQ.unit_spec, mul_assoc] using hcoe
  rw [hfeq, mul_add, mul_comm (PowerSeries.C ϖ), ← mul_assoc, Units.inv_mul, one_mul, mul_comm]

end Polynomial.IsEisensteinAt

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] [IsIntegralPerfectoid p A]

/-- **Charts from Eisenstein polynomials.** When `A♭` is a domain and `E ∈ Λ[X]` is a monic
Eisenstein polynomial at `(p)` of positive degree killed by `θ ∘ kisinMap` at a uniformizer
`u ∈ A♭`, the Kisin map `Λ⟦X⟧ →+* W(A♭)` completes to a chart `c : Chart p A f` whose
distinguished element `c.E = z ^ e * A(z) + p` is a unit multiple of `kisinMap E` and whose unit
series satisfies `u.untilt ^ E.natDegree * θ(c.seriesMap c.unitSeries) = -p`. -/
theorem exists_of_isEisensteinAt [IsDomain (PreTilt A p)] {f : ℕ} (hf : f ≠ 0)
    {u : PreTilt A p} [IsAdicComplete (span {u}) (PreTilt A p)]
    {E : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))[X]}
    (hE : E.IsEisensteinAt (span {(p : WittVector p (frobeniusFixedSubring (PreTilt A p) p f))}))
    (hmo : E.Monic) (hdeg : 0 < E.natDegree)
    (hroot : fontaineTheta A p
      (TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u
        (E : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)) = 0) :
    ∃ (c : Chart p A f) (uE : (WittVector p (PreTilt A p))ˣ),
      c.seriesMap =
        TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u ∧
      c.uniformizer = u ∧ c.e = E.natDegree ∧
      c.E = (uE : WittVector p (PreTilt A p)) * c.seriesMap (E : _⟦X⟧) ∧
      u.untilt ^ E.natDegree * fontaineTheta A p (c.seriesMap c.unitSeries) = -(p : A) := by
  let _ : Field (frobeniusFixedSubring (PreTilt A p) p f) :=
    (TauCeti.isField_frobeniusFixedSubring (PreTilt A p) p hf).toField
  have := TauCeti.finite_frobeniusFixedSubring (PreTilt A p) p f hf
  have hirr : Irreducible (p : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) :=
    WittVector.irreducible p
  have hE' : E.IsEisensteinAt
      (IsLocalRing.maximalIdeal (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))) :=
    hirr.maximalIdeal_eq.symm ▸ hE
  obtain ⟨unitSeries, hunitEq⟩ := hE'.exists_unitSeries_X_pow_mul_add_C_eq hirr hmo hdeg
  set ι := TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u
  have hιEq : teichmuller p u ^ E.natDegree * ι unitSeries + (p : WittVector p (PreTilt A p)) =
      ι unitSeries * ι (E : _⟦X⟧) := by
    have hmap := congrArg ι hunitEq
    simpa only [map_add, map_mul, map_pow, ι, TauCeti.WittVector.kisinMap_X,
      TauCeti.WittVector.kisinMap_C, map_natCast] using hmap
  let v : Aˣ := Units.map ((fontaineTheta A p).comp ι).toMonoidHom unitSeries
  have hv : fontaineTheta A p (ι unitSeries) = v := rfl
  have hrel : u.untilt ^ E.natDegree * v = -(p : A) := by
    have hθ := congrArg (fontaineTheta A p) hιEq
    simp only [map_add, map_mul, map_pow, fontaineTheta_teichmuller, map_natCast, hroot, mul_zero,
      hv] at hθ
    exact eq_neg_of_add_eq_zero_left hθ
  refine ⟨ofUntiltPowMulEqNeg hf hrel unitSeries hv, Units.map ι.toMonoidHom unitSeries,
    ofUntiltPowMulEqNeg_seriesMap .., ofUntiltPowMulEqNeg_uniformizer ..,
    ofUntiltPowMulEqNeg_e .., ?_, ?_⟩
  · simp only [Chart.E_def, ofUntiltPowMulEqNeg_z, ofUntiltPowMulEqNeg_e,
      ofUntiltPowMulEqNeg_seriesMap, ofUntiltPowMulEqNeg_unitSeries, Units.coe_map]
    exact hιEq
  · simp only [ofUntiltPowMulEqNeg_seriesMap, ofUntiltPowMulEqNeg_unitSeries]
    exact hrel

section Unramified

variable {f : ℕ} (hf : f ≠ 0) {u : PreTilt A p} [IsAdicComplete (span {u}) (PreTilt A p)]
  (hu : u.untilt = -(p : A))

/-- The unramified chart (`e = 1`, `unitSeries = 1`, `E = z + p`) attached to `u ∈ A♭` with
`u.untilt = -p`. -/
noncomputable def ofUntiltEqNeg : Chart p A f :=
  ofUntiltPowMulEqNeg hf (e := 1) (v := 1) (by simpa using hu) 1 (by simp)

/-- The `seriesMap` of `ofUntiltEqNeg` is `TauCeti.WittVector.kisinMap`. -/
@[simp]
theorem ofUntiltEqNeg_seriesMap :
    (ofUntiltEqNeg hf hu).seriesMap =
      TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u :=
  ofUntiltPowMulEqNeg_seriesMap ..

/-- The `uniformizer` of `ofUntiltEqNeg` is `u`. -/
@[simp]
theorem ofUntiltEqNeg_uniformizer : (ofUntiltEqNeg hf hu).uniformizer = u :=
  ofUntiltPowMulEqNeg_uniformizer ..

/-- The ramification degree `e` of `ofUntiltEqNeg` is `1`. -/
@[simp]
theorem ofUntiltEqNeg_e : (ofUntiltEqNeg hf hu).e = 1 :=
  ofUntiltPowMulEqNeg_e ..

/-- The `unitSeries` of `ofUntiltEqNeg` is `1`. -/
@[simp]
theorem ofUntiltEqNeg_unitSeries : (ofUntiltEqNeg hf hu).unitSeries = 1 :=
  ofUntiltPowMulEqNeg_unitSeries ..

/-- The distinguished element `E` of `ofUntiltEqNeg` is `z + p`. -/
@[simp]
theorem ofUntiltEqNeg_E :
    (ofUntiltEqNeg hf hu).E = (ofUntiltEqNeg hf hu).z + (p : WittVector p (PreTilt A p)) := by
  simp [Chart.E_def]

end Unramified

end TauCeti.Perfectoid.Chart
