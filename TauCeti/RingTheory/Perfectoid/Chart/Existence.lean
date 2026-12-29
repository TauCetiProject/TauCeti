/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.WittVector.KisinMap

import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.WittVector.Primitive.Basic

/-!
# Construction of charts in `A_inf`

Let `A` be a `p`-adically complete integral perfectoid ring (`IsIntegralPerfectoid p A`) in which
`p` is not a unit, with tilt `A♭ = PreTilt A p` and constant ring
`Λ = W(frobeniusFixedSubring A♭ p f)`.

Given `u ∈ A♭` such that `A♭` is `u`-adically complete and `u.untilt ^ e * v = -p` for a unit
`v : Aˣ`, evaluating power series via the Kisin map
`TauCeti.WittVector.kisinMap p (frobeniusFixedSubring A♭ p f).subtype u : Λ⟦X⟧ →+* W(A♭)` sends `X`
to `[u]`. For any unit series `unitSeries : Λ⟦X⟧ˣ` with `θ(kisinMap unitSeries) = v`, the element
`E = [u] ^ e * kisinMap unitSeries + p` is distinguished in `ker θ`, producing a chart
`Chart p A f` (`TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg`). Whenever `x : A` lies in the range
of `PreTilt.untilt : A♭ → A` and satisfies `x ^ e * v = -p`, `x` lifts to `u ∈ A♭` with
`p ∣ u.untilt ^ e` (so `A♭` is `u`-adically complete), and every unit series lifting `v` under `θ`
yields a chart (`TauCeti.Perfectoid.Chart.exists_of_pow_mul_eq_neg`).

## Main results

* `TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg` (with `ofUntiltPowMulEqNeg_seriesMap`,
  `ofUntiltPowMulEqNeg_uniformizer`, `ofUntiltPowMulEqNeg_e`, `ofUntiltPowMulEqNeg_unitSeries`,
  `ofUntiltPowMulEqNeg_z`): explicit constructor for `Chart p A f` from `u.untilt ^ e * v = -p` and
  a unit series lifting `v` under `θ` via `TauCeti.WittVector.kisinMap`.
* `TauCeti.Perfectoid.Chart.exists_of_pow_mul_eq_neg`: a power-series map `ev` with `θ(ev X) = x`
  that becomes a chart for every unit series lifting `v` under `θ`, whenever `x` lies in the range
  of `PreTilt.untilt` and `x ^ e * v = -p`.

## Provenance

Adapted from `New.Lift.exists_algHom_X_eq` and `New.Lift.exists_chart_of_pow_mul_eq_neg` in
`src/Lib/PadicHodge/Kisin/Charts.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `O_C` to arbitrary integral perfectoid
rings `A` using `TauCeti.WittVector.kisinMap` and
`IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, Progr. Math. 253 (2006).
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Remark 3.11 and §4.
-/

public section

open Ideal PowerSeries _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] [IsIntegralPerfectoid p A]

section OfUntiltPowMulEqNeg

variable {f : ℕ} (hf : f ≠ 0) {u : PreTilt A p} [IsAdicComplete (span {u}) (PreTilt A p)]
  {e : ℕ} {v : Aˣ} (h : u.untilt ^ e * v = -(p : A))
  (unitSeries : ((WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)ˣ)
  (hunit : fontaineTheta A p
    (TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u
      unitSeries) = v)

/-- Construct `Chart p A f` over an integral perfectoid ring `A` from `u.untilt ^ e * v = -p` and
a unit power series lifting `v` under `θ` along `TauCeti.WittVector.kisinMap`. -/
noncomputable def ofUntiltPowMulEqNeg : Chart p A f where
  f_ne_zero := hf
  seriesMap := TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u
  seriesMap_comp_C := TauCeti.WittVector.kisinMap_comp_C _ u
  uniformizer := u
  seriesMap_X := TauCeti.WittVector.kisinMap_X _ u
  e := e
  unitSeries := unitSeries
  ker_fontaineTheta := by
    have he : e ≠ 0 := by
      rintro rfl
      have hp1 : (p : A) ∣ 1 := by
        rw [← neg_dvd, ← h, pow_zero, one_mul]
        exact v.isUnit.dvd
      exact (Fact.out : ¬IsUnit (p : A)) (isUnit_of_dvd_one hp1)
    have hker : teichmuller p u ^ e *
        TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u
          unitSeries + (p : WittVector p (PreTilt A p)) ∈
        RingHom.ker (fontaineTheta A p) := by
      rw [RingHom.mem_ker, map_add, map_mul, map_pow, fontaineTheta_teichmuller, hunit,
        map_natCast, h, neg_add_cancel]
    have hdist : (teichmuller p u ^ e *
        TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u
          unitSeries + (p : WittVector p (PreTilt A p))).IsDistinguished := by
      rw [add_comm, ← map_pow (teichmuller p)]
      exact WittVector.isDistinguished_p_add_teichmuller_mul_of_isAdicComplete
        ((span {u}).pow_mem_of_mem (mem_span_singleton_self u) e (Nat.pos_of_ne_zero he)) _
    exact (IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished hker).mpr hdist

/-- The `seriesMap` of `ofUntiltPowMulEqNeg` is `TauCeti.WittVector.kisinMap`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_seriesMap :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).seriesMap =
      TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u :=
  (rfl)

/-- The `uniformizer` of `ofUntiltPowMulEqNeg` is `u`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_uniformizer :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).uniformizer = u :=
  (rfl)

/-- The exponent `e` of `ofUntiltPowMulEqNeg` is `e`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_e :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).e = e :=
  (rfl)

/-- The `unitSeries` of `ofUntiltPowMulEqNeg` is `unitSeries`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_unitSeries :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).unitSeries = unitSeries :=
  (rfl)

/-- The uniformizer coordinate `z` of `ofUntiltPowMulEqNeg` is `[u]`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_z :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).z = teichmuller p u := by
  simp [Chart.z_def]

end OfUntiltPowMulEqNeg

/-- **Charts from an Eisenstein relation, given a unit series.** Over an integral perfectoid ring
`A`, if `x : A` lies in the range of `PreTilt.untilt` and satisfies `x ^ e * v = -p`, then there
exists `ev : Λ⟦X⟧ →+* W(A♭)`, extending the inclusion of `Λ` and with `θ(ev X) = x`, such that
every unit series `unitSeries : Λ⟦X⟧ˣ` with `θ(ev unitSeries) = v` completes `ev` to a chart
`Chart p A f`. -/
theorem exists_of_pow_mul_eq_neg {f : ℕ} (hf : f ≠ 0)
    {x : A} (hx : x ∈ Set.range (PreTilt.untilt : PreTilt A p → A))
    {e : ℕ} {v : Aˣ} (h : x ^ e * v = -(p : A)) :
    ∃ ev : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ →+*
        WittVector p (PreTilt A p),
      ev.comp C = _root_.WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype ∧
      fontaineTheta A p (ev X) = x ∧
      ∀ unitSeries : ((WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)ˣ,
        fontaineTheta A p (ev unitSeries) = v →
        ∃ c : Chart p A f,
          c.seriesMap = ev ∧ c.uniformizer.untilt = x ∧ c.e = e ∧ c.unitSeries = unitSeries := by
  obtain ⟨u, rfl⟩ := hx
  have hdvd : (p : A) ∣ u.untilt ^ e := by
    refine v.isUnit.dvd_mul_right.mp ?_
    rw [h, dvd_neg]
  have : IsAdicComplete (span {u}) (PreTilt A p) :=
    PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow hdvd
  refine ⟨TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u,
    TauCeti.WittVector.kisinMap_comp_C _ u,
    by simp [TauCeti.WittVector.kisinMap_X, fontaineTheta_teichmuller],
    fun unitSeries hunit ↦ ⟨ofUntiltPowMulEqNeg hf h unitSeries hunit, by simp⟩⟩

end TauCeti.Perfectoid.Chart
