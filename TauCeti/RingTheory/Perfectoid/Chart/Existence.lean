/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.WittVector.Primitive.Basic

import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.Perfectoid.Integral.Tilt

/-!
# Construction of charts in `A_inf`

Let `A` be a `p`-adically complete ring in which `p` is not a unit, with tilt `A♭ = PreTilt A p`,
and let `u ∈ A♭` satisfy `p ∣ u.untilt ^ e`. Then `W(A♭)` is `([u])`-adically complete
(`TauCeti.Perfectoid.Chart.isAdicComplete_span_teichmuller_of_dvd_untilt_pow`), so evaluating power
series at `[u]` yields `seriesMapOfDvd : Λ⟦X⟧ →+* W(A♭)` sending `X` to `[u]`, where
`Λ = W(frobeniusFixedSubring A♭ p f)`.

When `A` is integral perfectoid (`IsIntegralPerfectoid p A`) and `u.untilt ^ e * v = -p` for
`v : Aˣ`, any unit series `unitSeries : Λ⟦X⟧ˣ` with `θ(seriesMapOfDvd unitSeries) = v` makes
`E = [u] ^ e * seriesMapOfDvd unitSeries + p` distinguished in `ker θ`, producing a chart
`Chart p A f`. Whenever `x : A` lies in the range of `PreTilt.untilt : A♭ → A` and satisfies
`x ^ e * v = -p`, `x` lifts to `u ∈ A♭` with `θ([u]) = x`, and every unit series lifting `v` under
`θ` then gives a chart `Chart p A f`.

## Main results

* `TauCeti.Perfectoid.Chart.seriesMapOfDvd`, `seriesMapOfDvd_comp_C`, `seriesMapOfDvd_C`,
  `seriesMapOfDvd_X`, `fontaineTheta_seriesMapOfDvd_X`: power-series evaluation `Λ⟦X⟧ →+* W(A♭)`
  at `[u]` and its values on constants, `X`, and under `θ`.
* `TauCeti.Perfectoid.Chart.isDistinguished_teichmuller_pow_mul_add_natCast`: `[u] ^ e * w + p` is
  distinguished whenever `p ∣ u.untilt ^ e`.
* `TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg` (with `ofUntiltPowMulEqNeg_seriesMap`,
  `ofUntiltPowMulEqNeg_uniformizer`, `ofUntiltPowMulEqNeg_e`, `ofUntiltPowMulEqNeg_unitSeries`,
  `ofUntiltPowMulEqNeg_z`): explicit constructor for `Chart p A f` from `u.untilt ^ e * v = -p` and
  a unit series lifting `v` under `θ`.
* `TauCeti.Perfectoid.Chart.exists_of_pow_mul_eq_neg`: a power-series map `ev` with `θ(ev X) = x`
  that becomes a chart for every unit series lifting `v` under `θ`, whenever `x` lies in the range
  of `PreTilt.untilt` and `x ^ e * v = -p`.

## Provenance

Adapted from `New.Lift.exists_algHom_X_eq` and `New.Lift.exists_chart_of_pow_mul_eq_neg` in
`src/Lib/PadicHodge/Kisin/Charts.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `O_C` to arbitrary integral perfectoid
rings `A` using `IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, Progr. Math. 253 (2006).
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Remark 3.11 and §4.
-/

public section

open Ideal PowerSeries _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

/-- Evaluation of power series `Λ⟦X⟧ →+* W(A♭)` at `[u]` in the `([u])`-adic topology. -/
noncomputable def seriesMapOfDvd (f : ℕ) {u : PreTilt A p} {e : ℕ}
    (hdvd : (p : A) ∣ u.untilt ^ e) :
    (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ →+*
      WittVector p (PreTilt A p) :=
  let : Algebra (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))
      (WittVector p (PreTilt A p)) :=
    (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype).toAlgebra
  let : WithIdeal (WittVector p (PreTilt A p)) := ⟨span {teichmuller p u}⟩
  let : UniformSpace (WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) := ⊥
  have hcomp := (IsAdic.isAdicComplete_iff (by rfl)).mp
    (isAdicComplete_span_teichmuller_of_dvd_untilt_pow hdvd)
  have := hcomp.left; have := hcomp.right
  have := DiscreteTopology.instContinuousSMul
    (WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) (WittVector p (PreTilt A p))
  (PowerSeries.aeval (WithIdeal.isTopologicallyNilpotent_of_mem
    (mem_span_singleton_self (teichmuller p u)))).toRingHom

/-- `seriesMapOfDvd` restricts on constant series to `WittVector.map` of the subring inclusion. -/
theorem seriesMapOfDvd_comp_C (f : ℕ) {u : PreTilt A p} {e : ℕ} (hdvd : (p : A) ∣ u.untilt ^ e) :
    (seriesMapOfDvd f hdvd).comp C =
      WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype := by
  refine RingHom.ext fun a ↦ ?_
  simp [seriesMapOfDvd, PowerSeries.coe_aeval, RingHom.algebraMap_toAlgebra]

/-- `seriesMapOfDvd` sends a constant series `C a` to the corresponding Witt vector in `W(A♭)`. -/
@[simp]
theorem seriesMapOfDvd_C (f : ℕ) {u : PreTilt A p} {e : ℕ} (hdvd : (p : A) ∣ u.untilt ^ e)
    (a : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) :
    seriesMapOfDvd f hdvd (C a) =
      WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a :=
  RingHom.congr_fun (seriesMapOfDvd_comp_C f hdvd) a

/-- `seriesMapOfDvd` sends `X` to the Teichmüller lift `[u]`. -/
@[simp]
theorem seriesMapOfDvd_X (f : ℕ) {u : PreTilt A p} {e : ℕ} (hdvd : (p : A) ∣ u.untilt ^ e) :
    seriesMapOfDvd f hdvd X = teichmuller p u := by
  simp [seriesMapOfDvd, PowerSeries.coe_aeval]

/-- Composing `seriesMapOfDvd` with Fontaine's map `θ` sends `X` to `u.untilt`. -/
theorem fontaineTheta_seriesMapOfDvd_X (f : ℕ) {u : PreTilt A p} {e : ℕ}
    (hdvd : (p : A) ∣ u.untilt ^ e) :
    fontaineTheta A p (seriesMapOfDvd f hdvd X) = u.untilt := by
  simp

/-- If `p ∣ u.untilt ^ e`, then `[u] ^ e * w + p` is distinguished in `W(A♭)`. -/
theorem isDistinguished_teichmuller_pow_mul_add_natCast {u : PreTilt A p} {e : ℕ}
    (hdvd : (p : A) ∣ u.untilt ^ e) (w : WittVector p (PreTilt A p)) :
    (teichmuller p u ^ e * w + (p : WittVector p (PreTilt A p))).IsDistinguished := by
  have he : e ≠ 0 := by
    rintro rfl
    exact (Fact.out : ¬IsUnit (p : A)) (isUnit_of_dvd_one (by simpa using hdvd))
  have : IsAdicComplete (span {u}) (PreTilt A p) :=
    PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow hdvd
  rw [add_comm, ← map_pow (teichmuller p)]
  exact WittVector.isDistinguished_p_add_teichmuller_mul_of_isAdicComplete
    ((span {u}).pow_mem_of_mem (mem_span_singleton_self u) e (Nat.pos_of_ne_zero he)) w

/-- Construct `Chart p A f` over an integral perfectoid ring `A` from `u.untilt ^ e * v = -p` and
a unit power series lifting `v` under `θ`. -/
noncomputable def ofUntiltPowMulEqNeg [IsIntegralPerfectoid p A] {f : ℕ} (hf : f ≠ 0)
    {u : PreTilt A p} {e : ℕ} {v : Aˣ} (h : u.untilt ^ e * v = -(p : A))
    (unitSeries : ((WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)ˣ)
    (hunit : fontaineTheta A p
      (seriesMapOfDvd f (natCast_dvd_pow_of_pow_mul_eq_neg v.isUnit h) unitSeries) = v) :
    Chart p A f where
  f_ne_zero := hf
  seriesMap := seriesMapOfDvd f (natCast_dvd_pow_of_pow_mul_eq_neg v.isUnit h)
  seriesMap_comp_C := seriesMapOfDvd_comp_C f _
  uniformizer := u
  seriesMap_X := seriesMapOfDvd_X f _
  e := e
  unitSeries := unitSeries
  ker_fontaineTheta := by
    have hdvd : (p : A) ∣ u.untilt ^ e := natCast_dvd_pow_of_pow_mul_eq_neg v.isUnit h
    have hker : teichmuller p u ^ e * seriesMapOfDvd f hdvd unitSeries +
        (p : WittVector p (PreTilt A p)) ∈
        RingHom.ker (fontaineTheta A p) := by
      rw [RingHom.mem_ker, map_add, map_mul, map_pow, fontaineTheta_teichmuller, hunit,
        map_natCast, h, neg_add_cancel]
    exact (IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished hker).mpr
      (isDistinguished_teichmuller_pow_mul_add_natCast hdvd _)

/-- The `seriesMap` of `ofUntiltPowMulEqNeg` is `seriesMapOfDvd`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_seriesMap [IsIntegralPerfectoid p A] {f : ℕ} (hf : f ≠ 0)
    {u : PreTilt A p} {e : ℕ} {v : Aˣ} (h : u.untilt ^ e * v = -(p : A))
    (unitSeries : ((WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)ˣ)
    (hunit : fontaineTheta A p
      (seriesMapOfDvd f (natCast_dvd_pow_of_pow_mul_eq_neg v.isUnit h) unitSeries) = v) :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).seriesMap =
      seriesMapOfDvd f (natCast_dvd_pow_of_pow_mul_eq_neg v.isUnit h) :=
  (rfl)

/-- The `uniformizer` of `ofUntiltPowMulEqNeg` is `u`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_uniformizer [IsIntegralPerfectoid p A] {f : ℕ} (hf : f ≠ 0)
    {u : PreTilt A p} {e : ℕ} {v : Aˣ} (h : u.untilt ^ e * v = -(p : A))
    (unitSeries : ((WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)ˣ)
    (hunit : fontaineTheta A p
      (seriesMapOfDvd f (natCast_dvd_pow_of_pow_mul_eq_neg v.isUnit h) unitSeries) = v) :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).uniformizer = u :=
  (rfl)

/-- The exponent `e` of `ofUntiltPowMulEqNeg` is `e`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_e [IsIntegralPerfectoid p A] {f : ℕ} (hf : f ≠ 0)
    {u : PreTilt A p} {e : ℕ} {v : Aˣ} (h : u.untilt ^ e * v = -(p : A))
    (unitSeries : ((WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)ˣ)
    (hunit : fontaineTheta A p
      (seriesMapOfDvd f (natCast_dvd_pow_of_pow_mul_eq_neg v.isUnit h) unitSeries) = v) :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).e = e :=
  (rfl)

/-- The `unitSeries` of `ofUntiltPowMulEqNeg` is `unitSeries`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_unitSeries [IsIntegralPerfectoid p A] {f : ℕ} (hf : f ≠ 0)
    {u : PreTilt A p} {e : ℕ} {v : Aˣ} (h : u.untilt ^ e * v = -(p : A))
    (unitSeries : ((WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)ˣ)
    (hunit : fontaineTheta A p
      (seriesMapOfDvd f (natCast_dvd_pow_of_pow_mul_eq_neg v.isUnit h) unitSeries) = v) :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).unitSeries = unitSeries :=
  (rfl)

/-- The uniformizer coordinate `z` of `ofUntiltPowMulEqNeg` is `[u]`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_z [IsIntegralPerfectoid p A] {f : ℕ} (hf : f ≠ 0)
    {u : PreTilt A p} {e : ℕ} {v : Aˣ} (h : u.untilt ^ e * v = -(p : A))
    (unitSeries : ((WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)ˣ)
    (hunit : fontaineTheta A p
      (seriesMapOfDvd f (natCast_dvd_pow_of_pow_mul_eq_neg v.isUnit h) unitSeries) = v) :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).z = teichmuller p u := by
  simp [Chart.z_def]

/-- **Charts from an Eisenstein relation, given a unit series.** Over an integral perfectoid ring
`A`, if `x : A` lies in the range of `PreTilt.untilt` and satisfies `x ^ e * v = -p`, then there
exists `ev : Λ⟦X⟧ →+* W(A♭)` with `θ(ev X) = x` such that every unit series `unitSeries : Λ⟦X⟧ˣ`
with `θ(ev unitSeries) = v` completes `ev` to a chart `Chart p A f`. -/
theorem exists_of_pow_mul_eq_neg [IsIntegralPerfectoid p A]
    {f : ℕ} (hf : f ≠ 0) {x : A} (hx : x ∈ Set.range (PreTilt.untilt : PreTilt A p → A))
    {e : ℕ} {v : Aˣ} (h : x ^ e * v = -(p : A)) :
    ∃ ev : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ →+*
        WittVector p (PreTilt A p),
      fontaineTheta A p (ev X) = x ∧
      ∀ unitSeries : ((WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)ˣ,
        fontaineTheta A p (ev unitSeries) = v →
        ∃ c : Chart p A f,
          c.seriesMap = ev ∧ c.uniformizer.untilt = x ∧ c.e = e ∧ c.unitSeries = unitSeries := by
  obtain ⟨u, rfl⟩ := hx
  refine ⟨seriesMapOfDvd f (natCast_dvd_pow_of_pow_mul_eq_neg v.isUnit h),
    fontaineTheta_seriesMapOfDvd_X f _, fun unitSeries hunit ↦
    ⟨ofUntiltPowMulEqNeg hf h unitSeries hunit, by simp⟩⟩

end TauCeti.Perfectoid.Chart
