/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMax.Plus

import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Divisibility
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Reduction

/-!
# Divisibility by `z` in `A_inf` and in `B⁺_max` for a chart

Let `c` be a chart in `A_inf = W(A♭)` (`TauCeti.Perfectoid.Chart`), with `z = c.z = [ϖ♭]` and
`E = c.E = z ^ e A(z) + p`, and let `B⁺_max` be the period ring of `A`. Suppose that `p, E` is a
weakly regular sequence in `A_inf`, which holds if `p` is a nonzerodivisor of `A`
(`TauCeti.Perfectoid.Chart.isWeaklyRegular_natCast_E`). Since `z` is a Teichmüller representative
over the perfect ring `A♭`, both `p` and `E` are regular modulo `z`. As `E` generates the kernel of
Fontaine's map and `E ≡ p` modulo `z`, an element `a` of `A_inf` with `z ∣ E ^ k a` in `B⁺_max` is
divisible by `z` in `A_inf`. As `E - p` is `z ^ e` times a unit, an element of `B⁺_max` divisible by
every power of `z` is zero.

## Main results

* `z_dvd_of_algebraMap_dvd_E_pow_mul`: if `z ∣ E ^ k a` in `B⁺_max`, then `z ∣ a` in `A_inf`.
* `eq_zero_of_forall_z_pow_dvd`: an element of `B⁺_max` divisible by every power of `z` is zero.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Kisin/Bicommutant.lean` (`New.Lift.Chart.eq_zero_of_z_pow_dvd`,
`New.Lift.Chart.dvd_of_dvd_E_pow_mul`, `New.Lift.Chart.z_dvd_of_dvd_E_pow_mul`), stated for a
chart over any `p`-adically complete ring `A` without `p`-torsion. In place of the
primality of `p` and `ξ` in `A_inf` for `A = O_C`, the regularity of `p` and `E` modulo `z` comes
from the Teichmüller coordinates (`TauCeti.Perfectoid.Chart.z_dvd_of_dvd_natCast_mul`).
-/

public section

open _root_.WittVector
open RingTheory.Sequence (IsWeaklyRegular)
open TauCeti.periodMaxEnvelopeOfIdeal (Completion)

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] {f : ℕ} (c : Chart p A f)

variable (hpE : IsWeaklyRegular (WittVector p (PreTilt A p))
  [(p : WittVector p (PreTilt A p)), c.E])

include hpE

/-- If `p, E` is weakly regular in `A_inf` and `z ∣ E ^ k a` in `B⁺_max` for some `a ∈ A_inf`, then
`z ∣ a` in `A_inf`. -/
theorem z_dvd_of_algebraMap_dvd_E_pow_mul {k : ℕ} {a : WittVector p (PreTilt A p)}
    (h : algebraMap _ (BMaxPlus p A) c.z ∣ algebraMap _ (BMaxPlus p A) (c.E ^ k * a)) :
    c.z ∣ a :=
  Completion.dvd_of_algebraMap_dvd_pow_mul (ξ := ⟨c.E, c.fontaineTheta_E⟩) (b := 1)
    c.ker_fontaineTheta_eq_span_E hpE
    (fun _ ↦ c.z_dvd_of_dvd_natCast_mul) (fun _ ↦ c.z_dvd_of_dvd_E_mul)
    (by simpa using c.z_dvd_E_sub_p) h

/-- If `p, E` is weakly regular in `A_inf`, then an element of `B⁺_max` divisible by every power of
`z` is zero. -/
theorem eq_zero_of_forall_z_pow_dvd {y : BMaxPlus p A}
    (h : ∀ n : ℕ, algebraMap _ (BMaxPlus p A) c.z ^ n ∣ y) : y = 0 := by
  refine Completion.eq_zero_of_forall_pow_dvd (ξ := ⟨c.E, c.fontaineTheta_E⟩)
    c.ker_fontaineTheta_eq_span_E hpE 1 fun m ↦ ?_
  -- `E - p` is `z ^ e` times a unit
  have hunit : IsUnit (algebraMap _ (BMaxPlus p A) (c.seriesMap c.unitSeries)) :=
    (c.unitSeries.isUnit.map c.seriesMap).map _
  have hdvd : algebraMap _ (BMaxPlus p A) (c.E - p * 1) ^ m ∣ y := by
    rw [mul_one, c.E_def, add_sub_cancel_right, map_mul, mul_pow, (hunit.pow m).mul_right_dvd,
      map_pow, ← pow_mul]
    exact h _
  exact hdvd

end TauCeti.Perfectoid.Chart
