/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Divisibility
public import TauCeti.RingTheory.Perfectoid.Chart

import TauCeti.RingTheory.Perfectoid.AMax.Reduction
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

/-!
# Divisibility by `z` in `A_inf` and in `B⁺_max` for a chart

Let `c` be a chart in `A_inf = W(A♭)` (`TauCeti.Perfectoid.Chart`), with `z = c.z = [ϖ♭]` and
`E = c.E = z ^ e A(z) + p`, and let `ε ∈ A♭`, with `B⁺_max = BMaxPlus p ε`. Since `z` is a
Teichmüller representative over the perfect ring `A♭`, both `p` and `E` are regular modulo `z`.
Suppose that `ξ = xi p ε` is regular modulo `p` and that `E` is a unit multiple of `ξ`, as for
`A = O_C` and `ε` a compatible system of `p`-power roots of unity
(`TauCeti.Perfectoid.Chart.associated_E_xi`). Then `ξ ≡ p u` modulo `z` for a unit `u`, and
`ξ - p u = z ^ e A(z) u`. Hence an element `a` of `A_inf` with `z ∣ E ^ k a` in `B⁺_max` is
divisible by `z` in `A_inf`, and an element of `B⁺_max` divisible by every power of `z` is zero.

## Main results

* `TauCeti.Perfectoid.Chart.z_dvd_of_dvd_natCast_mul`,
  `TauCeti.Perfectoid.Chart.z_dvd_of_dvd_E_mul`: `p` and `E` are regular modulo `z` in `A_inf`.
* `TauCeti.Perfectoid.Chart.xi_sub_natCast_mul_eq_z_pow_mul`: `ξ - p u = z ^ e A(z) u` when
  `E u = ξ`.
* `TauCeti.Perfectoid.Chart.z_dvd_of_algebraMap_dvd_E_pow_mul`: if `z ∣ E ^ k a` in `B⁺_max`,
  then `z ∣ a` in `A_inf`.
* `TauCeti.Perfectoid.Chart.eq_zero_of_forall_z_pow_dvd`: an element of `B⁺_max` divisible by
  every power of `z` is zero.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Kisin/Bicommutant.lean` (`New.Lift.Chart.eq_zero_of_z_pow_dvd`,
`New.Lift.Chart.dvd_of_dvd_E_pow_mul`, `New.Lift.Chart.z_dvd_of_dvd_E_pow_mul`), stated for a
chart over any `p`-adically complete ring `A` with the conditions on `ε` above. In place of the
primality of `p` and `ξ` in `A_inf` for `A = O_C`, the regularity of `p` and `E` modulo `z` comes
from the Teichmüller coordinates (`WittVector.teichmuller_dvd_mul_natCast_pow_iff`).
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] {f : ℕ} (c : Chart p A f)

/-- `p` is regular modulo `z` in `A_inf`: if `z ∣ p x`, then `z ∣ x`. -/
theorem z_dvd_of_dvd_natCast_mul {x : WittVector p (PreTilt A p)} (h : c.z ∣ p * x) :
    c.z ∣ x := by
  rw [z_def] at h ⊢
  exact teichmuller_dvd_mul_natCast_pow_iff.mp (by rwa [pow_one, mul_comm])

/-- `E` is regular modulo `z` in `A_inf`: if `z ∣ E x`, then `z ∣ x`. -/
theorem z_dvd_of_dvd_E_mul {x : WittVector p (PreTilt A p)} (h : c.z ∣ c.E * x) : c.z ∣ x := by
  refine c.z_dvd_of_dvd_natCast_mul ?_
  have := dvd_sub h (c.z_dvd_E_sub_p.mul_right x)
  rwa [← sub_mul, sub_sub_cancel] at this

/-- If `E u = ξ`, then `ξ - p u = z ^ e A(z) u`. -/
theorem xi_sub_natCast_mul_eq_z_pow_mul {ε : PreTilt A p} {u : WittVector p (PreTilt A p)}
    (hu : c.E * u = xi p ε) : xi p ε - p * u = c.z ^ c.e * (c.seriesMap c.unitSeries * u) := by
  rw [← hu, E_def]
  ring

variable {ε : PreTilt A p}
  (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
    (xi p ε))
  (hE : Associated c.E (xi p ε))

include hξ hE

/-- If `ξ` is regular modulo `p` and `E` is a unit multiple of `ξ`, and `z ∣ E ^ k a` in `B⁺_max`
for some `a ∈ A_inf`, then `z ∣ a` in `A_inf`. -/
theorem z_dvd_of_algebraMap_dvd_E_pow_mul {k : ℕ} {a : WittVector p (PreTilt A p)}
    (h : algebraMap _ (BMaxPlus p ε) c.z ∣ algebraMap _ (BMaxPlus p ε) (c.E ^ k * a)) :
    c.z ∣ a := by
  obtain ⟨u, hu⟩ := hE
  refine BMaxPlus.dvd_of_algebraMap_dvd_pow_mul p ε hξ (fun _ ↦ c.z_dvd_of_dvd_natCast_mul)
    (fun _ ↦ c.z_dvd_of_dvd_E_mul) (b := u) ?_ h
  rw [c.xi_sub_natCast_mul_eq_z_pow_mul hu]
  exact (dvd_pow_self _ c.e_ne_zero).mul_right _

/-- If `ξ` is regular modulo `p` and `E` is a unit multiple of `ξ`, then an element of `B⁺_max`
divisible by every power of `z` is zero. -/
theorem eq_zero_of_forall_z_pow_dvd {y : BMaxPlus p ε}
    (h : ∀ n : ℕ, algebraMap _ (BMaxPlus p ε) c.z ^ n ∣ y) : y = 0 := by
  obtain ⟨u, hu⟩ := hE
  refine BMaxPlus.eq_zero_of_forall_pow_dvd p ε hξ u fun m ↦ ?_
  -- `ξ - p u` is `z ^ e` times a unit
  have hunit : IsUnit (algebraMap _ (BMaxPlus p ε) (c.seriesMap c.unitSeries * u)) :=
    ((c.unitSeries.isUnit.map c.seriesMap).mul u.isUnit).map _
  rw [c.xi_sub_natCast_mul_eq_z_pow_mul hu, map_mul, mul_pow, (hunit.pow m).mul_right_dvd,
    map_pow, ← pow_mul]
  exact h _

end TauCeti.Perfectoid.Chart
