/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Divisibility
public import TauCeti.RingTheory.Perfectoid.Chart

import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.Perfectoid.AMax.Frobenius.Twist
import TauCeti.RingTheory.Perfectoid.AMax.Reduction
import TauCeti.RingTheory.Perfectoid.AMax.Theta
import TauCeti.RingTheory.Perfectoid.Chart.ShiftedTheta

/-!
# Divisibility by `z` in `A_inf`, `A_max` and `B⁺_max` for a chart

Let `c` be a chart in `A_inf = W(A♭)` (`TauCeti.Perfectoid.Chart`), with `z = c.z = [ϖ♭]` and
`E = c.E = z ^ e A(z) + p`, and let `ε ∈ A♭`, with `B⁺_max = BMaxPlus p ε`. Since `z` is a
Teichmüller representative over the perfect ring `A♭`, both `p` and `E` are regular modulo `z`.
Suppose that `ξ = xi p ε` is regular modulo `p`. If `E ∣ ξ`, say `E u = ξ`, then `ξ ≡ p u` modulo
`z`, as `ξ - p u = z ^ e A(z) u`; hence an element `a` of `A_inf` with `z ∣ E ^ k a` in `B⁺_max` is
divisible by `z` in `A_inf`. If moreover `u` is a unit, that is, `E` is a unit multiple of `ξ`, then
an element of `B⁺_max` divisible by every power of `z` is zero, `z` is a nonzerodivisor of `B⁺_max`,
and `p ^ n` divides `z ^ N` in `A_max` for `e n ≤ N`. Both hypotheses hold for `A = O_C`
and `ε` a compatible system of primitive `p`-power roots of unity
(`PreTilt.isSMulRegular_xi_of_untilt_ne_one`, `TauCeti.Perfectoid.Chart.associated_E_xi`).

The facts on `A_inf` used here, `TauCeti.Perfectoid.Chart.z_dvd_of_dvd_natCast_mul`,
`TauCeti.Perfectoid.Chart.z_dvd_of_dvd_E_mul` and
`TauCeti.Perfectoid.Chart.xi_sub_natCast_mul_eq_z_pow_mul`, are in
`TauCeti/RingTheory/Perfectoid/Chart.lean`.

## Main results

* `TauCeti.Perfectoid.Chart.z_dvd_of_algebraMap_dvd_E_pow_mul`: if `z ∣ E ^ k a` in `B⁺_max`,
  then `z ∣ a` in `A_inf`.
* `TauCeti.Perfectoid.Chart.eq_zero_of_forall_z_pow_dvd`: an element of `B⁺_max` divisible by
  every power of `z` is zero.
* `TauCeti.Perfectoid.Chart.isHausdorff_span_algebraMap_z`: `B⁺_max` is `z`-adically Hausdorff.
* `TauCeti.Perfectoid.Chart.algebraMap_z_mem_nonZeroDivisors`: `z` is a nonzerodivisor of `B⁺_max`.
* `TauCeti.Perfectoid.Chart.natCast_pow_dvd_algebraMap_z_pow`: `p ^ n ∣ z ^ N` in `A_max` when
  `e n ≤ N`.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Kisin/Bicommutant.lean` (`New.Lift.Chart.eq_zero_of_z_pow_dvd`,
`New.Lift.Chart.dvd_of_dvd_E_pow_mul`, `New.Lift.Chart.z_dvd_of_dvd_E_pow_mul`), stated for a
chart over any `p`-adically complete ring `A` with the conditions on `ε` above. In place of the
primality of `p` and `ξ` in `A_inf` for `A = O_C`, the regularity of `p` and `E` modulo `z` comes
from the Teichmüller coordinates (`TauCeti.Perfectoid.Chart.z_dvd_of_dvd_natCast_mul`).
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] {f : ℕ} (c : Chart p A f)

variable {ε : PreTilt A p}
  (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
    (xi p ε))

include hξ

/-- If `ξ` is regular modulo `p`, `E ∣ ξ`, and `z ∣ E ^ k a` in `B⁺_max` for some `a ∈ A_inf`, then
`z ∣ a` in `A_inf`. -/
theorem z_dvd_of_algebraMap_dvd_E_pow_mul (hE : c.E ∣ xi p ε) {k : ℕ}
    {a : WittVector p (PreTilt A p)}
    (h : algebraMap _ (BMaxPlus p ε) c.z ∣ algebraMap _ (BMaxPlus p ε) (c.E ^ k * a)) :
    c.z ∣ a := by
  obtain ⟨u, hu⟩ := hE
  refine BMaxPlus.dvd_of_algebraMap_dvd_pow_mul p ε hξ (fun _ ↦ c.z_dvd_of_dvd_natCast_mul)
    (fun _ ↦ c.z_dvd_of_dvd_E_mul) (b := u) ?_ h
  rw [c.xi_sub_natCast_mul_eq_z_pow_mul hu.symm]
  exact (dvd_pow_self _ c.e_ne_zero).mul_right _

/-- If `ξ` is regular modulo `p` and `E` is a unit multiple of `ξ`, then an element of `B⁺_max`
divisible by every power of `z` is zero. -/
theorem eq_zero_of_forall_z_pow_dvd (hE : Associated c.E (xi p ε)) {y : BMaxPlus p ε}
    (h : ∀ n : ℕ, algebraMap _ (BMaxPlus p ε) c.z ^ n ∣ y) : y = 0 := by
  obtain ⟨u, hu⟩ := hE
  refine BMaxPlus.eq_zero_of_forall_pow_dvd p ε hξ u fun m ↦ ?_
  -- `ξ - p u` is `z ^ e` times a unit
  have hunit : IsUnit (algebraMap _ (BMaxPlus p ε) (c.seriesMap c.unitSeries * u)) :=
    ((c.unitSeries.isUnit.map c.seriesMap).mul u.isUnit).map _
  rw [c.xi_sub_natCast_mul_eq_z_pow_mul hu, map_mul, mul_pow, (hunit.pow m).mul_right_dvd,
    map_pow, ← pow_mul]
  exact h _

/-- If `ξ` is regular modulo `p` and `E` is a unit multiple of `ξ`, then `B⁺_max` is `z`-adically
Hausdorff. By `IsHausdorff.of_le` it is then `x`-adically Hausdorff for every multiple `x` of
`z`. -/
theorem isHausdorff_span_algebraMap_z (hE : Associated c.E (xi p ε)) :
    IsHausdorff (Ideal.span {algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z})
      (BMaxPlus p ε) :=
  ⟨fun y hy ↦ c.eq_zero_of_forall_z_pow_dvd hξ hE fun n ↦
    by simpa using (TauCeti.sModEq_span_singleton_pow_iff _ _ _ n).mp (hy n)⟩

/-- If `ξ` is regular modulo `p` and `E` is a unit multiple of `ξ`, then the image of `z` in
`B⁺_max` is a nonzerodivisor, as `θ (z)` is a unit of `A[1/p]`. -/
theorem algebraMap_z_mem_nonZeroDivisors (hE : Associated c.E (xi p ε)) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z ∈
      nonZeroDivisors (BMaxPlus p ε) := by
  have hker : RingHom.ker (fontaineTheta A p) = Ideal.span {xi p ε} := by
    obtain ⟨u, hu⟩ := hE
    rw [c.ker_fontaineTheta_eq_span_E, ← hu, Ideal.span_singleton_mul_right_unit u.isUnit]
  have hθ : fontaineTheta A p (xi p ε) = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact Ideal.mem_span_singleton_self _
  refine BMaxPlus.mem_nonZeroDivisors_of_theta_mem_nonZeroDivisors p ε hξ hθ hker ?_
  rw [BMaxPlus.theta_algebraMap_wittVector]
  exact (c.isUnit_algebraMap_fontaineTheta_iterate_frobeniusEquiv_z 0).mem_nonZeroDivisors

omit hξ in
/-- If `E` is a unit multiple of `ξ`, then `p ^ n` divides `z ^ N` in `A_max` for `e n ≤ N`, since
`z ^ e ∈ (p, E) = (p, ξ)` and `p` divides `ξ` in `A_max`. -/
theorem natCast_pow_dvd_algebraMap_z_pow (hE : Associated c.E (xi p ε)) {n N : ℕ}
    (h : c.e * n ≤ N) :
    (p : AMax p ε) ^ n ∣ algebraMap (WittVector p (PreTilt A p)) (AMax p ε) (c.z ^ N) := by
  obtain ⟨u, hu⟩ := hE
  have hmem : c.z ^ c.e ∈ Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε} := by
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp c.z_pow_mem_span_E_p
    exact Ideal.mem_span_pair.mpr ⟨b, a * ↑u⁻¹, by
      linear_combination hab - a * ↑u⁻¹ * hu + a * c.E * u.inv_mul⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  refine AMax.natCast_pow_dvd_algebraMap_of_mem_span_pow p ε ?_
  rw [pow_add, pow_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hmem n)

end TauCeti.Perfectoid.Chart
