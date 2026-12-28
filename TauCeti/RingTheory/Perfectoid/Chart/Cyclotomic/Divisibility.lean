/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax
public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Level

import TauCeti.Algebra.Divisibility.PowCancel
import TauCeti.RingTheory.Perfectoid.AMax.Divisibility
import TauCeti.RingTheory.Perfectoid.AMax.Reduction
import TauCeti.RingTheory.Perfectoid.Chart.Divisibility
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel

/-!
# Divisibility by `φ⁻¹(μ) z ^ n` in `A_inf` and in `B⁺_max` for a chart

Let `C` be a complete perfectoid field, `c` a chart over `𝒪[C]` with uniformizer `z` and Eisenstein
element `E`, and let `ε ∈ 𝒪[C]♭` with `(ε ^ (1 / p))♯` a primitive `p`-th root of unity,
`μ = [ε] - 1`. If `φ⁻¹(μ) z ^ n` divides `E ^ k a` in `B⁺_max` for some `a ∈ A_inf`, then it divides
`a` in `A_inf`. For `φ⁻¹(μ)` this holds because an element of `A_inf` is divisible by `φ⁻¹(μ)` when
`θ ∘ φ ^ (j + 1)` kills it for all `j`, while these maps do not kill `p` and `E`. The powers of `z`
are then cancelled one at a time by `TauCeti.Perfectoid.Chart.z_dvd_of_algebraMap_dvd_E_pow_mul`.

## Main results

* `TauCeti.Perfectoid.Chart.frobeniusEquiv_symm_mu_dvd_of_algebraMap_dvd_E_pow_mul`: if
  `φ⁻¹(μ) ∣ E ^ k a` in `B⁺_max`, then `φ⁻¹(μ) ∣ a` in `A_inf`.
* `TauCeti.Perfectoid.Chart.frobeniusEquiv_symm_mu_mul_z_pow_dvd_of_algebraMap_dvd_E_pow_mul`: if
  `φ⁻¹(μ) z ^ n ∣ E ^ k a` in `B⁺_max`, then `φ⁻¹(μ) z ^ n ∣ a` in `A_inf`.

## Provenance

Adapted from `New.Lift.Chart.tau_pow_mul_z_pow_dvd_of_dvd_E_pow_mul` in
`src/Lib/PadicHodge/RadiusLemma.lean` of the community GRH project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

open _root_.WittVector
open scoped NormedField Valued

namespace TauCeti.Perfectoid.Chart

section PerfectoidField

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]
  {f : ℕ} (c : Chart p 𝒪[C] f) {ε : PreTilt (𝒪[C]) p}
  (hε : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)

local notation "W" => WittVector p (PreTilt (𝒪[C]) p)
local notation "ι" => algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε)
local notation "τ" => RingEquiv.symm (frobeniusEquiv p (PreTilt (𝒪[C]) p)) (mu p ε)

include hε in
/-- **Descent of divisibility by `φ⁻¹(μ)`.** If `φ⁻¹(μ)` divides `E ^ k a` in `B⁺_max`, for
`a ∈ A_inf`, then it divides `a` in `A_inf`. -/
theorem frobeniusEquiv_symm_mu_dvd_of_algebraMap_dvd_E_pow_mul {k : ℕ} {a : W}
    (h : ι τ ∣ ι (c.E ^ k * a)) : τ ∣ a := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hε1 := PreTilt.untilt_eq_one_of_isPrimitiveRoot ε hε
  have := hε.neZero'
  have hp : (p : 𝒪[C]) ≠ 0 := NeZero.ne _
  -- `θ ∘ φ ^ (j + 1)` kills the multiples of `φ⁻¹(μ)`, and does not kill `p` and `E`
  have htheta {a : W} (h : τ ∣ a) (j : ℕ) :
      fontaineTheta (𝒪[C]) p ((frobeniusEquiv p (PreTilt (𝒪[C]) p))^[j + 1] a) = 0 := by
    obtain ⟨b, rfl⟩ := h
    rw [iterate_map_mul, Function.iterate_succ_apply, RingEquiv.apply_symm_apply, map_mul,
      PreTilt.fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero ε hε1 j, zero_mul]
  refine BMaxPlus.dvd_of_algebraMap_dvd_pow_mul p ε hξ (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (b := 1) (by rw [mul_one]; exact frobeniusEquiv_symm_mu_dvd_xi_sub_natCast p ε) h
  · refine PreTilt.frobeniusEquiv_symm_mu_dvd_of_forall_fontaineTheta_iterate_succ_eq_zero ε hε
      fun j ↦ ?_
    have := htheta hx j
    rwa [iterate_map_mul, Function.iterate_fixed (map_natCast _ p), map_mul, map_natCast,
      mul_eq_zero, or_iff_right hp] at this
  · refine PreTilt.frobeniusEquiv_symm_mu_dvd_of_forall_fontaineTheta_iterate_succ_eq_zero ε hε
      fun j ↦ ?_
    have := htheta hx j
    obtain ⟨u, hu⟩ := c.associated_E_xi ε hε
    have hE : fontaineTheta (𝒪[C]) p ((frobeniusEquiv p (PreTilt (𝒪[C]) p))^[j + 1] c.E) ≠ 0 :=
      fun h0 ↦ hp <| by
        rw [← PreTilt.fontaineTheta_iterate_frobeniusEquiv_succ_xi ε hε1 j, ← hu, iterate_map_mul,
          map_mul, h0, zero_mul]
    rwa [iterate_map_mul, map_mul, mul_eq_zero, or_iff_right hE] at this

include hε in
/-- **Descent of divisibility by `φ⁻¹(μ) z ^ n`.** If `φ⁻¹(μ) z ^ n` divides `E ^ k a` in
`B⁺_max`, for `a ∈ A_inf`, then it divides `a` in `A_inf`. -/
theorem frobeniusEquiv_symm_mu_mul_z_pow_dvd_of_algebraMap_dvd_E_pow_mul {n k : ℕ} {a : W}
    (h : ι (τ * c.z ^ n) ∣ ι (c.E ^ k * a)) : τ * c.z ^ n ∣ a := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  obtain ⟨b, rfl⟩ := c.frobeniusEquiv_symm_mu_dvd_of_algebraMap_dvd_E_pow_mul hε
    ((map_dvd ι (dvd_mul_right _ _)).trans h)
  refine mul_dvd_mul_left _ ((ι : W →+* BMaxPlus p ε).toMonoidHom.pow_dvd_of_map_dvd_pow_mul
    (E := c.E) (isRegular_iff_mem_nonZeroDivisors.mpr
      (c.algebraMap_z_mem_nonZeroDivisors hξ (c.associated_E_xi ε hε))).left
    (fun h' ↦ c.z_dvd_of_algebraMap_dvd_E_pow_mul hξ (c.associated_E_xi ε hε).dvd h') (k := k) ?_)
  -- cancel `φ⁻¹(μ)`, a nonzerodivisor of `B⁺_max`
  obtain ⟨d, hd⟩ := h
  refine ⟨d, (isRegular_iff_mem_nonZeroDivisors.mpr
    (BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_mem_nonZeroDivisors p ε hξ)).left ?_⟩
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_mul, map_pow] at hd ⊢
  linear_combination hd

end PerfectoidField

end TauCeti.Perfectoid.Chart
