/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Theta
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular
import TauCeti.RingTheory.Perfectoid.AMax.Reduction
import TauCeti.RingTheory.Perfectoid.Ainf
import TauCeti.RingTheory.Perfectoid.AMax.Contraction

/-!
# The period `τ = φ⁻¹(μ)` in `B⁺_max`

Let `S` be a perfect ring of characteristic `p` and `ε ∈ S`, with `μ = [ε] - 1`, `ξ = xi p ε`,
`τ = φ⁻¹(μ)` and `B⁺_max = BMaxPlus p ε`. If `ξ` is regular modulo `p`, then `τ` is a
nonzerodivisor of `B⁺_max`: it divides `ξ - p`, so `τ y = 0` gives `ξ y = p y`, and `B⁺_max` is
`ξ`-adically separated.

Now let `C` be a complete perfectoid nonarchimedean field with valuation ring `𝒪[C]`, and let the
untilt of `ε ^ (1 / p)` be a primitive `p`-th root of unity. Then `p ≠ 0` in `C`, the map
`A_inf = W(𝒪[C]♭) → B⁺_max` is injective (an element killed in `A_max` lies in every power of
`(p, ξ)`, and `A_inf` is `(p, ξ)`-adically separated), and divisibility by powers of `τ` descends
along Frobenius: if `φ(τ) ^ n ∣ φ(b)` in `B⁺_max`, then `τ ^ n ∣ b`. The case `n = 1` transfers
main's description of `(τ) ⊆ A_inf` by the vanishing of `θ ∘ φ ^ (j + 1)` to `B⁺_max`
(`TauCeti.Perfectoid.BMaxPlus.dvd_of_forall_theta_iterate_frobenius_eq_zero`).

## Main results

* `TauCeti.Perfectoid.BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_mem_nonZeroDivisors`: `τ` is a
  nonzerodivisor of `B⁺_max` when `ξ` is regular modulo `p`.
* `PreTilt.natCast_ne_zero_of_isPrimitiveRoot_untilt`: `p ≠ 0` in `C`.
* `TauCeti.Perfectoid.BMaxPlus.algebraMap_wittVector_injective`: `A_inf → B⁺_max` is injective.
* `TauCeti.Perfectoid.BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_dvd_of_dvd_frobenius`,
  `TauCeti.Perfectoid.BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_pow_dvd_of_dvd_frobenius`:
  `φ(τ) ^ n ∣ φ(b)` implies `τ ^ n ∣ b`.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean`
(`New.Lift.Chart.tau_pow_dvd_of_frobEnd_tau_pow_dvd`), where `C = ℂ_p` and `τ ≠ 0` gives the
nonzerodivisor property in a domain. Here `B⁺_max` is not known to be a domain, so the
nonzerodivisor property of `τ` is proved from that of `ξ`, and the statements are made over any
complete perfectoid field (and any perfect ring for the first one).
-/

public section

open _root_.WittVector
open scoped NormedField Valued

namespace TauCeti.Perfectoid.BMaxPlus

section General

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] (ε : S)

/-- `τ = φ⁻¹(μ)` is a nonzerodivisor of `B⁺_max`: it divides `ξ - p`, so `τ y = 0` gives
`ξ y = p y`, and then every power of `ξ` divides `y`. -/
theorem algebraMap_frobeniusEquiv_symm_mu_mem_nonZeroDivisors
    (hξ : IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)})
      (xi p ε)) :
    algebraMap (WittVector p S) (BMaxPlus p ε)
      ((frobeniusEquiv p S).symm (mu p ε)) ∈ nonZeroDivisors (BMaxPlus p ε) := by
  obtain ⟨r, hr⟩ := frobeniusEquiv_symm_mu_dvd_xi_sub_natCast p ε
  have hp := isUnit_natCast p ε
  refine mem_nonZeroDivisors_iff_right.mpr fun y hy ↦ ?_
  have h1 : algebraMap (WittVector p S) (BMaxPlus p ε) (xi p ε) * y =
      p * y := by
    have h := congrArg (algebraMap (WittVector p S) (BMaxPlus p ε)) hr
    rw [map_sub, map_natCast, map_mul] at h
    linear_combination y * h + algebraMap (WittVector p S) (BMaxPlus p ε) r * hy
  refine eq_zero_of_forall_pow_dvd p ε hξ 0 fun m ↦ ?_
  rw [mul_zero, sub_zero]
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    have hy' : y = ↑hp.unit⁻¹ *
        (algebraMap (WittVector p S) (BMaxPlus p ε) (xi p ε) * y) := by
      rw [h1, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
    refine ⟨↑hp.unit⁻¹ * z, ?_⟩
    calc y = ↑hp.unit⁻¹ *
          (algebraMap (WittVector p S) (BMaxPlus p ε) (xi p ε) * y) := hy'
      _ = _ := by rw [hz]; ring

end General

section PerfectoidField

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C] [Fact ¬IsUnit (p : 𝒪[C])]
  [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) 𝒪[C]]
  (ε : PreTilt 𝒪[C] p)
  (hε : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε)) p)

include hε in
/-- If `φ(τ)` divides `φ(b)` in `B⁺_max`, then `τ = φ⁻¹(μ)` divides `b`. -/
theorem algebraMap_frobeniusEquiv_symm_mu_dvd_of_dvd_frobenius {b : BMaxPlus p ε}
    (h : frobenius p ε (algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p ε)
        ((frobeniusEquiv p (PreTilt 𝒪[C] p)).symm (mu p ε))) ∣ frobenius p ε b) :
    algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p ε)
      ((frobeniusEquiv p (PreTilt 𝒪[C] p)).symm (mu p ε)) ∣ b := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hθ := PreTilt.fontaineTheta_xi_eq_zero ε hε
  obtain ⟨q, hq⟩ := h
  refine dvd_of_forall_theta_iterate_frobenius_eq_zero p ε hξ hθ ?_ (s := fun j ↦ j + 1)
    (fun a ha ↦ PreTilt.frobeniusEquiv_symm_mu_dvd_of_forall_fontaineTheta_iterate_succ_eq_zero
      ε hε ha) fun j ↦ ?_
  · have := hε.neZero'
    exact mem_nonZeroDivisors_of_ne_zero (NeZero.ne _)
  · have hφ (k : ℕ) (a : WittVector p (PreTilt 𝒪[C] p)) :
        (frobenius p ε)^[k] (algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p ε) a) =
          algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p ε)
            ((frobeniusEquiv p (PreTilt 𝒪[C] p))^[k] a) := by
      induction k generalizing a with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          frobenius_algebraMap_wittVector, ih]
    have hε1 : ε.untilt = 1 := by
      rw [← frobeniusEquiv_symm_pow_p (PreTilt 𝒪[C] p) p ε, map_pow, hε.pow_eq_one]
    rw [Function.iterate_succ_apply, hq, frobenius_algebraMap_wittVector,
      RingEquiv.apply_symm_apply, ← RingHom.coe_pow, map_mul, RingHom.coe_pow, hφ, map_mul,
      theta_algebraMap_wittVector,
      PreTilt.fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero ε hε1 j, map_zero, zero_mul]

include hε in
/-- If `φ(τ) ^ n` divides `φ(b)` in `B⁺_max`, then `τ ^ n` divides `b`, for `τ = φ⁻¹(μ)`. -/
theorem algebraMap_frobeniusEquiv_symm_mu_pow_dvd_of_dvd_frobenius {b : BMaxPlus p ε} {n : ℕ}
    (h : frobenius p ε (algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p ε)
        ((frobeniusEquiv p (PreTilt 𝒪[C] p)).symm (mu p ε))) ^ n ∣ frobenius p ε b) :
    algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p ε)
      ((frobeniusEquiv p (PreTilt 𝒪[C] p)).symm (mu p ε)) ^ n ∣ b := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hμ : frobenius p ε (algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p ε)
      ((frobeniusEquiv p (PreTilt 𝒪[C] p)).symm (mu p ε))) ∈ nonZeroDivisors (BMaxPlus p ε) := by
    rw [frobenius_algebraMap_wittVector, RingEquiv.apply_symm_apply,
      mu_eq_xi_mul_frobeniusEquiv_symm p ε, map_mul]
    exact mul_mem (algebraMap_xi_mem_nonZeroDivisors p ε hξ)
      (algebraMap_frobeniusEquiv_symm_mu_mem_nonZeroDivisors p ε hξ)
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    obtain ⟨q, hq⟩ := h
    obtain ⟨b', rfl⟩ := algebraMap_frobeniusEquiv_symm_mu_dvd_of_dvd_frobenius ε hε
      ⟨_ ^ n * q, by rw [hq]; ring⟩
    have hb' : frobenius p ε b' = frobenius p ε
        (algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p ε)
          ((frobeniusEquiv p (PreTilt 𝒪[C] p)).symm (mu p ε))) ^ n * q :=
      (mul_cancel_left_mem_nonZeroDivisors hμ).mp (by rw [← map_mul, hq]; ring)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ⟨q, hb'⟩)


omit [CompleteSpace C] [IsPerfectoidTateRing p C] in
include hε in
/-- `p ≠ 0` in `C`, as `𝒪[C]` contains a primitive `p`-th root of unity. -/
theorem _root_.PreTilt.natCast_ne_zero_of_isPrimitiveRoot_untilt : (p : C) ≠ 0 := fun h ↦ by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact hε.neZero'.out (Subtype.ext (by simpa using h))

omit [CompleteSpace C] [IsPerfectoidTateRing p C] in
include hε in
/-- `A_inf → B⁺_max` is injective: an element of `A_inf` that vanishes in `A_max` lies in every
power of `(p, ξ)`, and `A_inf` is `(p, ξ)`-adically separated. -/
theorem algebraMap_wittVector_injective :
    Function.Injective (algebraMap (WittVector p (PreTilt 𝒪[C] p)) (BMaxPlus p ε)) := by
  have hpC := PreTilt.natCast_ne_zero_of_isPrimitiveRoot_untilt ε hε
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hpu : ¬IsUnit (p : WittVector p (PreTilt 𝒪[C] p)) := fun h ↦
    (Fact.out : ¬IsUnit (p : 𝒪[C])) (by simpa using h.map (fontaineTheta (𝒪[C]) p))
  have hξu : ¬IsUnit (xi p ε) := fun h ↦ by
    simpa [PreTilt.fontaineTheta_xi_eq_zero ε hε] using h.map (fontaineTheta (𝒪[C]) p)
  have := PreTilt.isAdicComplete_span_pair_of_not_isUnit hpC hpu hξu
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ IsHausdorff.haus' (I := Ideal.span
    {(p : WittVector p (PreTilt 𝒪[C] p)), xi p ε}) a fun n ↦ ?_
  have h0 : algebraMap (WittVector p (PreTilt 𝒪[C] p)) (AMax p ε) a = 0 :=
    algebraMap_injective p ε (by rw [← IsScalarTower.algebraMap_apply, ha, map_zero])
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact (AMax.natCast_pow_dvd_algebraMap_iff p ε hξ).mp (h0 ▸ dvd_zero _)

end PerfectoidField

end TauCeti.Perfectoid.BMaxPlus
