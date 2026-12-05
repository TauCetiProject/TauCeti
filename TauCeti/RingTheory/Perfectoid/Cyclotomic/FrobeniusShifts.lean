/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period

import Mathlib.RingTheory.Ideal.Prime
import TauCeti.Algebra.GroupWithZero.Divisibility.Iterate

/-!
# Frobenius-shift divisibility and coprimality for cyclotomic periods

Divisibility and coprimality laws for Frobenius translates `φ^a E` of a generator `E` of Fontaine's
kernel `ker θ` and the shifted cyclotomic period `φ⁻¹(μ(ε))` in `W(A♭)`. These facts control
`φ`-twisted ideals and prove pairwise coprimality of the translates `φ^a E` as needed in
Breuil–Kisin module and crystalline de Rham comparison arguments.

## Main results

* `TauCeti.Perfectoid.teichmuller_mul_frobeniusEquiv_symm_mu_dvd_frobeniusEquiv_pow`:
  `[ϖ] * φ⁻¹(μ(ε))` divides its `a`-th Frobenius translate in `W(S)`.
* `TauCeti.Perfectoid.not_frobeniusEquiv_pow_dvd_natCast`: `φ^a E ∤ p` whenever `(p : A) ≠ 0`.
* `TauCeti.Perfectoid.dvd_iterate_succ_frobeniusEquiv_symm_mu`: `E ∣ φ^[c + 1] (φ⁻¹(μ(ε)))`.
* `TauCeti.Perfectoid.frobeniusEquiv_pow_dvd_frobeniusEquiv_pow_frobeniusEquiv_symm_mu`:
  `φ^a E ∣ φ^b (φ⁻¹(μ(ε)))` whenever `a < b`.
* `TauCeti.Perfectoid.not_frobeniusEquiv_pow_dvd_frobeniusEquiv_pow_of_ne`: distinct Frobenius
  translates `φ^a E` and `φ^b E` do not divide each other over a domain `A`.
* `TauCeti.Perfectoid.not_frobeniusEquiv_pow_dvd_teichmuller_mul_frobeniusEquiv_symm_mu`:
  `φ^a E ∤ [ϖ] * φ⁻¹(μ(ε))` over a domain `A` when `ϖ♯ ≠ 0` and `(ε ^ (1 / p))♯ ≠ 1`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean` (`not_frobE_dvd_p`, `frobE_dvd_phi_pow_tau`,
`not_frobE_dvd_frobE_of_ne`, `zTau_dvd_phi_pow_smul`, `not_frobE_dvd_zTau`).
-/

public section

namespace TauCeti.Perfectoid

open _root_.WittVector

/-- For any `ϖ, ε : S` in a perfect ring of characteristic `p`, `[ϖ] * φ⁻¹(μ(ε))` divides its
`a`-th Frobenius translate in `W(S)`. -/
theorem teichmuller_mul_frobeniusEquiv_symm_mu_dvd_frobeniusEquiv_pow {p : ℕ} [Fact p.Prime]
    {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] (ϖ ε : S) (a : ℕ) :
    teichmuller p ϖ * (frobeniusEquiv p S).symm (mu p ε) ∣
      (frobeniusEquiv p S ^ a) (teichmuller p ϖ * (frobeniusEquiv p S).symm (mu p ε)) := by
  have hz : teichmuller p ϖ ∣ (frobeniusEquiv p S) (teichmuller p ϖ) := by
    rw [WittVector.frobeniusEquiv_apply, frobenius_teichmuller]
    exact dvd_pow_self _ (Fact.out : p.Prime).ne_zero
  have hτ : (frobeniusEquiv p S).symm (mu p ε) ∣
      (frobeniusEquiv p S) ((frobeniusEquiv p S).symm (mu p ε)) :=
    ⟨xi p ε, by rw [RingEquiv.apply_symm_apply, mul_comm, ← mu_eq_xi_mul_frobeniusEquiv_symm]⟩
  rw [RingAut.coe_pow]
  exact TauCeti.dvd_iterate_of_dvd_apply (frobeniusEquiv p S)
    (by rw [map_mul]; exact mul_dvd_mul hz hτ) a

section FontaineTheta

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A]

local notation "A♭" => PreTilt A p
local notation "𝕎" => _root_.WittVector p

/-- If `ker θ = (E)` and `(p : A) ≠ 0`, then no Frobenius translate `φ^a E` divides `p`. -/
theorem not_frobeniusEquiv_pow_dvd_natCast {E : 𝕎 A♭}
    (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {E}) (hp : (p : A) ≠ 0) (a : ℕ) :
    ¬(frobeniusEquiv p A♭ ^ a) E ∣ (p : 𝕎 A♭) := by
  rw [TauCeti.WittVector.frobeniusEquiv_pow_dvd_iff_fontaineThetaShifted_eq_zero hker a,
    map_natCast]
  exact hp

/-- If `ker θ = (E)` and `ε♯ = 1`, then `E ∣ φ^[c + 1] (φ⁻¹(μ(ε)))` for every `c : ℕ`. -/
theorem dvd_iterate_succ_frobeniusEquiv_symm_mu {E : 𝕎 A♭}
    (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {E}) {ε : A♭} (hε : ε.untilt = 1)
    (c : ℕ) : E ∣ ((frobeniusEquiv p A♭)^[c + 1]) ((frobeniusEquiv p A♭).symm (mu p ε)) := by
  rw [Function.iterate_succ_apply, RingEquiv.apply_symm_apply, ← Ideal.mem_span_singleton, ← hker,
    RingHom.mem_ker]
  exact PreTilt.fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero ε hε c

/-- If `ker θ = (E)` and `ε♯ = 1`, then `φ^a E ∣ φ^b (φ⁻¹(μ(ε)))` whenever `a < b`. -/
theorem frobeniusEquiv_pow_dvd_frobeniusEquiv_pow_frobeniusEquiv_symm_mu {E : 𝕎 A♭}
    (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {E}) {ε : A♭} (hε : ε.untilt = 1)
    {a b : ℕ} (hab : a < b) :
    (frobeniusEquiv p A♭ ^ a) E ∣
      (frobeniusEquiv p A♭ ^ b) ((frobeniusEquiv p A♭).symm (mu p ε)) := by
  rw [RingAut.coe_pow, RingAut.coe_pow]
  exact TauCeti.iterate_dvd_iterate_of_lt (frobeniusEquiv p A♭)
    (dvd_iterate_succ_frobeniusEquiv_symm_mu hker hε) hab

/-- Over a domain `A`, if `ker θ = (E)`, `ε♯ = 1`, and `(ε ^ (1 / p))♯ ≠ 1`, then distinct
Frobenius translates `φ^a E` and `φ^b E` do not divide each other. -/
theorem not_frobeniusEquiv_pow_dvd_frobeniusEquiv_pow_of_ne [IsDomain A] {E : 𝕎 A♭}
    (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {E}) {ε : A♭}
    (hε : ε.untilt = 1) (hζ : PreTilt.untilt ((_root_.frobeniusEquiv A♭ p).symm ε) ≠ 1)
    {a b : ℕ} (hab : a ≠ b) : ¬(frobeniusEquiv p A♭ ^ a) E ∣ (frobeniusEquiv p A♭ ^ b) E := by
  have hE_ne : E ≠ 0 := by
    rintro rfl
    have hmu : mu p ε ∈ RingHom.ker (fontaineTheta A p) :=
      RingHom.mem_ker.mpr (PreTilt.fontaineTheta_mu_eq_zero ε hε)
    rw [hker, Ideal.span_singleton_zero, Ideal.mem_bot] at hmu
    exact mu_ne_zero p (fun h1 ↦ hζ (by rw [h1, map_one, map_one])) hmu
  have hprime : Prime E := by
    rw [← Ideal.span_singleton_prime hE_ne, ← hker]; exact RingHom.ker_isPrime (fontaineTheta A p)
  have hnot : ¬E ∣ (frobeniusEquiv p A♭).symm (mu p ε) := by
    rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker]
    exact PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero ε hζ
  rw [RingAut.coe_pow, RingAut.coe_pow]
  exact TauCeti.not_iterate_dvd_iterate_of_ne (frobeniusEquiv p A♭) hprime hnot
    (dvd_iterate_succ_frobeniusEquiv_symm_mu hker hε) hab

/-- Over a domain `A`, if `ker θ = (E)`, `ϖ♯ ≠ 0`, and `(ε ^ (1 / p))♯ ≠ 1`, then no Frobenius
translate `φ^a E` divides `[ϖ] * φ⁻¹(μ(ε))`. -/
theorem not_frobeniusEquiv_pow_dvd_teichmuller_mul_frobeniusEquiv_symm_mu [IsDomain A] {E : 𝕎 A♭}
    (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {E}) {ϖ ε : A♭} (hϖ : ϖ.untilt ≠ 0)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv A♭ p).symm ε) ≠ 1) (a : ℕ) :
    ¬(frobeniusEquiv p A♭ ^ a) E ∣ teichmuller p ϖ * (frobeniusEquiv p A♭).symm (mu p ε) := by
  have hndvd : ¬E ∣ teichmuller p ϖ * (frobeniusEquiv p A♭).symm (mu p ε) := by
    rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker, map_mul, fontaineTheta_teichmuller]
    exact mul_ne_zero hϖ (PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero ε hζ)
  have hdvd := teichmuller_mul_frobeniusEquiv_symm_mu_dvd_frobeniusEquiv_pow (p := p) ϖ ε a
  rw [RingAut.coe_pow] at hdvd ⊢
  exact TauCeti.not_iterate_dvd_of_dvd_iterate (frobeniusEquiv p A♭) hndvd hdvd

end FontaineTheta

end TauCeti.Perfectoid
