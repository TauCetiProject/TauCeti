/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period

import Mathlib.RingTheory.Ideal.Prime

/-!
# Frobenius-shift divisibility and coprimality for cyclotomic periods

General divisibility and coprimality laws for iterates of monoid endomorphisms and multiplicative
automorphisms (`TauCeti.dvd_iterate_of_dvd_apply`, `TauCeti.iterate_dvd_iterate_of_lt`,
`TauCeti.not_iterate_dvd_of_dvd_iterate`, `TauCeti.not_iterate_dvd_iterate_of_ne`), specialized
to Frobenius translates `φ^a E` of a generator `E` of Fontaine's kernel `ker θ` and `τ = φ⁻¹(μ)`
in `W(A♭)`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean` (`not_frobE_dvd_p`, `frobE_dvd_phi_pow_tau`,
`not_frobE_dvd_frobE_of_ne`, `zTau_dvd_phi_pow_smul`, `not_frobE_dvd_zTau`).
-/

public section

namespace TauCeti

/-- If `x ∣ φ x` for a monoid endomorphism `φ`, then `x ∣ φ^[a] x` for every `a : ℕ`. -/
theorem dvd_iterate_of_dvd_apply {R F : Type*} [CommMonoid R] [FunLike F R R] [MonoidHomClass F R R]
    (φ : F) {x : R} (hx : x ∣ φ x) (a : ℕ) : x ∣ (φ^[a]) x := by
  induction a with
  | zero => exact dvd_rfl
  | succ a ih => rw [Function.iterate_succ_apply']; exact hx.trans (map_dvd φ ih)

/-- If `E` divides `φ^[c + 1] τ` for all `c : ℕ`, then `φ^[a] E ∣ φ^[b] τ` whenever `a < b`. -/
theorem iterate_dvd_iterate_of_lt {R F : Type*} [CommMonoid R] [FunLike F R R]
    [MonoidHomClass F R R] (φ : F) {E τ : R} (h : ∀ c : ℕ, E ∣ (φ^[c + 1]) τ)
    {a b : ℕ} (hab : a < b) : (φ^[a]) E ∣ (φ^[b]) τ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hab
  rw [add_assoc, Function.iterate_add_apply]
  induction a with
  | zero => exact h c
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact map_dvd φ ih

/-- If `φ` is a multiplicative automorphism, `E ∤ x`, and `x ∣ φ^[a] x`, then `φ^[a] E ∤ x`. -/
theorem not_iterate_dvd_of_dvd_iterate {R F : Type*} [CommMonoid R] [EquivLike F R R]
    [MulEquivClass F R R] (φ : F) {E x : R} (hEx : ¬E ∣ x) {a : ℕ} (hx : x ∣ (φ^[a]) x) :
    ¬(φ^[a]) E ∣ x := by
  intro hdvd
  have h : (φ^[a]) E ∣ (φ^[a]) x := hdvd.trans hx
  clear hdvd hx
  induction a with
  | zero => exact hEx h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih ((map_dvd_iff (MulEquivClass.toMulEquiv φ)).mp h)

/-- If `φ` is a multiplicative automorphism, `E` is prime, `E ∤ τ`, and `E ∣ φ^[c + 1] τ` for all
`c : ℕ`, then `φ^[a] E ∤ φ^[b] E` whenever `a ≠ b`. -/
theorem not_iterate_dvd_iterate_of_ne {R F : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    [EquivLike F R R] [MulEquivClass F R R] (φ : F) {E τ : R} (hE : Prime E) (hτ : ¬E ∣ τ)
    (h : ∀ c : ℕ, E ∣ (φ^[c + 1]) τ) {a b : ℕ} (hab : a ≠ b) : ¬(φ^[a]) E ∣ (φ^[b]) E := by
  intro hdvd
  let e : R ≃* R := MulEquivClass.toMulEquiv φ
  have hprime : ∀ n : ℕ, Prime ((φ^[n]) E) := fun n ↦ by
    induction n with
    | zero => exact hE
    | succ n ih => rw [Function.iterate_succ_apply']; exact (MulEquiv.prime_iff e).mpr ih
  have hnot : ∀ n : ℕ, ¬(φ^[n]) E ∣ (φ^[n]) τ := fun n ↦ by
    induction n with
    | zero => exact hτ
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact fun hd ↦ ih ((map_dvd_iff e).mp hd)
  rcases hab.lt_or_gt with hlt | hgt
  · exact hnot b (((hprime a).associated_of_dvd (hprime b) hdvd).dvd'.trans
      (iterate_dvd_iterate_of_lt φ h hlt))
  · exact hnot a (hdvd.trans (iterate_dvd_iterate_of_lt φ h hgt))

end TauCeti

namespace TauCeti.Perfectoid

open _root_.WittVector

/-- For any `ϖ, ε : S` in a perfect ring of characteristic `p`, `[ϖ] * φ⁻¹(μ(ε))` divides its
`a`-th Frobenius translate in `W(S)`. -/
theorem teichmuller_mul_symm_mu_dvd_frobeniusEquiv_pow {p : ℕ} [Fact p.Prime] {S : Type*}
    [CommRing S] [CharP S p] [PerfectRing S p] (ϖ ε : S) (a : ℕ) :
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

/-- If `ker θ = (E)` and `ε♯ = 1`, then `φ^a E ∣ φ^b (φ⁻¹(μ(ε)))` whenever `a < b`. -/
theorem frobeniusEquiv_pow_dvd_frobeniusEquiv_pow_symm_mu {E : 𝕎 A♭}
    (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {E}) {ε : A♭} (hε : ε.untilt = 1)
    {a b : ℕ} (hab : a < b) :
    (frobeniusEquiv p A♭ ^ a) E ∣
      (frobeniusEquiv p A♭ ^ b) ((frobeniusEquiv p A♭).symm (mu p ε)) := by
  rw [RingAut.coe_pow, RingAut.coe_pow]
  refine TauCeti.iterate_dvd_iterate_of_lt (frobeniusEquiv p A♭) (fun c ↦ ?_) hab
  rw [Function.iterate_succ_apply, RingEquiv.apply_symm_apply, ← Ideal.mem_span_singleton, ← hker,
    RingHom.mem_ker]
  exact PreTilt.fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero ε hε c

/-- Over a domain `A` with `W(A♭)` cancellative, if `ker θ = (E)`, `ε♯ = 1`, and
`(ε ^ (1 / p))♯ ≠ 1`, then distinct Frobenius translates `φ^a E` and `φ^b E` do not divide each
other. -/
theorem not_frobeniusEquiv_pow_dvd_frobeniusEquiv_pow_of_ne [IsDomain A] [IsCancelMulZero (𝕎 A♭)]
    {E : 𝕎 A♭} (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {E}) {ε : A♭}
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
  refine TauCeti.not_iterate_dvd_iterate_of_ne (frobeniusEquiv p A♭) hprime hnot (fun c ↦ ?_) hab
  rw [Function.iterate_succ_apply, RingEquiv.apply_symm_apply, ← Ideal.mem_span_singleton, ← hker,
    RingHom.mem_ker]
  exact PreTilt.fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero ε hε c

/-- Over a domain `A`, if `ker θ = (E)`, `ϖ♯ ≠ 0`, and `(ε ^ (1 / p))♯ ≠ 1`, then no Frobenius
translate `φ^a E` divides `[ϖ] * φ⁻¹(μ(ε))`. -/
theorem not_frobeniusEquiv_pow_dvd_teichmuller_mul_symm_mu [IsDomain A] {E : 𝕎 A♭}
    (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {E}) {ϖ ε : A♭} (hϖ : ϖ.untilt ≠ 0)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv A♭ p).symm ε) ≠ 1) (a : ℕ) :
    ¬(frobeniusEquiv p A♭ ^ a) E ∣ teichmuller p ϖ * (frobeniusEquiv p A♭).symm (mu p ε) := by
  have hndvd : ¬E ∣ teichmuller p ϖ * (frobeniusEquiv p A♭).symm (mu p ε) := by
    rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker, map_mul, fontaineTheta_teichmuller]
    exact mul_ne_zero hϖ (PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero ε hζ)
  have hdvd := teichmuller_mul_symm_mu_dvd_frobeniusEquiv_pow (p := p) ϖ ε a
  rw [RingAut.coe_pow] at hdvd ⊢
  exact TauCeti.not_iterate_dvd_of_dvd_iterate (frobeniusEquiv p A♭) hndvd hdvd

end FontaineTheta

end TauCeti.Perfectoid
