/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta
public import TauCeti.RingTheory.Perfectoid.Pair
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.WittVector.Ideal.Basic
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.Algebra.Valued.ValuedField

import TauCeti.RingTheory.Huber.ValuedField
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.Units

/-!
# Cyclotomic periods

The periods `μ = [ε] - 1`, `ξ = ∑ j < p, [ε^(1/p)]^j`, and `xiTilde = φ(ξ)`
are defined in Witt vectors without division. When the sharp of `ε^(1/p)` is a primitive
`p`-th root of unity, `ξ` generates Fontaine's kernel on perfectoid integer rings.

Frobenius acts on `μ` and `xiTilde` by replacing `ε` with `ε ^ p`, and the zeroth Witt coordinate
of `μ` is `ε - 1`, so for `ε ≠ 1` neither `μ` nor `τ = φ^(-1)(μ)` is divisible by `p`. Fontaine's
map sends `τ` to `ζ - 1`, where `ζ` is the sharp of `ε^(1/p)`; this is nonzero when `ζ ≠ 1`. When
`ζ` is a primitive `p`-th root of unity, Fontaine's map kills `μ` but not `τ`.

## Main results

* `TauCeti.Perfectoid.mu_eq_xi_mul_frobeniusEquiv_symm`: `μ = ξ * φ^(-1)(μ)`.
* `TauCeti.Perfectoid.frobeniusEquiv_symm_mu_eq` and
  `TauCeti.Perfectoid.frobeniusEquiv_symm_mu_dvd_xi_sub_natCast`: `φ^(-1)(μ) = [ε^(1/p)] - 1`
  and `φ^(-1)(μ) ∣ ξ - p`.
* `TauCeti.Perfectoid.frobeniusEquiv_symm_mu_mem_ideal_iff`: for a radical ideal `I`,
  `φ^(-1)(μ) ∈ W(I)` if and only if `ε - 1 ∈ I`.
* `TauCeti.Perfectoid.iterate_frobeniusEquiv_mu`: `φ^j(μ(ε)) = μ(ε ^ p ^ j)`.
* `TauCeti.Perfectoid.iterate_frobeniusEquiv_xiTilde`: `φ^j(xiTilde(ε)) = xiTilde(ε ^ p ^ j)`.
* `TauCeti.Perfectoid.frobenius_xi_mem_span`: the Witt vector Frobenius carries `ξ` into `(p, ξ)`.
* `TauCeti.Perfectoid.coeff_zero_mu`: the zeroth Witt coordinate of `μ` is `ε - 1`.
* `TauCeti.Perfectoid.mu_ne_zero`: for `ε ≠ 1`, `μ ≠ 0`.
* `TauCeti.Perfectoid.not_natCast_dvd_mu`,
  `TauCeti.Perfectoid.not_natCast_dvd_frobeniusEquiv_symm_mu`: for `ε ≠ 1`, `p` divides neither
  `μ` nor `φ^(-1)(μ)`.
* `TauCeti.Perfectoid.natCast_dvd_xiTilde_sub_xi_pow`,
  `TauCeti.Perfectoid.xiTilde_mem_span_natCast_xi_pow`: `p ∣ xiTilde - ξ ^ p` and
  `xiTilde ∈ (p, ξ ^ p)`.
* `TauCeti.Perfectoid.natCast_dvd_xi_sub_frobeniusEquiv_symm_mu_pow`: `p ∣ ξ - φ^(-1)(μ) ^ (p - 1)`.
* `TauCeti.Perfectoid.map_xi`: base change of `ξ` between perfect rings.
* `PreTilt.fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero`,
  `PreTilt.fontaineTheta_iterate_frobeniusEquiv_succ_xi`: values of `θ ∘ φ^j` on `μ` and `ξ`.
* `PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero`: `θ(φ^(-1)(μ)) ≠ 0` when the sharp `ζ`
  of `ε^(1/p)` is not `1`, since `θ(φ^(-1)(μ)) = ζ - 1` by `PreTilt.fontaineThetaShifted_one_mu`.
* `PreTilt.untilt_frobeniusEquiv_symm_ne_one`: `ζ ≠ 1` when `θ(ξ) = 0` and `p ≠ 0` in the base ring.
* `PreTilt.fontaineTheta_xi_eq_zero_of_ker`: `θ(ξ) = 0` when `ξ` generates the kernel of `θ`;
  `PreTilt.untilt_frobeniusEquiv_symm_ne_one_of_ker`: hence `ζ ≠ 1` when also `p ≠ 0` in the base
  ring.
* `PreTilt.ker_fontaineTheta_eq_span_xi`: `ξ` generates Fontaine's kernel on the valuation ring
  of a complete perfectoid field, and `PreTilt.ker_fontaineTheta_eq_span_iff_associated_xi`: the
  generators of that kernel are the unit multiples of `ξ`.
* `PreTilt.natCast_ne_zero_of_isPrimitiveRoot_untilt`: `p ≠ 0` in a nonarchimedean field `C`
  when the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of unity.

## Provenance

`TauCeti.Perfectoid.not_natCast_dvd_frobeniusEquiv_symm_mu` and
`PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero` are adapted from `New.Period.not_p_dvd_tau`
and `New.Period.theta_tau_ne_zero` in `src/Lib/PadicHodge/PeriodRings/Ainf.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). Here `p ∤ τ` is
read off the zeroth Witt coordinate via `TauCeti.Perfectoid.not_natCast_dvd_mu`, over any perfect
ring of characteristic `p`.

## References

* Bhatt, Morrow and Scholze, *Integral p-adic Hodge theory*, arXiv:1602.03148v3,
  Example 3.16 and Proposition 3.17.
-/

public section

namespace TauCeti.Perfectoid

open _root_.WittVector

section Periods

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

/-- The cyclotomic period `μ = [ε] - 1`. -/
noncomputable def mu (ε : S) : WittVector p S := teichmuller p ε - 1

/-- The polynomial cyclotomic period `ξ`, defined without division in the Witt ring. -/
noncomputable def xi (ε : S) : WittVector p S :=
  ∑ j ∈ Finset.range p, teichmuller p ((_root_.frobeniusEquiv S p).symm ε) ^ j

/-- The Frobenius translate of `ξ`. -/
noncomputable def xiTilde (ε : S) : WittVector p S := (frobeniusEquiv p S) (xi p ε)

omit [CharP S p] [PerfectRing S p] in
/-- The defining equation of `μ`. -/
theorem mu_eq (ε : S) : mu p ε = teichmuller p ε - 1 := (rfl)

/-- The polynomial formula for `ξ`. -/
theorem xi_eq (ε : S) : xi p ε =
    ∑ j ∈ Finset.range p, teichmuller p ((_root_.frobeniusEquiv S p).symm ε) ^ j := (rfl)

/-- The defining equation of `xiTilde`. -/
theorem xiTilde_eq (ε : S) : xiTilde p ε = (frobeniusEquiv p S) (xi p ε) := (rfl)

/-- The Witt vector Frobenius carries `ξ` into the ideal `(p, ξ)` of `W(S)`. This is
`WittVector.frobenius_mem_span_natCast_self` applied to `ξ`: `φ x ∈ (p, x)` for every Witt
vector `x`. -/
theorem frobenius_xi_mem_span (ε : S) :
    WittVector.frobenius (xi p ε) ∈ Ideal.span {(p : WittVector p S), xi p ε} :=
  WittVector.frobenius_mem_span_natCast_self (xi p ε)

/-- Frobenius carries the polynomial expression for `ξ` to the geometric sum in `[ε]`. -/
theorem xiTilde_eq_sum (ε : S) : xiTilde p ε =
    ∑ j ∈ Finset.range p, teichmuller p ε ^ j := by
  simp only [xiTilde, xi, map_sum, map_pow, WittVector.frobeniusEquiv_apply,
    frobenius_eq_map_frobenius, map_teichmuller]
  simp only [← _root_.frobeniusEquiv_apply, RingEquiv.apply_symm_apply]

/-- The geometric-sum factorization of `μ`, expressed entirely inside the Witt ring. -/
theorem mu_eq_xi_mul_frobeniusEquiv_symm (ε : S) :
    mu p ε = xi p ε * (frobeniusEquiv p S).symm (mu p ε) := by
  rw [mu_eq, xi_eq, map_sub, frobeniusEquiv_symm_teichmuller, map_one, geom_sum_mul]
  congr 1
  rw [← map_pow]
  congr 1
  exact (frobenius_apply_frobeniusEquiv_symm S p ε).symm

/-- `φ⁻¹(μ) = [ε^(1/p)] - 1` in `W(S)`. -/
theorem frobeniusEquiv_symm_mu_eq (ε : S) :
    (frobeniusEquiv p S).symm (mu p ε) =
      teichmuller p ((_root_.frobeniusEquiv S p).symm ε) - 1 := by
  rw [mu_eq, map_sub, frobeniusEquiv_symm_teichmuller, map_one]

/-- For a radical ideal `I`, `φ⁻¹(μ) = [ε^(1/p)] - 1` lies in `W(I)` if and only if
`ε - 1 ∈ I`. -/
theorem frobeniusEquiv_symm_mu_mem_ideal_iff {I : Ideal S} (hI : I.IsRadical) {ε : S} :
    (frobeniusEquiv p S).symm (mu p ε) ∈ ideal p I ↔ ε - 1 ∈ I := by
  let δ := (_root_.frobeniusEquiv S p).symm ε
  have hδ : (δ - 1) ^ p = ε - 1 := by
    rw [sub_pow_char, one_pow, ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
  rw [frobeniusEquiv_symm_mu_eq, ← map_one (teichmuller p), sub_mem_ideal_iff]
  refine ⟨fun h ↦ ?_, fun h n ↦ ?_⟩
  · rw [← hδ]
    have h0 := h 0
    rw [teichmuller_coeff_zero, teichmuller_coeff_zero] at h0
    exact I.pow_mem_of_mem h0 p (Fact.out : p.Prime).pos
  · rcases n.eq_zero_or_pos with rfl | hn
    · rw [teichmuller_coeff_zero, teichmuller_coeff_zero]
      exact hI ⟨p, hδ ▸ h⟩
    · rw [teichmuller_coeff_pos p _ n hn, teichmuller_coeff_pos p _ n hn, sub_self]
      exact I.zero_mem

/-- In `W(S)` for a perfect `𝔽_p`-algebra `S`, `φ⁻¹(μ) = [ε^(1/p)] - 1` divides `ξ - p`. -/
theorem frobeniusEquiv_symm_mu_dvd_xi_sub_natCast (ε : S) :
    (frobeniusEquiv p S).symm (mu p ε) ∣ xi p ε - (p : WittVector p S) := by
  have hsub : xi p ε - (p : WittVector p S) =
      ∑ j ∈ Finset.range p,
        (teichmuller p ((_root_.frobeniusEquiv S p).symm ε) ^ j - 1) := by
    simp [xi_eq, Finset.sum_sub_distrib]
  rw [frobeniusEquiv_symm_mu_eq, hsub]
  exact Finset.dvd_sum fun j _ ↦ sub_one_dvd_pow_sub_one _ j

/-- Applying Frobenius gives the second cyclotomic factorization. -/
theorem frobeniusEquiv_mu_eq_xiTilde_mul (ε : S) :
    (frobeniusEquiv p S) (mu p ε) = xiTilde p ε * mu p ε := by
  conv_lhs => rw [mu_eq_xi_mul_frobeniusEquiv_symm]
  rw [map_mul, RingEquiv.apply_symm_apply, xiTilde_eq]

omit [CharP S p] [PerfectRing S p] in
/-- The trivial root system gives zero `μ`. -/
@[simp]
theorem mu_one : mu p (1 : S) = 0 := by simp [mu_eq]

/-- Iterated Frobenius on `μ` replaces `ε` by `ε ^ p ^ j`. -/
theorem iterate_frobeniusEquiv_mu (ε : S) (j : ℕ) :
    ((frobeniusEquiv p S)^[j]) (mu p ε) = mu p (ε ^ p ^ j) := by
  simp [mu_eq, iterate_map_sub, iterate_map_one]

/-- Iterated Frobenius on `xiTilde` replaces `ε` by `ε ^ p ^ j`. -/
theorem iterate_frobeniusEquiv_xiTilde (ε : S) (j : ℕ) :
    ((frobeniusEquiv p S)^[j]) (xiTilde p ε) = xiTilde p (ε ^ p ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h (δ : S) : frobeniusEquiv p S (xiTilde p δ) = xiTilde p (δ ^ p) := by
      simp only [xiTilde_eq_sum, map_sum, map_pow, WittVector.frobeniusEquiv_apply,
        frobenius_teichmuller]
    rw [Function.iterate_succ_apply', ih, h, ← pow_mul, ← pow_succ]

omit [CharP S p] [PerfectRing S p] in
/-- The zeroth Witt coordinate of `μ = [ε] - 1` is `ε - 1`. -/
@[simp]
theorem coeff_zero_mu (ε : S) : (mu p ε).coeff 0 = ε - 1 := by
  simp [mu_eq, sub_coeff_zero]

omit [CharP S p] [PerfectRing S p] in
/-- For `ε ≠ 1`, the zeroth Witt coordinate of `μ` is nonzero. -/
theorem coeff_zero_mu_ne_zero {ε : S} (hε : ε ≠ 1) : (mu p ε).coeff 0 ≠ 0 := by
  rwa [coeff_zero_mu, sub_ne_zero]

omit [CharP S p] [PerfectRing S p] in
/-- For `ε ≠ 1`, `μ` is nonzero. -/
theorem mu_ne_zero {ε : S} (hε : ε ≠ 1) : mu p ε ≠ 0 :=
  fun h ↦ coeff_zero_mu_ne_zero p hε (by rw [h, zero_coeff])

omit [PerfectRing S p] in
/-- For `ε ≠ 1`, `p` does not divide `μ`: its zeroth Witt coordinate `ε - 1` is nonzero, while
every multiple of `p` has zeroth coordinate `0` in characteristic `p`. -/
theorem not_natCast_dvd_mu {ε : S} (hε : ε ≠ 1) : ¬(p : WittVector p S) ∣ mu p ε := by
  rintro ⟨b, hb⟩
  apply coeff_zero_mu_ne_zero p hε
  rw [hb, mul_comm, mul_charP_coeff_zero]

/-- For `ε ≠ 1`, `p` does not divide `τ = φ^(-1)(μ)`. -/
theorem not_natCast_dvd_frobeniusEquiv_symm_mu {ε : S} (hε : ε ≠ 1) :
    ¬(p : WittVector p S) ∣ (frobeniusEquiv p S).symm (mu p ε) := by
  rw [← map_dvd_iff (frobeniusEquiv p S), map_natCast, RingEquiv.apply_symm_apply]
  exact not_natCast_dvd_mu p hε

/-- `p` divides `xiTilde - ξ ^ p` in `W(S)` because `WittVector.frobenius` is a Frobenius lift. -/
theorem natCast_dvd_xiTilde_sub_xi_pow (ε : S) :
    (p : WittVector p S) ∣ xiTilde p ε - (xi p ε) ^ p := by
  simpa [xiTilde_eq] using (WittVector.isFrobeniusLift_frobenius p S).dvd_sub_pow (xi p ε)

/-- The Frobenius translate `xiTilde = φ(ξ)` lies in the ideal `(p, ξ ^ p)` in `W(S)`. -/
theorem xiTilde_mem_span_natCast_xi_pow (ε : S) :
    xiTilde p ε ∈ Ideal.span {(p : WittVector p S), (xi p ε) ^ p} := by
  obtain ⟨c, hc⟩ := natCast_dvd_xiTilde_sub_xi_pow p ε
  rw [eq_add_of_sub_eq hc]
  exact Ideal.add_mem _
    (Ideal.mul_mem_right c _ (Ideal.subset_span (by simp)))
    (Ideal.subset_span (by simp))

/-- `ξ` is congruent to `φ⁻¹(μ) ^ (p - 1)` modulo `p` in `W(S)`: `ξ` is the value of the
cyclotomic polynomial `Φ_p` at `[ε^(1/p)]`, and `Φ_p(y) ≡ (y - 1) ^ (p - 1)` modulo `p`. -/
theorem natCast_dvd_xi_sub_frobeniusEquiv_symm_mu_pow (ε : S) :
    (p : WittVector p S) ∣ xi p ε - (frobeniusEquiv p S).symm (mu p ε) ^ (p - 1) := by
  obtain ⟨w, hw⟩ := Polynomial.exists_eval_cyclotomic_prime_pow_eq_natCast_mul_add_sub_one_pow p
    (teichmuller p ((_root_.frobeniusEquiv S p).symm ε)) 0
  rw [zero_add, pow_one, Nat.totient_prime Fact.out, Polynomial.cyclotomic_prime,
    Polynomial.eval_geom_sum] at hw
  rw [xi_eq, frobeniusEquiv_symm_mu_eq, hw, add_sub_cancel_right]
  exact dvd_mul_right _ _

end Periods

section Naturality

variable (p : ℕ) [Fact p.Prime] {S T : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [CommRing T] [CharP T p] [PerfectRing T p]

/-- Base change of `ξ` between perfect rings replaces `ε` by its image. -/
@[simp]
theorem map_xi (f : S →+* T) (ε : S) : WittVector.map f (xi p ε) = xi p (f ε) := by
  simp [xi_eq, map_sum, map_teichmuller, RingHom.map_frobeniusEquiv_symm]

end Naturality

end TauCeti.Perfectoid

namespace PreTilt

open TauCeti.Perfectoid _root_.WittVector

section FontaineValues

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- Fontaine's value on `μ`. -/
@[simp]
theorem fontaineTheta_mu (ε : PreTilt A p) :
    fontaineTheta A p (mu p ε) = ε.untilt - 1 := by
  rw [mu_eq, map_sub, fontaineTheta_teichmuller, map_one]

/-- The shifted Fontaine value on `μ`. -/
@[simp]
theorem fontaineThetaShifted_one_mu (ε : PreTilt A p) :
    TauCeti.WittVector.fontaineThetaShifted A p 1 (mu p ε) =
      PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) - 1 := by
  simp [mu_eq]

/-- Fontaine's value on the polynomial period. -/
@[simp]
theorem fontaineTheta_xi (ε : PreTilt A p) :
    fontaineTheta A p (xi p ε) =
      ∑ j ∈ Finset.range p,
        PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ^ j := by
  simp only [xi_eq, map_sum, map_pow, fontaineTheta_teichmuller]

/-- A primitive root makes the polynomial period lie in Fontaine's kernel. -/
@[simp high]
theorem fontaineTheta_xi_eq_zero [IsDomain A] (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) :
    fontaineTheta A p (xi p ε) = 0 := by
  rw [fontaineTheta_xi]
  exact hε.geom_sum_eq_zero (Fact.out : p.Prime).one_lt

/-- If Fontaine's map kills `ξ` and `p ≠ 0` in `A`, then the sharp of `ε ^ (1 / p)` is not `1`. -/
theorem untilt_frobeniusEquiv_symm_ne_one {ε : PreTilt A p} (hp : (p : A) ≠ 0)
    (hξ : fontaineTheta A p (xi p ε) = 0) :
    PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ≠ 1 := by
  rintro h
  exact hp (by simpa [fontaineTheta_xi, h] using hξ)

/-- If `ξ = xi p ε` generates the kernel of `θ : W(A♭) → A`, then `θ(ξ) = 0`. -/
theorem fontaineTheta_xi_eq_zero_of_ker {ε : PreTilt A p}
    (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {xi p ε}) :
    fontaineTheta A p (xi p ε) = 0 := by
  rw [← RingHom.mem_ker, hker]
  exact Ideal.mem_span_singleton_self _

/-- If `ξ = xi p ε` generates the kernel of `θ : W(A♭) → A` and `p ≠ 0` in `A`, then the sharp of
`ε ^ (1 / p)` is not `1`. -/
theorem untilt_frobeniusEquiv_symm_ne_one_of_ker {ε : PreTilt A p} (hp : (p : A) ≠ 0)
    (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {xi p ε}) :
    PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ≠ 1 :=
  untilt_frobeniusEquiv_symm_ne_one hp (fontaineTheta_xi_eq_zero_of_ker hker)

/-- If Fontaine's map `θ : W(A♭) → A` kills `ξ = xi p ε`, then `ε♯ = 1`. -/
theorem untilt_eq_one_of_fontaineTheta_xi_eq_zero {ε : PreTilt A p}
    (hξ : fontaineTheta A p (xi p ε) = 0) :
    ε.untilt = 1 :=
  untilt_eq_one_of_geom_sum_eq_zero ((fontaineTheta_xi ε).symm.trans hξ)

/-- If the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of unity, then `ε♯ = 1`. -/
theorem untilt_eq_one_of_isPrimitiveRoot (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) :
    ε.untilt = 1 := by
  rw [← untilt_iterate_frobeniusEquiv_symm_pow ε 1, pow_one, Function.iterate_one,
    hε.pow_eq_one]

/-- If the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of unity, then `ε ≠ 1`. -/
theorem ne_one_of_isPrimitiveRoot (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) :
    ε ≠ 1 := by
  rintro rfl
  exact hε.ne_one (Fact.out : p.Prime).one_lt (by rw [map_one, map_one])

/-- A root system with sharp one gives `θ(μ) = 0`. -/
@[simp high]
theorem fontaineTheta_mu_eq_zero (ε : PreTilt A p) (hε : ε.untilt = 1) :
    fontaineTheta A p (mu p ε) = 0 := by rw [fontaineTheta_mu, hε, sub_self]

/-- Fontaine's map sends `xiTilde` to `p` when the root system has sharp one. -/
@[simp]
theorem fontaineTheta_xiTilde (ε : PreTilt A p) (hε : ε.untilt = 1) :
    fontaineTheta A p (xiTilde p ε) = p := by
  simp [xiTilde_eq_sum, map_sum, map_pow, fontaineTheta_teichmuller, hε]

/-- The shifted map on `xiTilde` agrees with Fontaine's map on `ξ`. -/
@[simp]
theorem fontaineThetaShifted_one_xiTilde (ε : PreTilt A p) :
    TauCeti.WittVector.fontaineThetaShifted A p 1 (xiTilde p ε) = fontaineTheta A p (xi p ε) := by
  rw [xiTilde_eq, WittVector.frobeniusEquiv_apply,
    TauCeti.WittVector.fontaineThetaShifted_one_frobenius]

/-- Over a domain `A`, when the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of unity,
`xiTilde p ε` lies in the kernel of `θ_1`. -/
@[simp high]
theorem fontaineThetaShifted_one_xiTilde_eq_zero [IsDomain A] (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) :
    TauCeti.WittVector.fontaineThetaShifted A p 1 (xiTilde p ε) = 0 := by
  rw [fontaineThetaShifted_one_xiTilde, fontaineTheta_xi_eq_zero ε hε]

/-- If the sharp `ζ` of `ε ^ (1 / p)` is not `1`, for instance if it is a primitive `p`-th root
of unity, then Fontaine's map does not kill `τ = φ^(-1)(μ)`. Here `θ(τ) = ζ - 1`; see
`fontaineThetaShifted_one_mu`. -/
theorem fontaineTheta_frobeniusEquiv_symm_mu_ne_zero (ε : PreTilt A p)
    (hε : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ≠ 1) :
    fontaineTheta A p ((frobeniusEquiv p (PreTilt A p)).symm (mu p ε)) ≠ 0 := by
  rwa [← TauCeti.WittVector.fontaineThetaShifted_one_apply, fontaineThetaShifted_one_mu,
    sub_ne_zero]

/-- If `ε♯ = 1`, then Fontaine's map kills every Frobenius iterate of `μ`. -/
theorem fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero (ε : PreTilt A p) (hε : ε.untilt = 1)
    (j : ℕ) : fontaineTheta A p (((frobeniusEquiv p (PreTilt A p))^[j]) (mu p ε)) = 0 := by
  rw [iterate_frobeniusEquiv_mu]
  exact fontaineTheta_mu_eq_zero _ (by rw [map_pow, hε, one_pow])

/-- If `ε♯ = 1`, then Fontaine's map sends `φ^(j + 1)(ξ)` to `p`. -/
theorem fontaineTheta_iterate_frobeniusEquiv_succ_xi (ε : PreTilt A p) (hε : ε.untilt = 1)
    (j : ℕ) :
    fontaineTheta A p (((frobeniusEquiv p (PreTilt A p))^[j + 1]) (xi p ε)) = p := by
  rw [Function.iterate_succ_apply, ← xiTilde_eq, iterate_frobeniusEquiv_xiTilde]
  exact fontaineTheta_xiTilde _ (by rw [map_pow, hε, one_pow])

end FontaineValues


section Distinguished

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- The cyclotomic sum is distinguished whenever the sharp of its root has `p`-th power one. -/
theorem isDistinguished_xi (ε : PreTilt A p)
    (hε : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ^ p = 1) :
    (xi p ε).IsDistinguished := by
  -- The reduction of that root differs from one by a nilpotent, so the first Witt coordinate of
  -- the sum reduces to the first coordinate of `p`, namely one.
  let a := (_root_.frobeniusEquiv (PreTilt A p) p).symm ε
  have ha : (PreTilt.coeff 0 a) ^ p = 1 := by
    simpa only [map_pow, PreTilt.mk_untilt_eq_coeff_zero, map_one] using
      congrArg (Ideal.Quotient.mk (Ideal.span {(p : A)})) hε
  have hd := WittVector.isDistinguished_sum_teichmuller_pow_of_pow_eq_one (PreTilt.coeff 0 a) ha
  have hm : WittVector.map (PreTilt.coeff 0) (xi p ε) =
      ∑ j ∈ Finset.range p, teichmuller p (PreTilt.coeff 0 a) ^ j := by
    simp only [xi_eq, map_sum, map_pow, map_teichmuller, a]
  rw [WittVector.isDistinguished_iff]
  apply isUnit_of_map_unit (PreTilt.coeff (O := A) (p := p) 0)
  have hc := hd
  rw [← hm, WittVector.isDistinguished_iff, WittVector.map_coeff] at hc
  exact hc

end Distinguished

end PreTilt

namespace TauCeti.Perfectoid

open _root_.WittVector

section Kernels

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [UniformSpace R]
  [IsUniformAddGroup R] [IsTopologicalRing R] [Huber.IsTateRing R] [CompleteSpace R] [T2Space R]
  [IsPerfectoidTateRing p R] {Rplus : Subring R} [IsDomain Rplus]
  [Fact ¬IsUnit (p : Rplus)] [IsAdicComplete (Ideal.span {(p : Rplus)}) Rplus]

/-- The cyclotomic polynomial period generates Fontaine's kernel on a ring of integral
elements whenever the sharp of `ε^(1/p)` is a primitive `p`-th root. -/
theorem ker_fontaineTheta_eq_span_xi_of_isRingOfIntegralElements
    (hplus : Huber.IsRingOfIntegralElements Rplus) (ε : PreTilt Rplus p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt Rplus p) p).symm ε)) p) :
    RingHom.ker (fontaineTheta Rplus p) = Ideal.span {xi p ε} := by
  apply (hplus.ker_fontaineTheta_eq_span_iff_isDistinguished
    (RingHom.mem_ker.mpr (ε.fontaineTheta_xi_eq_zero hε))).mpr
  exact ε.isDistinguished_xi hε.pow_eq_one

end Kernels

end TauCeti.Perfectoid

namespace PreTilt

open TauCeti TauCeti.Perfectoid _root_.WittVector
open scoped _root_.NormedField Valued

section PerfectoidField

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C]
  [IsUltrametricDist C] [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]

/-- For a complete perfectoid nonarchimedean field of residue characteristic `p`, the cyclotomic
polynomial `ξ` generates the Fontaine kernel on its valuation ring. Primitivity excludes the
trivial root system. -/
theorem ker_fontaineTheta_eq_span_xi (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p) :
    RingHom.ker (fontaineTheta (𝒪[C]) p) = Ideal.span {xi p ε} :=
  ker_fontaineTheta_eq_span_xi_of_isRingOfIntegralElements
    (Huber.isRingOfIntegralElements_integer C) ε hε

/-- On the valuation ring of a complete perfectoid nonarchimedean field, an element of `W(O_C♭)`
generates the Fontaine kernel exactly when it is a unit multiple of `ξ`. -/
theorem ker_fontaineTheta_eq_span_iff_associated_xi (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    {y : WittVector p (PreTilt (𝒪[C]) p)} :
    RingHom.ker (fontaineTheta (𝒪[C]) p) = Ideal.span {y} ↔ Associated y (xi p ε) := by
  rw [ker_fontaineTheta_eq_span_xi ε hε, eq_comm, Ideal.span_singleton_eq_span_singleton]

/-- On the valuation ring of a complete perfectoid nonarchimedean field, when the sharp of
`ε ^ (1 / p)` is a primitive `p`-th root of unity, `xiTilde p ε` generates `ker θ_1`. -/
theorem ker_fontaineThetaShifted_one_eq_span_xiTilde (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p) :
    RingHom.ker (TauCeti.WittVector.fontaineThetaShifted (𝒪[C]) p 1) =
      Ideal.span {xiTilde p ε} := by
  rw [xiTilde_eq, WittVector.frobeniusEquiv_apply]
  exact TauCeti.WittVector.ker_fontaineThetaShifted_one_eq_span_frobenius
    (ker_fontaineTheta_eq_span_xi ε hε)

omit [CompleteSpace C] [IsPerfectoidTateRing p C] in
/-- If the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of unity, then `p ≠ 0` in `C`. -/
theorem natCast_ne_zero_of_isPrimitiveRoot_untilt (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p) :
    (p : C) ≠ 0 := fun h ↦ by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact hε.neZero'.out (Subtype.ext (by simpa using h))

end PerfectoidField

end PreTilt
