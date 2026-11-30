/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta

import TauCeti.RingTheory.WittVector.Complete

/-!
# Iterated Frobenius-shifted Fontaine maps

For a `p`-adically complete ring `A` in which `p` is not a unit, with tilt `A♭ = PreTilt A p` and
Witt vector Frobenius automorphism `φ` on `W(A♭)`, the `n`-fold Frobenius-shifted Fontaine map is
`θ_n = θ ∘ φ⁻ⁿ : W(A♭) → A` (`TauCeti.WittVector.fontaineThetaPow`), generalizing `θ = θ_0` and
`θ' = θ_1` (`TauCeti.WittVector.fontaineThetaTilde`).

## Main definitions

* `TauCeti.WittVector.fontaineThetaPow`: the ring homomorphism `θ_n = θ ∘ φ⁻ⁿ : W(A♭) → A`.

## Main results

* `TauCeti.WittVector.fontaineThetaPow_zero`, `TauCeti.WittVector.fontaineThetaPow_one`,
  `TauCeti.WittVector.fontaineThetaPow_succ_frobenius`:
  `θ_0 = θ`, `θ_1 = θ'`, and `θ_{n+1}(φ x) = θ_n(x)`.
* `TauCeti.WittVector.mk_fontaineThetaPow_eq_coeff`:
  modulo `p`, `θ_n(x)` is `PreTilt.coeff n (x.coeff 0)`.
* `TauCeti.WittVector.ker_fontaineThetaPow`,
  `TauCeti.WittVector.ker_fontaineThetaPow_eq_span_frobenius_pow`,
  `TauCeti.WittVector.frobenius_pow_dvd_iff_fontaineThetaPow_eq_zero`:
  `ker θ_n = φⁿ(ker θ)`, and if `ker θ = (ξ)` then `φⁿ(ξ) ∣ a ↔ θ_n(a) = 0`.
* `TauCeti.WittVector.iInf_ker_fontaineThetaPow`,
  `TauCeti.WittVector.eq_zero_of_forall_fontaineThetaPow_eq_zero`:
  when `p ∈ nonZeroDivisors A`, `⋂_n ker θ_n = ⊥`.
* `TauCeti.Perfectoid.Chart.ker_fontaineThetaPow_eq_span_frobenius_pow_E`,
  `TauCeti.Perfectoid.Chart.frobenius_pow_E_dvd_iff`:
  for a chart `c`, `ker θ_n = (φⁿ(c.E))` and `φⁿ(c.E) ∣ a ↔ θ_n(a) = 0`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018).
* Adapted from `New.Lift.thetaPhiInv`, `New.Lift.mk_thetaPhiInv_eq_coeff`, `New.Lift.frobE_dvd_iff`
  and `New.Lift.eq_zero_of_forall_thetaPhiInv_eq_zero` in `src/Lib/PadicHodge/Kisin/Charts.lean` of
  grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
  generalized from `O_C` to any `p`-adically complete ring `A` in which `p` is not a unit.
-/

public section

open Ideal _root_.WittVector

namespace TauCeti.WittVector

variable (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

local notation "A♭" => PreTilt A p
local notation "𝕎" => _root_.WittVector p

/-- The `n`-fold Frobenius-shifted Fontaine map `θ_n = θ ∘ φ⁻ⁿ : W(A♭) → A`. -/
noncomputable def fontaineThetaPow (n : ℕ) : 𝕎 A♭ →+* A :=
  (fontaineTheta A p).comp ((frobeniusEquiv p A♭).symm ^ n).toRingHom

variable {A p}

/-- The defining formula `θ_n(x) = θ(φ⁻ⁿ(x))`. -/
theorem fontaineThetaPow_apply (n : ℕ) (x : 𝕎 A♭) :
    fontaineThetaPow A p n x = fontaineTheta A p (((frobeniusEquiv p A♭).symm ^ n) x) := by rfl

/-- At `n = 0`, `θ_0` is Fontaine's map `θ`. -/
@[simp]
theorem fontaineThetaPow_zero : fontaineThetaPow A p 0 = fontaineTheta A p := by
  ext x; simp [fontaineThetaPow_apply]

/-- At `n = 1`, `θ_1` is the Frobenius-shifted Fontaine map `θ'`. -/
@[simp]
theorem fontaineThetaPow_one : fontaineThetaPow A p 1 = fontaineThetaTilde A p := by
  ext x; simp [fontaineThetaPow_apply, fontaineThetaTilde_apply]

/-- Shifting by Frobenius satisfies `θ_{n+1}(φ x) = θ_n(x)`. -/
@[simp]
theorem fontaineThetaPow_succ_frobenius (n : ℕ) (x : 𝕎 A♭) :
    fontaineThetaPow A p (n + 1) (frobenius x) = fontaineThetaPow A p n x := by
  rw [fontaineThetaPow_apply, pow_succ, RingAut.mul_apply,
    ← _root_.WittVector.frobeniusEquiv_apply, RingEquiv.symm_apply_apply, fontaineThetaPow_apply]

/-- Modulo `p`, the value `θ_n(x)` is the `n`-th coordinate of `x.coeff 0` in the tilt `A♭`. -/
theorem mk_fontaineThetaPow_eq_coeff (n : ℕ) (x : 𝕎 A♭) :
    Ideal.Quotient.mk (span {(p : A)}) (fontaineThetaPow A p n x) =
      PreTilt.coeff n (x.coeff 0) := by
  induction n generalizing x with
  | zero => rw [fontaineThetaPow_zero]; exact mk_fontaineTheta x
  | succ n ih =>
    obtain ⟨y, rfl⟩ := (frobeniusEquiv p A♭).surjective x
    rw [WittVector.frobeniusEquiv_apply, fontaineThetaPow_succ_frobenius, ih y,
      coeff_frobenius_charP, ← _root_.frobenius_def]
    exact (PreTilt.coeff_frobenius n (y.coeff 0)).symm

/-- The kernel of `θ_n` is `φⁿ(ker θ)`. -/
theorem ker_fontaineThetaPow (n : ℕ) :
    RingHom.ker (fontaineThetaPow A p n) =
      (RingHom.ker (fontaineTheta A p)).map ((frobeniusEquiv p A♭ ^ n).toRingHom) := by
  have hcomp :
      (fontaineThetaPow A p n).comp ((frobeniusEquiv p A♭ ^ n).toRingHom) = fontaineTheta A p := by
    ext x
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, pow_succ',
        RingAut.mul_apply, WittVector.frobeniusEquiv_apply, fontaineThetaPow_succ_frobenius]
      exact ih x
  rw [← hcomp, ← RingHom.comap_ker,
    Ideal.map_comap_of_surjective ((frobeniusEquiv p A♭ ^ n).toRingHom)
      (frobeniusEquiv p A♭ ^ n).surjective]

/-- If `ker θ = (ξ)`, then `ker θ_n = (φⁿ(ξ))`. -/
theorem ker_fontaineThetaPow_eq_span_frobenius_pow {ξ : 𝕎 A♭}
    (h : RingHom.ker (fontaineTheta A p) = span {ξ}) (n : ℕ) :
    RingHom.ker (fontaineThetaPow A p n) = span {(frobeniusEquiv p A♭ ^ n) ξ} := by
  rw [ker_fontaineThetaPow, h, map_span, Set.image_singleton]; rfl

/-- If `ker θ = (ξ)`, then `φⁿ(ξ)` divides `a` if and only if `θ_n(a) = 0`. -/
theorem frobenius_pow_dvd_iff_fontaineThetaPow_eq_zero {ξ : 𝕎 A♭}
    (h : RingHom.ker (fontaineTheta A p) = span {ξ}) (n : ℕ) {a : 𝕎 A♭} :
    (frobeniusEquiv p A♭ ^ n) ξ ∣ a ↔ fontaineThetaPow A p n a = 0 := by
  rw [← mem_span_singleton, ← ker_fontaineThetaPow_eq_span_frobenius_pow h n, RingHom.mem_ker]

/-- When `p` is a non-zero-divisor in `A`, the kernels `ker θ_n` have trivial intersection. -/
theorem iInf_ker_fontaineThetaPow (hp : (p : A) ∈ nonZeroDivisors A) :
    (⨅ n : ℕ, RingHom.ker (fontaineThetaPow A p n)) = ⊥ := by
  have hspan := eq_span_singleton_of_coeff_zero_dvd (p := p) (R := A♭) (0 : 𝕎 A♭)
    (I := ⨅ n : ℕ, RingHom.ker (fontaineThetaPow A p n)) (zero_mem _)
    (fun x hx ↦ mem_iInf.mpr fun n ↦ by
      have hpx := RingHom.mem_ker.mp (mem_iInf.mp hx n)
      rw [map_mul, map_natCast] at hpx
      exact RingHom.mem_ker.mpr (mem_nonZeroDivisors_iff_left.mp hp _ hpx))
    (fun x hx ↦ by
      have hx0 : x.coeff 0 = 0 := Perfection.ext fun n ↦ by
        have hmk := mk_fontaineThetaPow_eq_coeff n x
        rw [RingHom.mem_ker.mp (mem_iInf.mp hx n), map_zero] at hmk
        exact hmk.symm.trans (map_zero _).symm
      rw [zero_coeff, hx0])
  rw [hspan, span_singleton_eq_bot]

/-- An element of `W(A♭)` killed by every `θ_n` is zero whenever `p ∈ nonZeroDivisors A`. -/
theorem eq_zero_of_forall_fontaineThetaPow_eq_zero (hp : (p : A) ∈ nonZeroDivisors A)
    {a : 𝕎 A♭} (h : ∀ n : ℕ, fontaineThetaPow A p n a = 0) : a = 0 := by
  have ha : a ∈ ⨅ n : ℕ, RingHom.ker (fontaineThetaPow A p n) :=
    mem_iInf.mpr fun n ↦ RingHom.mem_ker.mpr (h n)
  rwa [iInf_ker_fontaineThetaPow hp, mem_bot] at ha

end TauCeti.WittVector

namespace TauCeti.Perfectoid.Chart

open Ideal _root_.WittVector TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {f : ℕ}

/-- For a chart `c`, `φⁿ(c.E)` generates the kernel of `θ_n`. -/
theorem ker_fontaineThetaPow_eq_span_frobenius_pow_E (c : Chart p A f) (n : ℕ) :
    RingHom.ker (fontaineThetaPow A p n) = span {(frobeniusEquiv p (PreTilt A p) ^ n) c.E} :=
  ker_fontaineThetaPow_eq_span_frobenius_pow c.ker_fontaineTheta_eq_span_E n

/-- For a chart `c`, `φⁿ(c.E)` divides `a` in `W(A♭)` if and only if `θ_n(a) = 0`. -/
theorem frobenius_pow_E_dvd_iff (c : Chart p A f) (n : ℕ) {a : _root_.WittVector p (PreTilt A p)} :
    (frobeniusEquiv p (PreTilt A p) ^ n) c.E ∣ a ↔ fontaineThetaPow A p n a = 0 :=
  frobenius_pow_dvd_iff_fontaineThetaPow_eq_zero c.ker_fontaineTheta_eq_span_E n

end TauCeti.Perfectoid.Chart
