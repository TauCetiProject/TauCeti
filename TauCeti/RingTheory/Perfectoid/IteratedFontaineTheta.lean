/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import TauCeti.RingTheory.WittVector.Frobenius.Basic

import TauCeti.RingTheory.WittVector.Complete

/-!
# Iterated Frobenius-shifted Fontaine maps

For a `p`-adically complete ring `A` in which `p` is not a unit, with tilt `A♭ = PreTilt A p` and
Witt vector Frobenius automorphism `φ` on `W(A♭)`, the `n`-fold Frobenius-shifted Fontaine map is
`θ_n = θ ∘ φ⁻ⁿ : W(A♭) → A` (`TauCeti.WittVector.fontaineThetaShifted`).

## Main definitions

* `TauCeti.WittVector.fontaineThetaShifted`: the ring homomorphism `θ_n = θ ∘ φ⁻ⁿ : W(A♭) → A`.

## Main results

* `TauCeti.WittVector.fontaineThetaShifted_zero`,
  `TauCeti.WittVector.fontaineThetaShifted_one_apply`,
  `TauCeti.WittVector.fontaineThetaShifted_add_apply`,
  `TauCeti.WittVector.fontaineThetaShifted_succ_apply`,
  `TauCeti.WittVector.fontaineThetaShifted_succ_frobenius`,
  `TauCeti.WittVector.fontaineThetaShifted_one_frobenius`,
  `TauCeti.WittVector.fontaineThetaShifted_add_frobeniusEquiv_pow`,
  `TauCeti.WittVector.fontaineThetaShifted_frobeniusEquiv_pow`,
  `TauCeti.WittVector.fontaineThetaShifted_comp_frobeniusEquiv_pow`:
  `θ_0 = θ`, `θ_1(x) = θ(φ⁻¹ x)`, `θ_{n+1}(x) = θ_n(φ⁻¹ x)`, `θ_{n+1}(φ x) = θ_n(x)`,
  `θ_{n+m}(φᵐ x) = θ_n(x)`, and `θ_n(φⁿ x) = θ(x)`.
* `TauCeti.WittVector.fontaineThetaShifted_teichmuller`: `θ_n([a]) = (φ⁻ⁿ(a))♯`.
* `TauCeti.WittVector.surjective_fontaineThetaShifted_iff`:
  `θ_n` is surjective if and only if `θ` is surjective.
* `TauCeti.WittVector.mk_fontaineThetaShifted_eq_coeff`:
  modulo `p`, `θ_n(x)` is `PreTilt.coeff n (x.coeff 0)`.
* `TauCeti.WittVector.frobeniusEquiv_pow_mem_ker_fontaineThetaShifted_iff`,
  `TauCeti.WittVector.frobenius_mem_ker_fontaineThetaShifted_succ_iff`,
  `TauCeti.WittVector.ker_fontaineThetaShifted`,
  `TauCeti.WittVector.ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow`,
  `TauCeti.WittVector.ker_fontaineThetaShifted_one_eq_span_frobenius`,
  `TauCeti.WittVector.ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow_iff`,
  `TauCeti.WittVector.frobeniusEquiv_pow_dvd_iff_fontaineThetaShifted_eq_zero`:
  `ker θ_n = φⁿ(ker θ)`, `ker θ_n = (φⁿ(ξ)) ↔ ker θ = (ξ)`, and `φⁿ(ξ) ∣ a ↔ θ_n(a) = 0`.
* `TauCeti.WittVector.coeff_zero_eq_zero_of_forall_fontaineThetaShifted_eq_zero`,
  `TauCeti.WittVector.mem_iInf_ker_fontaineThetaShifted_of_natCast_mul`,
  `TauCeti.WittVector.iInf_ker_fontaineThetaShifted_eq_bot`,
  `TauCeti.WittVector.eq_zero_of_forall_fontaineThetaShifted_eq_zero`:
  when `p ∈ nonZeroDivisors A`, `⋂_n ker θ_n = ⊥`.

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
noncomputable def fontaineThetaShifted (n : ℕ) : 𝕎 A♭ →+* A :=
  (fontaineTheta A p).comp (frobeniusEquiv p A♭ ^ n).symm.toRingHom

variable {A p}

/-- The defining formula `θ_n(x) = θ((φⁿ)⁻¹(x))`. -/
theorem fontaineThetaShifted_apply (n : ℕ) (x : 𝕎 A♭) :
    fontaineThetaShifted A p n x = fontaineTheta A p ((frobeniusEquiv p A♭ ^ n).symm x) := by rfl

/-- At `n = 0`, `θ_0` is Fontaine's map `θ`. -/
@[simp]
theorem fontaineThetaShifted_zero : fontaineThetaShifted A p 0 = fontaineTheta A p := by
  ext x
  simp [fontaineThetaShifted_apply, ← RingAut.inv_apply]

/-- At `n = 1`, `θ_1(x) = θ(φ⁻¹ x)`. -/
theorem fontaineThetaShifted_one_apply (x : 𝕎 A♭) :
    fontaineThetaShifted A p 1 x = fontaineTheta A p ((frobeniusEquiv p A♭).symm x) := by
  simp [fontaineThetaShifted_apply]

/-- Additive shift formula `θ_{n+m}(x) = θ_n((φᵐ)⁻¹ x)`. -/
theorem fontaineThetaShifted_add_apply (n m : ℕ) (x : 𝕎 A♭) :
    fontaineThetaShifted A p (n + m) x =
      fontaineThetaShifted A p n ((frobeniusEquiv p A♭ ^ m).symm x) := by
  simp [fontaineThetaShifted_apply, add_comm n m, ← RingAut.inv_apply, pow_add, mul_inv_rev]

/-- Step formula `θ_{n+1}(x) = θ_n(φ⁻¹ x)`. -/
theorem fontaineThetaShifted_succ_apply (n : ℕ) (x : 𝕎 A♭) :
    fontaineThetaShifted A p (n + 1) x =
      fontaineThetaShifted A p n ((frobeniusEquiv p A♭).symm x) := by
  rw [fontaineThetaShifted_add_apply, pow_one]

/-- Shifting by Frobenius satisfies `θ_{n+1}(φ x) = θ_n(x)`. -/
@[simp]
theorem fontaineThetaShifted_succ_frobenius (n : ℕ) (x : 𝕎 A♭) :
    fontaineThetaShifted A p (n + 1) (frobenius x) = fontaineThetaShifted A p n x := by
  rw [fontaineThetaShifted_succ_apply, ← _root_.WittVector.frobeniusEquiv_apply,
    RingEquiv.symm_apply_apply]

/-- At `n = 1`, `θ_1(φ x) = θ(x)`. -/
@[simp]
theorem fontaineThetaShifted_one_frobenius (x : 𝕎 A♭) :
    fontaineThetaShifted A p 1 (frobenius x) = fontaineTheta A p x := by
  rw [fontaineThetaShifted_succ_frobenius, fontaineThetaShifted_zero]

/-- Shifting by `m` powers of Frobenius satisfies `θ_{n+m}(φᵐ x) = θ_n(x)`. -/
@[simp]
theorem fontaineThetaShifted_add_frobeniusEquiv_pow (n m : ℕ) (x : 𝕎 A♭) :
    fontaineThetaShifted A p (n + m) ((frobeniusEquiv p A♭ ^ m) x) =
      fontaineThetaShifted A p n x := by
  rw [fontaineThetaShifted_add_apply, RingEquiv.symm_apply_apply]

/-- Composing `θ_n` with `φⁿ` recovers Fontaine's map `θ`. -/
@[simp]
theorem fontaineThetaShifted_frobeniusEquiv_pow (n : ℕ) (x : 𝕎 A♭) :
    fontaineThetaShifted A p n ((frobeniusEquiv p A♭ ^ n) x) = fontaineTheta A p x := by
  simpa using fontaineThetaShifted_add_frobeniusEquiv_pow (A := A) (p := p) 0 n x

/-- As ring homomorphisms, `θ_n ∘ φⁿ = θ`. -/
theorem fontaineThetaShifted_comp_frobeniusEquiv_pow (n : ℕ) :
    (fontaineThetaShifted A p n).comp (frobeniusEquiv p A♭ ^ n).toRingHom = fontaineTheta A p :=
  RingHom.ext fun x ↦ fontaineThetaShifted_frobeniusEquiv_pow n x

/-- On a Teichmüller lift, `θ_n([a]) = (φ⁻ⁿ(a))♯`. -/
@[simp]
theorem fontaineThetaShifted_teichmuller (n : ℕ) (a : A♭) :
    fontaineThetaShifted A p n (teichmuller p a) =
      (((_root_.frobeniusEquiv A♭ p).symm ^ n) a).untilt := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [fontaineThetaShifted_succ_apply, frobeniusEquiv_symm_teichmuller, ih, pow_succ,
      RingAut.mul_apply]

/-- `θ_n` is surjective if and only if `θ` is surjective. -/
theorem surjective_fontaineThetaShifted_iff (n : ℕ) :
    Function.Surjective (fontaineThetaShifted A p n) ↔ Function.Surjective (fontaineTheta A p) := by
  have h : ⇑(fontaineThetaShifted A p n) = fontaineTheta A p ∘ (frobeniusEquiv p A♭ ^ n).symm :=
    funext (fontaineThetaShifted_apply n)
  rw [h]
  exact (frobeniusEquiv p A♭ ^ n).symm.surjective.of_comp_iff (fontaineTheta A p)

/-- Modulo `p`, the value `θ_n(x)` is the `n`-th coordinate of `x.coeff 0` in the tilt `A♭`. -/
theorem mk_fontaineThetaShifted_eq_coeff (n : ℕ) (x : 𝕎 A♭) :
    Ideal.Quotient.mk (span {(p : A)}) (fontaineThetaShifted A p n x) =
      PreTilt.coeff n (x.coeff 0) := by
  induction n generalizing x with
  | zero => rw [fontaineThetaShifted_zero]; exact mk_fontaineTheta x
  | succ n ih =>
    obtain ⟨y, rfl⟩ := (frobeniusEquiv p A♭).surjective x
    rw [WittVector.frobeniusEquiv_apply, fontaineThetaShifted_succ_frobenius, ih y,
      coeff_frobenius_charP, ← _root_.frobenius_def]
    exact (PreTilt.coeff_frobenius n (y.coeff 0)).symm

/-- `φⁿ(x)` lies in `ker θ_n` if and only if `x` lies in `ker θ`. -/
theorem frobeniusEquiv_pow_mem_ker_fontaineThetaShifted_iff (n : ℕ) {x : 𝕎 A♭} :
    (frobeniusEquiv p A♭ ^ n) x ∈ RingHom.ker (fontaineThetaShifted A p n) ↔
      x ∈ RingHom.ker (fontaineTheta A p) := by
  rw [RingHom.mem_ker, RingHom.mem_ker, fontaineThetaShifted_frobeniusEquiv_pow]

/-- `φ(x)` lies in `ker θ_{n+1}` if and only if `x` lies in `ker θ_n`. -/
theorem frobenius_mem_ker_fontaineThetaShifted_succ_iff (n : ℕ) {x : 𝕎 A♭} :
    frobenius x ∈ RingHom.ker (fontaineThetaShifted A p (n + 1)) ↔
      x ∈ RingHom.ker (fontaineThetaShifted A p n) := by
  rw [RingHom.mem_ker, RingHom.mem_ker, fontaineThetaShifted_succ_frobenius]

/-- The kernel of `θ_n` is `φⁿ(ker θ)`. -/
theorem ker_fontaineThetaShifted (n : ℕ) :
    RingHom.ker (fontaineThetaShifted A p n) =
      (RingHom.ker (fontaineTheta A p)).map ((frobeniusEquiv p A♭ ^ n).toRingHom) := by
  rw [fontaineThetaShifted, ← RingHom.comap_ker]
  exact Ideal.comap_symm (frobeniusEquiv p A♭ ^ n)

/-- `ker θ_n = (φⁿ(ξ))` if and only if `ker θ = (ξ)`. -/
theorem ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow_iff (n : ℕ) {ξ : 𝕎 A♭} :
    RingHom.ker (fontaineThetaShifted A p n) = span {(frobeniusEquiv p A♭ ^ n) ξ} ↔
      RingHom.ker (fontaineTheta A p) = span {ξ} := by
  have hspan : span {(frobeniusEquiv p A♭ ^ n) ξ} =
      (span {ξ}).map (frobeniusEquiv p A♭ ^ n).toRingHom := by
    simp [map_span]
  rw [ker_fontaineThetaShifted, hspan]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hb : Function.Bijective (frobeniusEquiv p A♭ ^ n).toRingHom :=
    (frobeniusEquiv p A♭ ^ n).bijective
  rw [← comap_map_of_bijective _ hb (I := RingHom.ker (fontaineTheta A p)), h,
    comap_map_of_bijective _ hb]

/-- If `ker θ = (ξ)`, then `ker θ_n = (φⁿ(ξ))`. -/
theorem ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow {ξ : 𝕎 A♭}
    (h : RingHom.ker (fontaineTheta A p) = span {ξ}) (n : ℕ) :
    RingHom.ker (fontaineThetaShifted A p n) = span {(frobeniusEquiv p A♭ ^ n) ξ} :=
  (ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow_iff n).mpr h

/-- If `ker θ = (ξ)`, then `ker θ_1 = (φ(ξ))`. -/
theorem ker_fontaineThetaShifted_one_eq_span_frobenius {ξ : 𝕎 A♭}
    (h : RingHom.ker (fontaineTheta A p) = span {ξ}) :
    RingHom.ker (fontaineThetaShifted A p 1) = span {frobenius ξ} := by
  have h1 := ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow h 1
  rwa [pow_one, WittVector.frobeniusEquiv_apply] at h1

/-- If `ker θ = (ξ)`, then `φⁿ(ξ)` divides `a` if and only if `θ_n(a) = 0`. -/
theorem frobeniusEquiv_pow_dvd_iff_fontaineThetaShifted_eq_zero {ξ : 𝕎 A♭}
    (h : RingHom.ker (fontaineTheta A p) = span {ξ}) (n : ℕ) {a : 𝕎 A♭} :
    (frobeniusEquiv p A♭ ^ n) ξ ∣ a ↔ fontaineThetaShifted A p n a = 0 := by
  rw [← mem_span_singleton, ← ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow h n,
    RingHom.mem_ker]

/-- If every `θ_n` kills `a`, then the zeroth Witt coordinate `a.coeff 0` vanishes. -/
theorem coeff_zero_eq_zero_of_forall_fontaineThetaShifted_eq_zero {a : 𝕎 A♭}
    (h : ∀ n : ℕ, fontaineThetaShifted A p n a = 0) : a.coeff 0 = 0 := by
  -- `PreTilt A p` is definitionally `Perfection (ModP A p) p`, with coordinates `PreTilt.coeff`.
  refine Perfection.ext fun n ↦ ?_
  have hmk := mk_fontaineThetaShifted_eq_coeff n a
  rw [PreTilt.coeff_def, h n, map_zero] at hmk
  exact hmk.symm.trans (map_zero _).symm

/-- When `p` is a non-zero-divisor in `A`, `⋂_n ker θ_n` is `p`-saturated. -/
theorem mem_iInf_ker_fontaineThetaShifted_of_natCast_mul (hp : (p : A) ∈ nonZeroDivisors A)
    {x : 𝕎 A♭} (hx : (p : 𝕎 A♭) * x ∈ ⨅ n : ℕ, RingHom.ker (fontaineThetaShifted A p n)) :
    x ∈ ⨅ n : ℕ, RingHom.ker (fontaineThetaShifted A p n) :=
  mem_iInf.mpr fun n ↦ by
    have hpx := RingHom.mem_ker.mp (mem_iInf.mp hx n)
    rw [map_mul, map_natCast] at hpx
    exact RingHom.mem_ker.mpr (mem_nonZeroDivisors_iff_left.mp hp _ hpx)

/-- When `p` is a non-zero-divisor in `A`, the kernels `ker θ_n` have trivial intersection. -/
theorem iInf_ker_fontaineThetaShifted_eq_bot (hp : (p : A) ∈ nonZeroDivisors A) :
    (⨅ n : ℕ, RingHom.ker (fontaineThetaShifted A p n)) = ⊥ :=
  eq_bot_of_coeff_zero_eq_zero (p := p)
    (fun _ hx ↦ mem_iInf_ker_fontaineThetaShifted_of_natCast_mul hp hx)
    (fun _ hx ↦ coeff_zero_eq_zero_of_forall_fontaineThetaShifted_eq_zero fun n ↦
      RingHom.mem_ker.mp (mem_iInf.mp hx n))

/-- An element of `W(A♭)` killed by every `θ_n` is zero whenever `p ∈ nonZeroDivisors A`. -/
theorem eq_zero_of_forall_fontaineThetaShifted_eq_zero (hp : (p : A) ∈ nonZeroDivisors A)
    {a : 𝕎 A♭} (h : ∀ n : ℕ, fontaineThetaShifted A p n a = 0) : a = 0 := by
  have ha : a ∈ ⨅ n : ℕ, RingHom.ker (fontaineThetaShifted A p n) :=
    mem_iInf.mpr fun n ↦ RingHom.mem_ker.mpr (h n)
  rwa [iInf_ker_fontaineThetaShifted_eq_bot hp, mem_bot] at ha

end TauCeti.WittVector
