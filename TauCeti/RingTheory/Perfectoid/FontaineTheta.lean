/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.RingTheory.WittVector.Complete
public import TauCeti.RingTheory.AdicCompletion.Perfection
public import TauCeti.RingTheory.Perfectoid.Untilt
public import TauCeti.RingTheory.WittVector.Primitive.Quotient
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Primitive.Torsion
import Mathlib.Tactic.LinearCombination

/-!
# The kernel of Fontaine's map

This file determines the kernel of Mathlib's Fontaine map `θ : W(A♭) → A`
(`WittVector.fontaineTheta`, where `A♭ = PreTilt A p`) in two settings:

1. **Characteristic `p`:** when `A` has characteristic `p`, `p = 0` in `A`, `A ⧸ p = A`, `A♭` is
   the perfection of `A`, and `θ` sends a Witt vector to the zeroth coordinate of its zeroth Witt
   component. So `ker θ = (p)` as soon as the zeroth coordinate `A♭ → A` is injective, for instance
   when `A` is reduced. Conversely, if `ker θ = (ξ)` is principal, the zeroth coordinate is
   injective (Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge theory*, proof of Lemma 3.10 and
   Example 3.15): its kernel `J` is `(ξ₀)`, since `θ` kills `[j]` for `j ∈ J`; the first two Witt
   coordinates of `p = ξ a` give `ξ₀ a₀ = 0` and `ξ₀ ^ p a₁ + ξ₁ a₀ ^ p = 1`, so `ξ₀ = ξ₀ e` for
   the idempotent `e = ξ₀ ^ p a₁ ∈ J`; and an idempotent of `A♭` has all coordinates equal, so
   `e = 0` and `J = (ξ₀) = 0`.
2. **Regular `π`-adic setting** (Scholze, *Étale cohomology of diamonds*, Lemma 3.14;
   Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge theory*, Lemma 3.10): let `A` be
   `π`-adically complete for a nonzerodivisor `π` with `π ^ p ∣ p` and bijective relative Frobenius
   `A ⧸ (π) → A ⧸ (π ^ p)`. When `π = ϖ.untilt` for `ϖ : A♭`, approximating `-p` modulo `π p` by
   untilts produces `α : W(A♭)` such that `ξ := p + [ϖ] α` lies in `ker θ`. Equipping `A♭` with its
   `(ϖ)`-adic topology makes `ξ` primitive, hence distinguished and a nonzerodivisor of `W(A♭)`.
   Repeated division using `(ξ, [ϖ]) = (p, [ϖ])` and `[ϖ]`-adic separatedness of `W(A♭) ⧸ (ξ)`
   shows `ker θ = (ξ)`. More generally, a `π` without pre-chosen `p`-power roots is associated to
   some `ϖ.untilt`.

For every `p`-adically complete `A`, the zeroth Witt coordinate of an element of `ker θ` reduces to
`0` modulo `p`, hence lies in the Jacobson radical of `A♭`. For integral perfectoid rings this
characterises the generators of `ker θ` as its distinguished elements
(`TauCeti.Perfectoid.IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished`).

## Main results

* `WittVector.fontaineTheta_eq_zero_iff_of_preTilt_coeff_zero_injective`,
  `WittVector.ker_fontaineTheta_eq_span_p_of_preTilt_coeff_zero_injective`: in characteristic `p`,
  if the zeroth tilt coordinate is injective, `θ x = 0 ↔ x.coeff 0 = 0` and `ker θ = (p)`;
  `WittVector.fontaineTheta_eq_zero_iff`, `WittVector.ker_fontaineTheta_eq_span_p` are the case of
  a reduced ring.
* `PreTilt.coeff_zero_injective_of_isPrincipal_ker_fontaineTheta`,
  `WittVector.ker_fontaineTheta_eq_span_p_of_isPrincipal`,
  `WittVector.isPrincipal_ker_fontaineTheta_iff_preTilt_coeff_zero_injective`: in characteristic
  `p`, a principal `ker θ` makes the zeroth tilt coordinate injective, hence is `(p)`.
* `WittVector.surjective_fontaineTheta_of_frobeniusModPow_surjective`: `θ` is surjective when `A`
  is `π`-adically complete with `π ^ p ∣ p` and surjective Frobenius `A ⧸ (π) → A ⧸ (π ^ p)`.
* `WittVector.exists_ker_fontaineTheta_eq_span_p_add_teichmuller_mul`: when `ϖ.untilt ∈ A⁰` has
  `ϖ.untilt ^ p ∣ p`, `A` is `(ϖ.untilt)`-adically complete, and relative Frobenius is bijective,
  `ker θ = (p + [ϖ] α)` for some `α : W(A♭)` with `p + [ϖ] α` distinguished and a nonzerodivisor.
* `WittVector.exists_isDistinguished_mem_nonZeroDivisors_ker_fontaineTheta`: the same for an
  arbitrary nonzerodivisor `π : A` with `π ^ p ∣ p`, `[IsAdicComplete (span {π}) A]`, and bijective
  relative Frobenius.
* `WittVector.isAdicComplete_span_pair_of_mem_ker_fontaineTheta`: `W(A♭)` is `(p, ξ)`-adically
  complete for every `ξ` in the kernel of `θ`.
* `WittVector.coeff_zero_mem_jacobson_of_mem_ker_fontaineTheta`: the zeroth Witt coordinate of an
  element of `ker θ` lies in the Jacobson radical of `A♭`.
* `WittVector.associated_of_ker_fontaineTheta_eq_span_of_isDistinguished`: a generator of `ker θ` is
  a unit multiple of every distinguished element of `ker θ`.
* `WittVector.natCast_dvd_fontaineTheta_sub_untilt`: `θ x ≡ (x₀)♯` modulo `p`.
* `WittVector.fontaineTheta_teichmuller_add_natCast_mul`: `θ([x] + p s) = x♯ + p θ(s)`.
* `WittVector.associated_untilt_coeff_zero_of_isDistinguished`: for a distinguished `ξ ∈ ker θ`,
  `(ξ₀)♯` is a unit multiple of `p`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Definition 3.5, Lemma 3.10
  and Example 3.15.
* P. Scholze, *Étale cohomology of diamonds*, Lemma 3.14.
-/

public section

open Ideal
open scoped nonZeroDivisors

namespace WittVector

section CharP

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [CharP A p]
  [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A]

/-- In characteristic `p`, Fontaine's map `θ : W(A♭) → A` vanishes at `x` exactly when the zeroth
coordinate in `A ⧸ p` of the zeroth Witt component of `x` does. -/
theorem fontaineTheta_eq_zero_iff_preTilt_coeff_coeff_zero_eq_zero
    (x : WittVector p (PreTilt A p)) :
    fontaineTheta A p x = 0 ↔ PreTilt.coeff 0 (x.coeff 0) = 0 := by
  -- `p = 0` in `A`, so reduction modulo `p` is injective
  rw [← mk_fontaineTheta, _root_.map_eq_zero_iff _ (ModP.mk_bijective (CharP.cast_eq_zero A p)).1]

/-- **Fontaine's map in characteristic `p`.** For a ring `A` of characteristic `p` whose zeroth
tilt coordinate `A♭ → A ⧸ p` is injective, `θ : W(A♭) → A` vanishes exactly on the Witt vectors
with vanishing zeroth component. -/
theorem fontaineTheta_eq_zero_iff_of_preTilt_coeff_zero_injective
    (hinj : Function.Injective (PreTilt.coeff (O := A) (p := p) 0))
    (x : WittVector p (PreTilt A p)) : fontaineTheta A p x = 0 ↔ x.coeff 0 = 0 := by
  rw [fontaineTheta_eq_zero_iff_preTilt_coeff_coeff_zero_eq_zero, _root_.map_eq_zero_iff _ hinj]

/-- **The kernel of Fontaine's map in characteristic `p` is `(p)`** when the zeroth tilt
coordinate `A♭ → A ⧸ p` is injective. -/
theorem ker_fontaineTheta_eq_span_p_of_preTilt_coeff_zero_injective
    (hinj : Function.Injective (PreTilt.coeff (O := A) (p := p) 0)) :
    RingHom.ker (fontaineTheta A p) = span {(p : WittVector p (PreTilt A p))} := by
  ext x
  rw [RingHom.mem_ker, fontaineTheta_eq_zero_iff_of_preTilt_coeff_zero_injective hinj,
    mem_span_p_iff_coeff_zero_eq_zero]

/-- **Fontaine's map in characteristic `p`.** For a reduced ring `A` of characteristic `p`,
`θ : W(A♭) → A` vanishes exactly on the Witt vectors with vanishing zeroth component. -/
theorem fontaineTheta_eq_zero_iff [IsReduced A] (x : WittVector p (PreTilt A p)) :
    fontaineTheta A p x = 0 ↔ x.coeff 0 = 0 :=
  fontaineTheta_eq_zero_iff_of_preTilt_coeff_zero_injective (PreTilt.coeff_injective 0) x

/-- **The kernel of Fontaine's map in characteristic `p` is `(p)`.** For a reduced ring `A` of
characteristic `p`, the kernel of `θ : W(A♭) → A` is generated by `p`; in particular it is
principal, as the definition of integral perfectoid rings requires. -/
theorem ker_fontaineTheta_eq_span_p [IsReduced A] :
    RingHom.ker (fontaineTheta A p) = span {(p : WittVector p (PreTilt A p))} :=
  ker_fontaineTheta_eq_span_p_of_preTilt_coeff_zero_injective (PreTilt.coeff_injective 0)

/-- **A principal Fontaine kernel in characteristic `p` makes the tilt embed modulo `p`**
(Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge theory*, proof of Lemma 3.10 and Example 3.15).
If `A` has characteristic `p` and the kernel of `θ : W(A♭) → A` is principal, then the zeroth
coordinate `A♭ → A ⧸ p` of the tilt is injective. Neither reducedness of `A` nor surjectivity of
Frobenius is assumed. -/
theorem _root_.PreTilt.coeff_zero_injective_of_isPrincipal_ker_fontaineTheta
    (h : (RingHom.ker (fontaineTheta A p)).IsPrincipal) :
    Function.Injective (PreTilt.coeff (O := A) (p := p) 0) := by
  obtain ⟨ξ, hξ⟩ := h
  rw [submodule_span_eq] at hξ
  have hpker : (p : WittVector p (PreTilt A p)) ∈ RingHom.ker (fontaineTheta A p) := by simp
  obtain ⟨a, ha⟩ := mem_span_singleton.mp (hξ ▸ hpker)
  have hξk : ξ ∈ RingHom.ker (fontaineTheta A p) := hξ ▸ mem_span_singleton_self ξ
  have hξ₀ : PreTilt.coeff 0 (ξ.coeff 0) = 0 :=
    (fontaineTheta_eq_zero_iff_preTilt_coeff_coeff_zero_eq_zero ξ).mp hξk
  -- the kernel `J` of the zeroth coordinate lies in `(ξ₀)`, since `[j] ∈ ker θ = (ξ)` for `j ∈ J`
  have hJ (j : PreTilt A p) (hj : PreTilt.coeff 0 j = 0) : ξ.coeff 0 ∣ j := by
    have hj' : teichmuller p j ∈ span {ξ} := hξ ▸
      (fontaineTheta_eq_zero_iff_preTilt_coeff_coeff_zero_eq_zero _).mpr
        (by rwa [teichmuller_coeff_zero])
    obtain ⟨b, hb⟩ := mem_span_singleton.mp hj'
    exact ⟨b.coeff 0, by rw [← mul_coeff_zero, ← hb, teichmuller_coeff_zero]⟩
  -- the Witt coordinates zero and one of `p = ξ a`
  have h0 : ξ.coeff 0 * a.coeff 0 = 0 := by rw [← mul_coeff_zero, ← ha, coeff_p_zero]
  have h1 : ξ.coeff 0 ^ p * a.coeff 1 + a.coeff 0 ^ p * ξ.coeff 1 = 1 := by
    rw [← mul_coeff_one_charP, ← ha, coeff_p_one]
  -- `e = ξ₀ ^ p a₁` satisfies `ξ₀ e = ξ₀`, so `e` is an idempotent in `J`; hence `e = 0`, `ξ₀ = 0`
  set e := ξ.coeff 0 ^ p * a.coeff 1 with he_def
  have hξe : ξ.coeff 0 * e = ξ.coeff 0 := by
    obtain ⟨c, hc⟩ := dvd_pow_self (a.coeff 0) hp.out.ne_zero
    linear_combination ξ.coeff 0 * h1 - ξ.coeff 0 * ξ.coeff 1 * hc - ξ.coeff 1 * c * h0
  have hpow (n : ℕ) : ξ.coeff 0 ^ (n + 1) * e = ξ.coeff 0 ^ (n + 1) := by
    induction n with
    | zero => rw [zero_add, pow_one, hξe]
    | succ n ih => rw [pow_succ', mul_assoc, ih, ← pow_succ']
  have hpow' := hpow (p - 1)
  rw [Nat.sub_add_cancel hp.out.one_le] at hpow'
  have he : IsIdempotentElem e := isIdempotentElem_iff.mpr <| by
    linear_combination a.coeff 1 * hpow' + (e - 1) * he_def
  have he₀ : PreTilt.coeff 0 e = 0 := by simp [he_def, hξ₀, hp.out.ne_zero]
  have he0 : e = 0 := PreTilt.ext fun n ↦ by
    rw [map_zero, PreTilt.coeff_eq_coeff_zero_of_isIdempotentElem he, he₀]
  rw [he0, mul_zero] at hξe
  refine (injective_iff_map_eq_zero _).mpr fun j hj ↦ ?_
  obtain ⟨c, rfl⟩ := hJ j hj
  rw [← hξe, zero_mul]

/-- **Principal Fontaine kernels in characteristic `p` are `(p)`** (Bhatt–Morrow–Scholze,
*Integral `p`-adic Hodge theory*, proof of Lemma 3.10 and Example 3.15). If `A` has
characteristic `p` and the kernel of `θ : W(A♭) → A` is principal, then it is generated by `p`. -/
theorem ker_fontaineTheta_eq_span_p_of_isPrincipal
    (h : (RingHom.ker (fontaineTheta A p)).IsPrincipal) :
    RingHom.ker (fontaineTheta A p) = span {(p : WittVector p (PreTilt A p))} :=
  ker_fontaineTheta_eq_span_p_of_preTilt_coeff_zero_injective
    (PreTilt.coeff_zero_injective_of_isPrincipal_ker_fontaineTheta h)

/-- In characteristic `p`, the kernel of Fontaine's map `θ : W(A♭) → A` is principal exactly when
the zeroth tilt coordinate `A♭ → A ⧸ p` is injective. -/
theorem isPrincipal_ker_fontaineTheta_iff_preTilt_coeff_zero_injective :
    (RingHom.ker (fontaineTheta A p)).IsPrincipal ↔
      Function.Injective (PreTilt.coeff (O := A) (p := p) 0) :=
  ⟨PreTilt.coeff_zero_injective_of_isPrincipal_ker_fontaineTheta,
    fun h ↦ ⟨⟨p, ker_fontaineTheta_eq_span_p_of_preTilt_coeff_zero_injective h⟩⟩⟩

end CharP

section Kernel

variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

/-- If `ξ ∈ ker θ`, then the tilt `A♭` is adically complete for the zeroth Witt coordinate
of `ξ`. -/
theorem isAdicComplete_span_coeff_zero_of_mem_ker_fontaineTheta {ξ : WittVector p (PreTilt A p)}
    (hξ : ξ ∈ RingHom.ker (fontaineTheta A p)) :
    IsAdicComplete (span {ξ.coeff 0}) (PreTilt A p) :=
  Perfection.isAdicComplete_span_singleton_of_coeff_zero_eq_zero <|
    (mk_fontaineTheta ξ).symm.trans (by rw [RingHom.mem_ker.mp hξ, map_zero])

/-- **`A_inf` is `(p, ξ)`-adically complete** for every element `ξ` of the kernel of
`θ : W(A♭) → A`: the tilt `A♭` is complete for the zeroth Witt coordinate of `ξ`. -/
theorem isAdicComplete_span_pair_of_mem_ker_fontaineTheta {ξ : WittVector p (PreTilt A p)}
    (hξ : ξ ∈ RingHom.ker (fontaineTheta A p)) :
    IsAdicComplete (span {(p : WittVector p (PreTilt A p)), ξ}) (WittVector p (PreTilt A p)) :=
  have := isAdicComplete_span_coeff_zero_of_mem_ker_fontaineTheta hξ
  isAdicComplete_span_pair_of_dvd_coeff_zero (ϖ := ξ.coeff 0) (by simp) dvd_rfl

/-- **Zeroth Witt coordinates of `ker θ` lie in the Jacobson radical.** If `ξ ∈ ker θ`, its zeroth
Witt coordinate `ξ₀ ∈ A♭` reduces modulo `p` to `θ ξ = 0` (`WittVector.mk_fontaineTheta`), so
`PreTilt A p` is `(ξ₀)`-adically complete and `ξ₀` lies in its Jacobson radical. -/
theorem coeff_zero_mem_jacobson_of_mem_ker_fontaineTheta {ξ : WittVector p (PreTilt A p)}
    (hξ : ξ ∈ RingHom.ker (fontaineTheta A p)) : ξ.coeff 0 ∈ Ring.jacobson (PreTilt A p) :=
  have := isAdicComplete_span_coeff_zero_of_mem_ker_fontaineTheta hξ
  IsAdicComplete.le_jacobson _ (mem_span_singleton_self _)

/-- If `ξ` generates the kernel of Fontaine's map, it is a unit multiple of every distinguished
element of the kernel. -/
theorem associated_of_ker_fontaineTheta_eq_span_of_isDistinguished
    {ξ η : WittVector p (PreTilt A p)} (hξ : RingHom.ker (fontaineTheta A p) = span {ξ})
    (hη : η ∈ RingHom.ker (fontaineTheta A p)) (hd : η.IsDistinguished) : Associated ξ η := by
  have h₀ := coeff_zero_mem_jacobson_of_mem_ker_fontaineTheta
    (hξ ▸ mem_span_singleton_self ξ : ξ ∈ RingHom.ker (fontaineTheta A p))
  rw [hξ] at hη
  obtain ⟨y, rfl⟩ := mem_span_singleton'.mp hη
  exact associated_unit_mul_right _ _
    ((isDistinguished_mul_iff_of_coeff_zero_mem_jacobson h₀ y).mp hd).1

/-- If the kernel of Fontaine's map is principal, every distinguished element of the
kernel generates it. -/
theorem ker_fontaineTheta_eq_span_of_isDistinguished {ξ η : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (fontaineTheta A p) = span {ξ})
    (hη : η ∈ RingHom.ker (fontaineTheta A p)) (hd : η.IsDistinguished) :
    RingHom.ker (fontaineTheta A p) = span {η} := by
  obtain ⟨u, rfl⟩ := associated_of_ker_fontaineTheta_eq_span_of_isDistinguished hξ hη hd
  rw [hξ, span_singleton_mul_right_unit u.isUnit]

/-- **Fontaine's map modulo `p`.** For every `x : W(A♭)`, `θ x` agrees modulo `p` with the sharp
`(x₀)♯` of its zeroth Witt coordinate: both reduce to the zeroth coordinate of `x₀` in `A ⧸ p`. -/
theorem natCast_dvd_fontaineTheta_sub_untilt (x : WittVector p (PreTilt A p)) :
    (p : A) ∣ fontaineTheta A p x - (x.coeff 0).untilt := by
  rw [← mem_span_singleton, ← Ideal.Quotient.eq, mk_fontaineTheta, PreTilt.mk_untilt_eq_coeff_zero]

/-- `θ([x] + p s) = x♯ + p θ(s)`: Fontaine's map on a Witt vector split as its Teichmüller part
plus a multiple of `p` (`WittVector.exists_eq_teichmuller_add_natCast_mul`). -/
theorem fontaineTheta_teichmuller_add_natCast_mul (x : PreTilt A p)
    (s : WittVector p (PreTilt A p)) :
    fontaineTheta A p (teichmuller p x + p * s) = x.untilt + p * fontaineTheta A p s := by
  rw [map_add, map_mul, map_natCast, fontaineTheta_teichmuller]

/-- **The sharp of the zeroth Witt coordinate of a distinguished element of `ker θ` is a unit
multiple of `p`.** Writing a distinguished `ξ` as `[ξ₀] + p u` with `u` a unit,
`0 = θ(ξ) = (ξ₀)♯ + p θ(u)`. -/
theorem associated_untilt_coeff_zero_of_isDistinguished {ξ : WittVector p (PreTilt A p)}
    (hξ : ξ ∈ RingHom.ker (fontaineTheta A p)) (hd : ξ.IsDistinguished) :
    Associated (ξ.coeff 0).untilt (p : A) := by
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hd
  have h := RingHom.mem_ker.mp hξ
  rw [hu, fontaineTheta_teichmuller_add_natCast_mul] at h
  have hθu : IsUnit (fontaineTheta A p u) := u.isUnit.map _
  refine Associated.symm ⟨-hθu.unit, ?_⟩
  rw [Units.val_neg, hθu.unit_spec]
  linear_combination -h

end Kernel

section Regular

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

local notation "A♭" => PreTilt A p

/-- **Surjectivity of Fontaine's `θ` from relative Frobenius.** If `A` is `π`-adically complete
with `π ^ p ∣ p` and surjective relative Frobenius `A ⧸ (π) → A ⧸ (π ^ p)`, then
`fontaineTheta A p` is surjective. -/
theorem surjective_fontaineTheta_of_frobeniusModPow_surjective {π : A}
    {hdvd : π ^ p ∣ (p : A)} [IsAdicComplete (span {π}) A]
    (hsurj : Function.Surjective (TauCeti.frobeniusModPow p hdvd)) :
    Function.Surjective (fontaineTheta A p) :=
  surjective_fontaineTheta (TauCeti.surjective_frobenius_modP_of_frobeniusModPow_surjective hsurj)

/-- Approximating `-p` modulo `ϖ.untilt * p` by an untilt produces `α : W(A♭)` such that
`p + [ϖ] α ∈ ker θ`. -/
private theorem exists_ker_p_add_teichmuller_mul {ϖ : A♭} {hdvd : ϖ.untilt ^ p ∣ (p : A)}
    [IsAdicComplete (span {ϖ.untilt}) A] (hreg : ϖ.untilt ∈ A⁰)
    (hbij : Function.Bijective (TauCeti.frobeniusModPow p hdvd)) :
    ∃ α : WittVector p A♭,
      (p : WittVector p A♭) + teichmuller p ϖ * α ∈ RingHom.ker (fontaineTheta A p) := by
  have hs := (TauCeti.frobeniusModPow_surjective_iff hdvd).mp hbij.2
  obtain ⟨f, c, hc⟩ := PreTilt.exists_mul_natCast_dvd_sub_untilt hdvd hs (-(p : A))
  have hdvd1 : ϖ.untilt ∣ (p : A) := (dvd_pow_self _ hp.out.ne_zero).trans hdvd
  have hf_dvd : ϖ.untilt ∣ f.untilt := by
    have hfeq : f.untilt = -(p : A) - ϖ.untilt * (p : A) * c := by linear_combination -hc
    rw [hfeq]
    exact dvd_sub (dvd_neg.mpr hdvd1) ((hdvd1.mul_left ϖ.untilt).mul_right c)
  obtain ⟨g, rfl⟩ := (PreTilt.dvd_iff_untilt_dvd hreg hbij.1).mpr hf_dvd
  obtain ⟨w, hw⟩ := surjective_fontaineTheta_of_frobeniusModPow_surjective hbij.2 c
  refine ⟨teichmuller p g + (p : WittVector p A♭) * w, ?_⟩
  suffices (p : A) + ϖ.untilt * (g.untilt + (p : A) * c) = 0 by simpa [hw]
  linear_combination -hc - map_mul PreTilt.untilt ϖ g

/-- One `[ϖ]`-division step inside `ker θ`: if `ξ ∈ ker θ` is distinguished with `ϖ ∣ ξ.coeff 0`,
then every `x ∈ ker θ` satisfies `x ≡ [ϖ] y (mod ξ)` for some `y ∈ ker θ`. -/
private theorem ker_fontaineTheta_div_step {ϖ : A♭} {hdvd : ϖ.untilt ^ p ∣ (p : A)}
    (hreg : ϖ.untilt ∈ A⁰) (hinj : Function.Injective (TauCeti.frobeniusModPow p hdvd))
    {ξ : WittVector p A♭} (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0)
    (hker : ξ ∈ RingHom.ker (fontaineTheta A p)) (x : RingHom.ker (fontaineTheta A p)) :
    ∃ y : RingHom.ker (fontaineTheta A p),
      (x : WittVector p A♭) - teichmuller p ϖ * (y : WittVector p A♭) ∈ span {ξ} := by
  have hdvd1 : ϖ.untilt ∣ (p : A) := (dvd_pow_self _ hp.out.ne_zero).trans hdvd
  have hx0 : PreTilt.coeff 0 ((x : WittVector p A♭).coeff 0) = 0 := by
    rw [← mk_fontaineTheta, RingHom.mem_ker.mp x.property, map_zero]
  have hp_dvd : (p : A) ∣ ((x : WittVector p A♭).coeff 0).untilt := by
    rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, PreTilt.mk_untilt_eq_coeff_zero]
    exact hx0
  have hϖ_dvd : ϖ ∣ (x : WittVector p A♭).coeff 0 :=
    (PreTilt.dvd_iff_untilt_dvd hreg hinj).mpr (hdvd1.trans hp_dvd)
  have hx_mem : (x : WittVector p A♭) ∈ span {ξ, teichmuller p ϖ} := by
    rw [hξ.span_pair_teichmuller_eq hξ₀, mem_span_p_teichmuller_iff]
    exact hϖ_dvd
  obtain ⟨u, y, huy⟩ := mem_span_pair.mp hx_mem
  have hy_ker : y ∈ RingHom.ker (fontaineTheta A p) := by
    rw [RingHom.mem_ker, ← mul_right_mem_nonZeroDivisors_eq_zero_iff hreg]
    simpa [RingHom.mem_ker.mp x.property, RingHom.mem_ker.mp hker] using
      congrArg (fontaineTheta A p) huy
  refine ⟨⟨y, hy_ker⟩, mem_span_singleton.mpr ⟨u, ?_⟩⟩
  linear_combination -huy

/-- If `ξ ∈ ker θ` is distinguished with `ϖ ∣ ξ.coeff 0`, then every element of `ker θ` is
divisible by `ξ`, since its image in the `[ϖ]`-adically Hausdorff quotient `W(A♭) ⧸ (ξ)` is
divisible by `[ϖ] ^ n` for all `n`. -/
private theorem ker_fontaineTheta_le_span {ϖ : A♭} {hdvd : ϖ.untilt ^ p ∣ (p : A)}
    [IsAdicComplete (span {ϖ.untilt}) A] (hreg : ϖ.untilt ∈ A⁰)
    (hinj : Function.Injective (TauCeti.frobeniusModPow p hdvd))
    {ξ : WittVector p A♭} (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0)
    (hker : ξ ∈ RingHom.ker (fontaineTheta A p)) :
    RingHom.ker (fontaineTheta A p) ≤ span {ξ} := by
  have : IsAdicComplete (span {ϖ}) A♭ := PreTilt.isAdicComplete_span_singleton_of_pow_dvd hdvd
  choose F hF using ker_fontaineTheta_div_step hreg hinj hξ hξ₀ hker
  let t : WittVector p A♭ ⧸ span {ξ} := Ideal.Quotient.mk (span {ξ}) (teichmuller p ϖ)
  have : IsAdicComplete (span {t}) (WittVector p A♭ ⧸ span {ξ}) :=
    hξ.isAdicComplete_quotient (Ideal.le_radical (mem_span_singleton.mpr hξ₀))
  intro x hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine IsHausdorff.haus' (I := span {t}) _ fun n ↦ ?_
  have hpow (k : ℕ) (z : RingHom.ker (fontaineTheta A p)) :
      Ideal.Quotient.mk (span {ξ}) (z : WittVector p A♭) =
        t ^ k * Ideal.Quotient.mk (span {ξ}) (F^[k] z : WittVector p A♭) := by
    induction k generalizing z with
    | zero => simp
    | succ k ih =>
      have h1 : Ideal.Quotient.mk (span {ξ}) (z : WittVector p A♭) =
          t * Ideal.Quotient.mk (span {ξ}) (F z : WittVector p A♭) := by
        rw [← map_mul, Ideal.Quotient.eq]
        exact hF z
      rw [h1, Function.iterate_succ_apply, ih (F z), pow_succ', mul_assoc]
  rw [smul_eq_mul, mul_top, SModEq.zero, span_singleton_pow, mem_span_singleton]
  exact ⟨_, hpow n ⟨x, hx⟩⟩

/-- **Generator of `ker θ` of the form `p + [ϖ] α`** (Scholze, *Étale cohomology of diamonds*,
Lemma 3.14; Bhatt–Morrow–Scholze, Lemma 3.10). Let `ϖ : PreTilt A p` be such that `ϖ.untilt` is a
nonzerodivisor of `A` with `ϖ.untilt ^ p ∣ p`, `A` is `(ϖ.untilt)`-adically complete, and relative
Frobenius `A ⧸ (ϖ.untilt) → A ⧸ (ϖ.untilt ^ p)` is bijective. Then there exists
`α : W(PreTilt A p)` such that `ξ := p + [ϖ] α` is distinguished, is a nonzerodivisor of
`W(PreTilt A p)`, and generates `ker (fontaineTheta A p)`. -/
theorem exists_ker_fontaineTheta_eq_span_p_add_teichmuller_mul {ϖ : A♭}
    {hdvd : ϖ.untilt ^ p ∣ (p : A)} [IsAdicComplete (span {ϖ.untilt}) A] (hreg : ϖ.untilt ∈ A⁰)
    (hbij : Function.Bijective (TauCeti.frobeniusModPow p hdvd)) :
    ∃ α : WittVector p A♭,
      ((p : WittVector p A♭) + teichmuller p ϖ * α).IsDistinguished ∧
        (p : WittVector p A♭) + teichmuller p ϖ * α ∈ (WittVector p A♭)⁰ ∧
        RingHom.ker (fontaineTheta A p) = span {(p : WittVector p A♭) + teichmuller p ϖ * α} := by
  have : IsAdicComplete (span {ϖ}) A♭ := PreTilt.isAdicComplete_span_singleton_of_pow_dvd hdvd
  obtain ⟨α, hker⟩ := exists_ker_p_add_teichmuller_mul hreg hbij
  have hξ : ((p : WittVector p A♭) + teichmuller p ϖ * α).IsDistinguished :=
    isDistinguished_p_add_teichmuller_mul_of_isAdicComplete (mem_span_singleton_self ϖ) α
  have hξ₀_dvd : ϖ ∣ ((p : WittVector p A♭) + teichmuller p ϖ * α).coeff 0 :=
    mem_span_p_teichmuller_iff.mp
      (add_mem (subset_span (by simp)) (mul_mem_right _ _ (subset_span (by simp))))
  refine ⟨α, hξ, hξ.mem_nonZeroDivisors,
    le_antisymm (ker_fontaineTheta_le_span hreg hbij.1 hξ hξ₀_dvd hker) ?_⟩
  exact span_le.mpr (Set.singleton_subset_iff.mpr hker)

/-- Transport `(π)`-adic completeness, regularity, and bijectivity of relative Frobenius along an
associated element `ϖ : PreTilt A p` obtained from `PreTilt.exists_associated_untilt`. -/
private theorem exists_untilt_of_frobeniusModPow_bijective {π : A} {hdvd : π ^ p ∣ (p : A)}
    [IsAdicComplete (span {π}) A] (hreg : π ∈ A⁰)
    (hbij : Function.Bijective (TauCeti.frobeniusModPow p hdvd)) :
    ∃ (ϖ : A♭) (hdvd' : ϖ.untilt ^ p ∣ (p : A)),
      IsAdicComplete (span {ϖ.untilt}) A ∧ ϖ.untilt ∈ A⁰ ∧
        Function.Bijective (TauCeti.frobeniusModPow p hdvd') := by
  have hs := (TauCeti.frobeniusModPow_surjective_iff hdvd).mp hbij.2
  obtain ⟨ϖ, -, hassoc⟩ := PreTilt.exists_associated_untilt hdvd hs
  have hspan : span {ϖ.untilt} = span {π} := by
    obtain ⟨u, hu⟩ := hassoc
    rw [← hu, span_singleton_mul_right_unit u.isUnit]
  have hc : IsAdicComplete (span {ϖ.untilt}) A := hspan ▸ inferInstance
  have hdvd' : ϖ.untilt ^ p ∣ (p : A) := (pow_dvd_pow_of_dvd hassoc.symm.dvd p).trans hdvd
  have hinj' : Function.Injective (TauCeti.frobeniusModPow p hdvd') :=
    (TauCeti.frobeniusModPow_injective_iff hdvd').mpr fun y hy ↦
      hassoc.symm.dvd.trans
        (((TauCeti.frobeniusModPow_injective_iff hdvd).mp hbij.1) y
          ((pow_dvd_pow_of_dvd hassoc.dvd p).trans hy))
  have hsurj' : Function.Surjective (TauCeti.frobeniusModPow p hdvd') :=
    (TauCeti.frobeniusModPow_surjective_iff hdvd').mpr fun x ↦
      (hs x).imp fun _ ↦ (pow_dvd_pow_of_dvd hassoc.symm.dvd p).trans
  obtain ⟨u, hu⟩ := hassoc
  have hreg' : ϖ.untilt ∈ A⁰ := hu ▸ mul_mem hreg u.isUnit.mem_nonZeroDivisors
  exact ⟨ϖ, hdvd', hc, hreg', hinj', hsurj'⟩

/-- **Regular distinguished generator of `ker θ`** (Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge
theory*, Lemma 3.10). If `A` is `π`-adically complete for a nonzerodivisor `π` with `π ^ p ∣ p` and
bijective relative Frobenius `A ⧸ (π) → A ⧸ (π ^ p)`, then `ker (fontaineTheta A p)` is generated
by a distinguished nonzerodivisor of `W(PreTilt A p)`. -/
theorem exists_isDistinguished_mem_nonZeroDivisors_ker_fontaineTheta {π : A}
    {hdvd : π ^ p ∣ (p : A)} [IsAdicComplete (span {π}) A] (hreg : π ∈ A⁰)
    (hbij : Function.Bijective (TauCeti.frobeniusModPow p hdvd)) :
    ∃ ξ : WittVector p A♭,
      ξ.IsDistinguished ∧ ξ ∈ (WittVector p A♭)⁰ ∧
        RingHom.ker (fontaineTheta A p) = span {ξ} := by
  obtain ⟨ϖ, hdvd', hc, hreg', hbij'⟩ := exists_untilt_of_frobeniusModPow_bijective hreg hbij
  obtain ⟨α, hξ, hξ_reg, hker⟩ :=
    exists_ker_fontaineTheta_eq_span_p_add_teichmuller_mul hreg' hbij'
  exact ⟨_, hξ, hξ_reg, hker⟩

end Regular

/-- If `x ↦ x ^ p` is surjective on `A` and `ker (fontaineTheta A p) ≤ Ideal.span {w}`, then the
untilt of the zeroth Witt coordinate of `w` divides `p` in `A`. -/
theorem untilt_coeff_zero_dvd_natCast {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
    {w : WittVector p (PreTilt A p)}
    (hker : RingHom.ker (fontaineTheta A p) ≤ Ideal.span {w})
    (hroot : Function.Surjective fun x : A ↦ x ^ p) :
    (w.coeff 0).untilt ∣ (p : A) := by
  obtain ⟨ϖ, hϖ⟩ := PreTilt.untilt_surjective hroot (p : A)
  have hmem : (p : WittVector p (PreTilt A p)) - teichmuller p ϖ ∈
      RingHom.ker (fontaineTheta A p) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, fontaineTheta_teichmuller, hϖ, sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hker hmem)
  have hcoeff := congrArg constantCoeff hc
  simp only [map_sub, map_natCast, CharP.cast_eq_zero, zero_sub, map_mul, constantCoeff_apply,
    teichmuller_coeff_zero] at hcoeff
  have hdvd_tilt : w.coeff 0 ∣ ϖ := ⟨-c.coeff 0, by linear_combination -hcoeff⟩
  simpa only [hϖ] using map_dvd PreTilt.untilt hdvd_tilt

end WittVector

end
