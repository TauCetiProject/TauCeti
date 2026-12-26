/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.AdicCompletion.CofinalLimit
public import TauCeti.RingTheory.AdicCompletion.Frobenius
public import TauCeti.RingTheory.AdicCompletion.Regular.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.Map

/-!
# Completions that are integral perfectoid

Let `A` be a commutative ring and `π ∈ A` a nonzerodivisor with `π ^ p ∣ p` such that the relative
Frobenius `A ⧸ π → A ⧸ π ^ p`, `[x] ↦ [x ^ p]`, is bijective. No completeness is assumed. Then
the `π`-adic completion `Â` of `A` is integral perfectoid. Indeed `Â` is complete for the image
`π'` of `π`, which stays a nonzerodivisor (`IsRegular.adicCompletion`); reduction identifies
`A ⧸ π ^ n` with `Â ⧸ π' ^ n` compatibly with `[x] ↦ [x ^ p]`, so the relative Frobenius of `Â`
is bijective (`TauCeti.frobeniusModPow_adicCompletion_bijective_iff`); and the criterion of
Bhatt–Morrow–Scholze applies
(`TauCeti.Perfectoid.IsIntegralPerfectoid.of_bijective_frobeniusModPow`).

Česnavičius's criterion is a special case. Let `B` be an `A`-algebra in which `p` is a unit and
in which `A` is integrally closed, such as `A[1/p]` when `A` is `p`-torsion-free and integrally
closed there. Suppose that Frobenius on `A ⧸ p` is surjective and that `(π ^ p) = (p)` for some
`π`, or more generally that `π ^ p ∣ p` and `p ∣ π ^ n` for some `n`. Then `π` is a
nonzerodivisor, relative Frobenius is surjective because `π ^ p ∣ p`, and it is injective because
`π ^ p ∣ y ^ p` makes `(y / π) ^ p` lie in `A`, so that `y / π` is integral over `A` and lies in
`A` (`TauCeti.frobeniusModPow_injective`). The `π`-adic and `p`-adic completions agree, since
`(π) ^ n ⊆ (p) ⊆ (π)` (`AdicCompletion.equivOfPowLe`), so the `p`-adic completion of `A` is
integral perfectoid.

## Main results

* `TauCeti.Perfectoid.isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow`: the
  `π`-adic completion of a ring with bijective relative Frobenius `A ⧸ π → A ⧸ π ^ p`, for a
  nonzerodivisor `π` with `π ^ p ∣ p`, is integral perfectoid.
* `TauCeti.Perfectoid.isIntegralPerfectoid_adicCompletion_of_dvd_of_dvd_pow`: if the `π`-adic
  completion of `A` is integral perfectoid and `π ∣ ϖ ∣ π ^ n`, then so is the `ϖ`-adic completion.
* `TauCeti.Perfectoid.isIntegralPerfectoid_adicCompletion_natCast_of_isIntegrallyClosedIn`: if
  `A` is integrally closed in an `A`-algebra in which `p` is a unit, `π ^ p ∣ p ∣ π ^ n`, and
  Frobenius on `A ⧸ p` is surjective, then the `p`-adic completion of `A` is integral perfectoid.

## References

* K. Česnavičius, *Purity for the Brauer group*, Lemma 4.7.
* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.10.
-/

public section

open Ideal
open scoped nonZeroDivisors

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] {π : A}

/-- **The completion of a ring with bijective relative Frobenius is integral perfectoid.** Let
`π ∈ A` be a nonzerodivisor with `π ^ p ∣ p` for which `A ⧸ π → A ⧸ π ^ p`, `[x] ↦ [x ^ p]`, is
bijective. Then the `π`-adic completion of `A` is integral perfectoid. -/
theorem isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow (hreg : π ∈ A⁰)
    (h : π ^ p ∣ (p : A)) (hbij : Function.Bijective (frobeniusModPow p h)) :
    IsIntegralPerfectoid p (AdicCompletion (span {π}) A) := by
  set f := algebraMap A (AdicCompletion (span {π}) A)
  have h' : f π ^ p ∣ (p : AdicCompletion (span {π}) A) := by
    simpa using map_dvd f h
  have : IsAdicComplete (span {f π}) (AdicCompletion (span {π}) A) := by
    simpa [map_span] using
      AdicCompletion.isAdicComplete_self (span {π}) (Submodule.fg_span_singleton π)
  have hreg' : f π ∈ (AdicCompletion (span {π}) A)⁰ :=
    isRegular_iff_mem_nonZeroDivisors.mp (isRegular_iff_mem_nonZeroDivisors.mpr hreg).adicCompletion
  exact .of_bijective_frobeniusModPow hreg'
    ((frobeniusModPow_adicCompletion_bijective_iff h h').mpr hbij)

/-- **Change of the element at which one completes.** If the `π`-adic completion of `A` is integral
perfectoid and `π ∣ ϖ ∣ π ^ n` for some `n`, then the `ϖ`-adic completion of `A` is integral
perfectoid. -/
theorem isIntegralPerfectoid_adicCompletion_of_dvd_of_dvd_pow {ϖ : A}
    [IsIntegralPerfectoid p (AdicCompletion (span {π}) A)] (h : π ∣ ϖ) {n : ℕ} (hn : ϖ ∣ π ^ n) :
    IsIntegralPerfectoid p (AdicCompletion (span {ϖ}) A) :=
  .of_ringEquiv (AdicCompletion.equivOfPowLe (I := span {π}) (J := span {ϖ})
    ⟨n, by rwa [span_singleton_pow, span_singleton_le_span_singleton]⟩
    ⟨1, by rwa [pow_one, span_singleton_le_span_singleton]⟩).toRingEquiv

/-- **Česnavičius's completion criterion.** Let `A` be integrally closed in an `A`-algebra `B` in
which `p` is a unit, for instance `A[1/p]` when `A` is `p`-torsion-free. Suppose that some `π ∈ A`
has `π ^ p ∣ p` and `p ∣ π ^ n` for some `n`, for instance `(π ^ p) = (p)`, and that Frobenius on
`A ⧸ p` is surjective. Then the `p`-adic completion of `A` is integral perfectoid (Česnavičius,
*Purity for the Brauer group*, Lemma 4.7). -/
theorem isIntegralPerfectoid_adicCompletion_natCast_of_isIntegrallyClosedIn {B : Type*}
    [CommRing B] [Algebra A B] [IsIntegrallyClosedIn A B] (hpB : IsUnit (algebraMap A B p))
    (h : π ^ p ∣ (p : A)) {n : ℕ} (hn : (p : A) ∣ π ^ n)
    (hfrob : Function.Surjective fun x : ModP A p ↦ x ^ p) :
    IsIntegralPerfectoid p (AdicCompletion (span {(p : A)}) A) := by
  have hp := (Fact.out : p.Prime)
  -- `π` becomes a unit in `B`, and `π` is a nonzerodivisor of `A` since `A → B` is injective.
  have hπB : IsUnit (algebraMap A B π) := by
    obtain ⟨c, hc⟩ := h
    refine (isUnit_pow_iff hp.ne_zero).mp (isUnit_of_mul_isUnit_left (y := algebraMap A B c) ?_)
    rwa [← map_pow, ← map_mul, ← hc]
  have hreg : π ∈ A⁰ := mem_nonZeroDivisors_iff_right.mpr fun x hx ↦
    IsIntegralClosure.algebraMap_injective A A B <| by
      simpa [hπB.mul_left_eq_zero] using congrArg (algebraMap A B) hx
  have hbij : Function.Bijective (frobeniusModPow p h) :=
    ⟨frobeniusModPow_injective h hπB, (frobeniusModPow_surjective_iff h).mpr fun x ↦
      (((surjective_pow_modP_iff A).mp hfrob) x).imp fun _ ↦ h.trans⟩
  have := isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow hreg h hbij
  exact isIntegralPerfectoid_adicCompletion_of_dvd_of_dvd_pow
    ((dvd_pow_self π hp.ne_zero).trans h) hn

end TauCeti.Perfectoid
