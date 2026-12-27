/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Map
public import TauCeti.RingTheory.DividedPowers.Logarithm

/-!
# The logarithmic series in the completed Fontaine envelope

For `x` in the divided-power ideal of the principal envelope `D`, the series
`∑ n ≥ 0, (-1)^n n! γ_{n+1}(x)` converges in its ordinary `p`-adic completion.
Its terms are the integral expressions for `(-1)^n x^{n+1}/(n+1)`; no denominator is
inverted in the completion. Modulo `p^k`, the sum is computed from the first `p^k` terms.
These assertions include `p = 2`.

For the image of the principal generator `ξ`, the terms are `(-1)^n n! ξ^{n+1}/(n+1)!`.
In particular this constructs the convergent expression used for the crystalline period
`log[ε]` after taking `x = [ε] - 1`. Nonvanishing and comparison with the de Rham logarithm
are separate statements.

The logarithm turns products into sums: for `x` and `y` in the divided-power ideal,
`log ((1 + x) (1 + y)) = log (1 + x) + log (1 + y)`, and consequently
`log ((1 + x)^n) = n log (1 + x)`. These identities specialize
`DividedPowers.logOneAdd_add_add_mul` and `DividedPowers.logOneAdd_eq_nsmul` to the completion map.

## Main results

* `TauCeti.periodPDEnvelopeCompletion.logOneAdd`: the logarithm of `1 + x`, with its convergent
  expansion `TauCeti.periodPDEnvelopeCompletion.hasSum_logOneAdd`.
* `TauCeti.periodPDEnvelopeCompletion.logOneAdd_add_add_mul`: the functional equation
  `log (1 + (x + y + x y)) = log (1 + x) + log (1 + y)`.
* `TauCeti.periodPDEnvelopeCompletion.logOneAdd_eq_nsmul`: `log ((1 + x)^n) = n log (1 + x)`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §§2.2–2.3.
-/

public noncomputable section

open Filter Topology Finset

namespace TauCeti.periodPDEnvelopeCompletion

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra ℤ_[p] A] (ξ : A)

local notation "D" => periodPDEnvelope p A ξ
local notation "Dhat" => periodPDEnvelopeCompletion p A ξ
local notation "ι" => algebraMap D Dhat
local notation "γ" => periodPDEnvelope.dividedPowers p A ξ

/-- The logarithm of `1 + x`, for `x` in the base-compatible divided-power ideal of the
principal envelope, evaluated in its ordinary `p`-adic completion. -/
def logOneAdd (x : periodPDEnvelope.pdIdeal p A ξ) : Dhat :=
  (γ).logOneAdd ι x

/-- The principal logarithm specializes the divided-power logarithm to the completion map. -/
theorem logOneAdd_eq_dividedPowers_logOneAdd (x : periodPDEnvelope.pdIdeal p A ξ) :
    logOneAdd p A ξ x = (γ).logOneAdd ι x := (rfl)

/-- The logarithm is the divided-power series for `log(1 + x)`. -/
theorem logOneAdd_def (x : periodPDEnvelope.pdIdeal p A ξ) :
    logOneAdd p A ξ x =
      ∑' n : ℕ, ι ((-1 : D) ^ n * (n.factorial : D) * (γ).dpow (n + 1) x) :=
  (γ).logOneAdd_def ι x

/-- The divided-power logarithmic series converges in the completed envelope, for every prime,
including `2`. -/
theorem hasSum_logOneAdd (x : periodPDEnvelope.pdIdeal p A ξ) :
    HasSum (fun n : ℕ ↦ ι ((-1 : D) ^ n * (n.factorial : D) * (γ).dpow (n + 1) x))
      (logOneAdd p A ξ x) :=
  (γ).hasSum_logOneAdd ι (isAdic p A ξ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _) x

/-- The canonical map on completions induced by a divided-power morphism commutes with the
logarithm of `1 + x`. This applies in particular to changes of principal generator. -/
theorem map_logOneAdd {B : Type*} [CommRing B] [Algebra ℤ_[p] B] {η : B}
    (f : D →+* periodPDEnvelope p B η)
    (hf : DividedPowers.IsDPMorphism (γ) (periodPDEnvelope.dividedPowers p B η) f)
    (x : periodPDEnvelope.pdIdeal p A ξ) :
    f.mapPeriodPDEnvelopeCompletion (logOneAdd p A ξ x) =
      logOneAdd p B η ⟨f x, hf.ideal_comp (Ideal.mem_map_of_mem f x.property)⟩ :=
  (γ).map_logOneAdd ι (isAdic p A ξ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _) (algebraMap _ (periodPDEnvelopeCompletion p B η)) hf
    f.mapPeriodPDEnvelopeCompletion
    f.continuous_mapPeriodPDEnvelopeCompletion (RingHom.ext f.mapPeriodPDEnvelopeCompletion_of) x

/-- The partial sums in the uncompleted envelope converge to the logarithm after applying the
completion map. -/
theorem tendsto_sum_logOneAdd (x : periodPDEnvelope.pdIdeal p A ξ) :
    Tendsto (fun N : ℕ ↦ ι (∑ n ∈ range N,
      (-1 : D) ^ n * (n.factorial : D) * (γ).dpow (n + 1) x)) atTop
      (𝓝 (logOneAdd p A ξ x)) := by
  simpa only [map_sum] using (hasSum_logOneAdd p A ξ x).tendsto_sum_nat

@[simp]
theorem logOneAdd_zero : logOneAdd p A ξ 0 = 0 :=
  (γ).logOneAdd_zero ι

/-- At precision `p^k`, the logarithm is represented by any partial sum containing at least
`p^k` terms. This explicit estimate also holds at `p = 2`. -/
theorem logOneAdd_sub_sum_mem (x : periodPDEnvelope.pdIdeal p A ξ) {k N : ℕ}
    (hN : p ^ k ≤ N) :
    logOneAdd p A ξ x - ι (∑ n ∈ range N,
      (-1 : D) ^ n * (n.factorial : D) * (γ).dpow (n + 1) x) ∈
      (Ideal.span {(p : Dhat)}) ^ k :=
  (γ).logOneAdd_sub_sum_mem ι (isAdic p A ξ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _) x hN

/-- Reduction of the logarithm to `D/p^k` is a finite sum of its divided-power terms. -/
theorem evalₐ_logOneAdd (x : periodPDEnvelope.pdIdeal p A ξ) {k N : ℕ} (hN : p ^ k ≤ N) :
    AdicCompletion.evalₐ (Ideal.span {(p : D)}) k (logOneAdd p A ξ x) =
      Ideal.Quotient.mk _ (∑ n ∈ range N,
        (-1 : D) ^ n * (n.factorial : D) * (γ).dpow (n + 1) x) := by
  have hker : RingHom.ker (AdicCompletion.evalₐ (Ideal.span {(p : D)}) k :
      Dhat →+* D ⧸ Ideal.span {(p : D)} ^ k) = (Ideal.span {(p : Dhat)}) ^ k := by
    simpa only [Ideal.map_pow, Ideal.map_span_natCast] using
      AdicCompletion.ker_evalₐ_eq_map_pow
        (I := Ideal.span {(p : D)}) (Submodule.fg_span_singleton _) k
  have h := logOneAdd_sub_sum_mem p A ξ x hN
  rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero] at h
  simpa only [RingHom.coe_coe, AlgHom.commutes, Ideal.Quotient.algebraMap_eq] using h

/-! ### The functional equation -/

section FunctionalEquation

/-- **The functional equation of the logarithm.** For `x` and `y` in the base-compatible
divided-power ideal of the principal envelope, `log ((1 + x) (1 + y)) = log (1 + x) + log (1 + y)`
in its ordinary `p`-adic completion. This holds for every prime, including `2`. -/
theorem logOneAdd_add_add_mul (x y : periodPDEnvelope.pdIdeal p A ξ) :
    logOneAdd p A ξ (x + y + (x : D) • y) = logOneAdd p A ξ x + logOneAdd p A ξ y :=
  (γ).logOneAdd_add_add_mul ι (isAdic p A ξ)
    (Fact.out : p.Prime).ne_zero (Ideal.mem_span_singleton_self _) x y

/-- **The logarithm of a power.** If `z = (1 + x)^n - 1` for `x` in the base-compatible
divided-power ideal, then `log (1 + z) = n log (1 + x)`. -/
theorem logOneAdd_eq_nsmul {x z : periodPDEnvelope.pdIdeal p A ξ} {n : ℕ}
    (h : (z : D) = (1 + (x : D)) ^ n - 1) :
    logOneAdd p A ξ z = n • logOneAdd p A ξ x :=
  (γ).logOneAdd_eq_nsmul ι (isAdic p A ξ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _) h

end FunctionalEquation

end TauCeti.periodPDEnvelopeCompletion
