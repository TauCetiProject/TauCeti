/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Map
public import TauCeti.RingTheory.DividedPowers.Padic.Logarithm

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
`log ((1 + x)^n) = n log (1 + x)`. The completed envelope need not be a `ℚ`-algebra, so these
identities are proved with the divided powers themselves: for `w = (1 + x) y`, the binomial
expansion of `γ_n(w + x)` gives a convergent double series, summed once along antidiagonals and
once along the powers of `w`, where the inner sums are the expansions of
`(-1)^j j! (1 + x)^(-(j + 1))`.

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

/-- The logarithm is the divided-power series for `log(1 + x)`. -/
theorem logOneAdd_def (x : periodPDEnvelope.pdIdeal p A ξ) :
    logOneAdd p A ξ x =
      ∑' n : ℕ, ι ((-1 : D) ^ n * (n.factorial : D) * (γ).dpow (n + 1) x) :=
  (γ).logOneAdd_def ι x

private theorem algebraMap_logTerm (x : periodPDEnvelope.pdIdeal p A ξ) (n : ℕ) :
    ι ((-1 : D) ^ n * (n.factorial : D) * (γ).dpow (n + 1) x) =
      (n.factorial : Dhat) * ((-1 : Dhat) ^ n * ι ((γ).dpow (n + 1) x)) := by
  simp [mul_left_comm, mul_assoc]

/-- The divided-power logarithmic series converges in the completed envelope, for every prime,
including `2`. -/
theorem hasSum_logOneAdd (x : periodPDEnvelope.pdIdeal p A ξ) :
    HasSum (fun n : ℕ ↦ ι ((-1 : D) ^ n * (n.factorial : D) * (γ).dpow (n + 1) x))
      (logOneAdd p A ξ x) :=
  (γ).hasSum_logOneAdd ι (isAdic p A ξ) (Fact.out : p.Prime).ne_zero x

/-- The canonical map on completions induced by a divided-power morphism commutes with the
logarithm of `1 + x`. This applies in particular to changes of principal generator. -/
theorem map_logOneAdd {B : Type*} [CommRing B] [Algebra ℤ_[p] B] {η : B}
    (f : D →+* periodPDEnvelope p B η)
    (hf : DividedPowers.IsDPMorphism (γ) (periodPDEnvelope.dividedPowers p B η) f)
    (x : periodPDEnvelope.pdIdeal p A ξ) :
    f.mapPeriodPDEnvelopeCompletion (logOneAdd p A ξ x) =
      logOneAdd p B η ⟨f x, hf.ideal_comp (Ideal.mem_map_of_mem f x.property)⟩ := by
  have hdp (n : ℕ) : f ((γ).dpow n x) =
      (periodPDEnvelope.dividedPowers p B η).dpow n (f x) := hf.map_dpow x.property
  have h := (hasSum_logOneAdd p A ξ x).map f.mapPeriodPDEnvelopeCompletion
    f.continuous_mapPeriodPDEnvelopeCompletion
  have h' : HasSum (fun n : ℕ ↦ algebraMap (periodPDEnvelope p B η)
      (periodPDEnvelopeCompletion p B η)
        ((-1 : periodPDEnvelope p B η) ^ n * (n.factorial : periodPDEnvelope p B η) *
          (periodPDEnvelope.dividedPowers p B η).dpow (n + 1) (f x)))
      (f.mapPeriodPDEnvelopeCompletion (logOneAdd p A ξ x)) := by
    simpa only [Function.comp_def, f.mapPeriodPDEnvelopeCompletion_of, map_mul, map_pow,
      map_neg, map_one, map_natCast, hdp] using h
  exact h'.unique (hasSum_logOneAdd p B η
    ⟨f x, hf.ideal_comp (Ideal.mem_map_of_mem f x.property)⟩)

/-- The partial sums in the uncompleted envelope converge to the logarithm after applying the
completion map. -/
theorem tendsto_sum_logOneAdd (x : periodPDEnvelope.pdIdeal p A ξ) :
    Tendsto (fun N : ℕ ↦ ι (∑ n ∈ range N,
      (-1 : D) ^ n * (n.factorial : D) * (γ).dpow (n + 1) x)) atTop
      (𝓝 (logOneAdd p A ξ x)) := by
  simpa only [map_sum] using (hasSum_logOneAdd p A ξ x).tendsto_sum_nat

@[simp]
theorem logOneAdd_zero : logOneAdd p A ξ 0 = 0 := by
  simp [logOneAdd_def, (γ).dpow_eval_zero (Nat.succ_ne_zero _)]

/-- At precision `p^k`, the logarithm is represented by any partial sum containing at least
`p^k` terms. This explicit estimate also holds at `p = 2`. -/
theorem logOneAdd_sub_sum_mem (x : periodPDEnvelope.pdIdeal p A ξ) {k N : ℕ}
    (hN : p ^ k ≤ N) :
    logOneAdd p A ξ x - ι (∑ n ∈ range N,
      (-1 : D) ^ n * (n.factorial : D) * (γ).dpow (n + 1) x) ∈
      (Ideal.span {(p : Dhat)}) ^ k := by
  have hs : Summable (fun n : ℕ ↦ (n.factorial : Dhat) *
      ((-1 : Dhat) ^ n * ι ((γ).dpow (n + 1) x))) :=
    (isAdic p A ξ).summable_natCast_factorial_mul (Fact.out : p.Prime).ne_zero
      (Ideal.mem_span_singleton_self _) _
  have h := (isAdic p A ξ).tsum_natCast_factorial_mul_sub_sum_mem
    (Fact.out : p.Prime).ne_zero (Ideal.mem_span_singleton_self _)
    (fun n ↦ (-1 : Dhat) ^ n * ι ((γ).dpow (n + 1) x)) hs hN
  simpa only [logOneAdd_def, map_sum, algebraMap_logTerm] using h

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
    (Fact.out : p.Prime).ne_zero x y

/-- **The logarithm of a power.** If `z = (1 + x)^n - 1` for `x` in the base-compatible
divided-power ideal, then `log (1 + z) = n log (1 + x)`. -/
theorem logOneAdd_eq_nsmul {x z : periodPDEnvelope.pdIdeal p A ξ} {n : ℕ}
    (h : (z : D) = (1 + (x : D)) ^ n - 1) :
    logOneAdd p A ξ z = n • logOneAdd p A ξ x := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, sub_self] at h
    rw [show z = 0 from Subtype.ext h, logOneAdd_zero, zero_smul]
  | succ n ih =>
    obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one (1 + (x : D)) n
    have hmem : (1 + (x : D)) ^ n - 1 ∈ periodPDEnvelope.pdIdeal p A ξ := by
      rw [hc, add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ x.property
    have hz : z = ⟨_, hmem⟩ + x + ((1 + (x : D)) ^ n - 1) • x := by
      apply Subtype.ext
      simp only [h, Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
      ring
    rw [hz, logOneAdd_add_add_mul, ih rfl, succ_nsmul]

end FunctionalEquation

end TauCeti.periodPDEnvelopeCompletion
