/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Completion
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Factorial
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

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
  ∑' n : ℕ, ι ((-1 : D) ^ n * (n.factorial : D) * (γ).dpow (n + 1) x)

/-- The logarithm is the divided-power series for `log(1 + x)`. -/
theorem logOneAdd_def (x : periodPDEnvelope.pdIdeal p A ξ) :
    logOneAdd p A ξ x =
      ∑' n : ℕ, ι ((-1 : D) ^ n * (n.factorial : D) * (γ).dpow (n + 1) x) :=
  (rfl)

private theorem algebraMap_logTerm (x : periodPDEnvelope.pdIdeal p A ξ) (n : ℕ) :
    ι ((-1 : D) ^ n * (n.factorial : D) * (γ).dpow (n + 1) x) =
      (n.factorial : Dhat) * ((-1 : Dhat) ^ n * ι ((γ).dpow (n + 1) x)) := by
  simp [mul_left_comm, mul_assoc]

/-- The divided-power logarithmic series converges in the completed envelope, for every prime,
including `2`. -/
theorem hasSum_logOneAdd (x : periodPDEnvelope.pdIdeal p A ξ) :
    HasSum (fun n : ℕ ↦ ι ((-1 : D) ^ n * (n.factorial : D) * (γ).dpow (n + 1) x))
      (logOneAdd p A ξ x) := by
  rw [logOneAdd_def]
  apply Summable.hasSum
  have h := (isAdic p A ξ).summable_natCast_factorial_mul (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self (p : Dhat))
    (fun n ↦ (-1 : Dhat) ^ n * ι ((γ).dpow (n + 1) x))
  simpa only [algebraMap_logTerm] using h

/-- The canonical map on completions induced by a divided-power morphism commutes with the
logarithm of `1 + x`. This applies in particular to changes of principal generator. -/
theorem map_logOneAdd {B : Type*} [CommRing B] [Algebra ℤ_[p] B] {η : B}
    (f : D →ₐ[ℤ] periodPDEnvelope p B η)
    (hf : DividedPowers.IsDPMorphism (γ) (periodPDEnvelope.dividedPowers p B η) f)
    (x : periodPDEnvelope.pdIdeal p A ξ) :
    AdicCompletion.mapₐ f Ideal.span_natCast_le_comap (logOneAdd p A ξ x) =
      logOneAdd p B η ⟨f x, hf.ideal_comp (Ideal.mem_map_of_mem f x.property)⟩ := by
  let F := AdicCompletion.mapₐ f
    (Ideal.span_natCast_le_comap (n := p))
  have hF : Continuous F.toRingHom :=
    ((isAdic p A ξ).continuous_iff_exists_pos_pow_map_le (isAdic p B η)).mpr
      ⟨1, Nat.one_pos, by simp only [pow_one, Ideal.map_span_natCast]; exact le_rfl⟩
  have hι (z : D) : F (ι z) = algebraMap (periodPDEnvelope p B η)
      (periodPDEnvelopeCompletion p B η) (f z) :=
    AdicCompletion.mapₐ_of f Ideal.span_natCast_le_comap z
  have hdp (n : ℕ) : f ((γ).dpow n x) =
      (periodPDEnvelope.dividedPowers p B η).dpow n (f x) := hf.map_dpow x.property
  have h := (hasSum_logOneAdd p A ξ x).map F.toRingHom hF
  have h' : HasSum (fun n : ℕ ↦ algebraMap (periodPDEnvelope p B η)
      (periodPDEnvelopeCompletion p B η)
        ((-1 : periodPDEnvelope p B η) ^ n * (n.factorial : periodPDEnvelope p B η) *
          (periodPDEnvelope.dividedPowers p B η).dpow (n + 1) (f x)))
      (F (logOneAdd p A ξ x)) := by
    simpa only [Function.comp_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hι, map_mul, map_pow,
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
  have hker : RingHom.ker (AdicCompletion.evalₐ (Ideal.span {(p : D)}) k) =
      (Ideal.span {(p : Dhat)}) ^ k := by
    simpa only [Ideal.map_pow, Ideal.map_span_natCast] using
      AdicCompletion.ker_evalₐ_eq_map_pow
        (I := Ideal.span {(p : D)}) (Submodule.fg_span_singleton _) k
  have h := logOneAdd_sub_sum_mem p A ξ x hN
  rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero] at h
  simpa only [AlgHom.commutes, Ideal.Quotient.algebraMap_eq] using h

end TauCeti.periodPDEnvelopeCompletion
