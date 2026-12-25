/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Map
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Factorial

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

/-- The coefficients of the logarithm in divided powers: `log (1 + x) = ∑ n, c n γ_n(x)` with
`c 0 = 0` and `c (n + 1) = (-1)^n n!`. -/
private def logCoeff (R : Type*) [Ring R] : ℕ → R
  | 0 => 0
  | n + 1 => (-1) ^ n * n.factorial

variable {p A ξ}

/-- Factorial multiples of an arbitrary sequence, with the factorial index shifted by `j`, are
summable in the completed envelope. -/
private theorem summable_natCast_factorial_add_mul (j : ℕ) (a : ℕ → Dhat) :
    Summable (fun i ↦ ((i + j).factorial : Dhat) * a i) := by
  simpa using (summable_nat_add_iff j).mpr ((isAdic p A ξ).summable_natCast_factorial_mul
    (Fact.out : p.Prime).ne_zero (Ideal.mem_span_singleton_self (p : Dhat)) (fun n ↦ a (n - j)))

variable (p A ξ) in
/-- The terms `(-1)^(i + j) (i + j)! γ_i(x)` of the expansion of `(-1)^j j! (1 + x)^(-(j + 1))`. -/
private def invTerm (x : D) (j i : ℕ) : Dhat :=
  ((i + j).factorial : Dhat) * ((-1) ^ (i + j) * ι ((γ).dpow i x))

private theorem invTerm_succ_left (x : D) (j i : ℕ) :
    invTerm p A ξ x (j + 1) i = -((i + j + 1 : ℕ) : Dhat) * invTerm p A ξ x j i := by
  simp only [invTerm, ← add_assoc, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  ring

private theorem natCast_mul_invTerm_succ {x : D} (hx : x ∈ periodPDEnvelope.pdIdeal p A ξ)
    (j i : ℕ) :
    ((i + 1 : ℕ) : Dhat) * invTerm p A ξ x j (i + 1) = ι x * invTerm p A ξ x (j + 1) i := by
  have h := congrArg ι ((γ).mul_dpow (m := 1) (n := i) hx)
  simp only [(γ).dpow_one hx, Nat.choose_one_right, add_comm 1 i, map_mul, map_natCast] at h
  simp only [invTerm, add_right_comm i 1 j, ← add_assoc]
  push_cast at h ⊢
  linear_combination (-((i + j + 1).factorial : Dhat) * (-1) ^ (i + j + 1)) * h

private theorem invTerm_zero_succ {x : D} (hx : x ∈ periodPDEnvelope.pdIdeal p A ξ) (i : ℕ) :
    invTerm p A ξ x 0 (i + 1) = -ι x * invTerm p A ξ x 0 i := by
  have h := congrArg ι ((γ).mul_dpow (m := 1) (n := i) hx)
  simp only [(γ).dpow_one hx, Nat.choose_one_right, add_comm 1 i, map_mul, map_natCast] at h
  simp only [invTerm, add_zero, Nat.factorial_succ, pow_succ]
  push_cast at h ⊢
  linear_combination ((i.factorial : Dhat) * (-1) ^ i) * h

/-- `∑ i, (-1)^(i + j) (i + j)! γ_i(x)` is `(-1)^j j!` times the inverse of `(1 + x)^(j + 1)`. -/
private theorem one_add_pow_mul_tsum_invTerm {x : D} (hx : x ∈ periodPDEnvelope.pdIdeal p A ξ)
    (j : ℕ) :
    (1 + ι x) ^ (j + 1) * ∑' i, invTerm p A ξ x j i = (-1) ^ j * (j.factorial : Dhat) := by
  have hs (j : ℕ) : HasSum (invTerm p A ξ x j) (∑' i, invTerm p A ξ x j i) :=
    (summable_natCast_factorial_add_mul j _).hasSum
  induction j with
  | zero =>
    have h := (hasSum_nat_add_iff' 1).mpr (hs 0)
    simp only [Finset.range_one, Finset.sum_singleton, invTerm_zero_succ hx] at h
    have h0 : invTerm p A ξ x 0 0 = 1 := by simp [invTerm, (γ).dpow_zero hx]
    rw [h0] at h
    have := h.unique ((hs 0).mul_left (-ι x))
    rw [zero_add, pow_one, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    linear_combination this
  | succ j ih =>
    have h := ((hs (j + 1)).neg.sub ((hs j).mul_left ((j + 1 : ℕ) : Dhat)))
    have h' : HasSum (fun i ↦ ((i : ℕ) : Dhat) * invTerm p A ξ x j i)
        (-∑' i, invTerm p A ξ x (j + 1) i - ((j + 1 : ℕ) : Dhat) * ∑' i, invTerm p A ξ x j i) := by
      convert h using 2 with i
      rw [invTerm_succ_left]
      push_cast
      ring
    have h'' := (hasSum_nat_add_iff' 1).mpr h'
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero,
      natCast_mul_invTerm_succ hx] at h''
    have := h''.unique ((hs (j + 1)).mul_left (ι x))
    rw [Nat.factorial_succ]
    push_cast at this ⊢
    linear_combination (-(1 + ι x) ^ (j + 1)) * this - ((j : Dhat) + 1) * ih

variable (p A ξ) in
/-- The double family `c (j + i) γ_j(w) γ_i(x)`, whose antidiagonal sums are the terms of the
logarithm of `1 + (w + x)`. -/
private def logDoubleTerm (w x : D) (ji : ℕ × ℕ) : Dhat :=
  logCoeff Dhat (ji.1 + ji.2) * ι ((γ).dpow ji.1 w * (γ).dpow ji.2 x)

private theorem summable_logDoubleTerm (w x : D) : Summable (logDoubleTerm p A ξ w x) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  refine (isAdic p A ξ).hasBasis_nhds_zero.tendsto_right_iff.mpr fun k _ ↦ ?_
  refine Filter.eventually_cofinite.mpr
    (((Set.finite_Iic (p ^ k)).prod (Set.finite_Iic (p ^ k))).subset ?_)
  rintro ⟨j, i⟩ hji
  by_contra hle
  simp only [Set.mem_prod, Set.mem_Iic, not_and_or, not_le] at hle
  obtain ⟨n, hn⟩ : ∃ n, j + i = n + 1 := ⟨j + i - 1, by omega⟩
  refine hji ?_
  simp only [logDoubleTerm, hn, logCoeff, SetLike.mem_coe]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
    (Ideal.natCast_factorial_mem_pow _ (Fact.out : p.Prime).ne_zero
      (Ideal.mem_span_singleton_self _) (by omega)))

/-- The logarithmic series written with the coefficients `logCoeff`, indexed from `0`. -/
private theorem hasSum_logCoeff_mul (x : periodPDEnvelope.pdIdeal p A ξ) :
    HasSum (fun n ↦ logCoeff Dhat n * ι ((γ).dpow n x)) (logOneAdd p A ξ x) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa [logCoeff, mul_assoc] using hasSum_logOneAdd p A ξ x

/-- Summing the double family along antidiagonals gives the logarithm of `1 + (w + x)`. -/
private theorem hasSum_logDoubleTerm_add {w x : D} (hw : w ∈ periodPDEnvelope.pdIdeal p A ξ)
    (hx : x ∈ periodPDEnvelope.pdIdeal p A ξ) :
    HasSum (logDoubleTerm p A ξ w x) (logOneAdd p A ξ ⟨w + x, add_mem hw hx⟩) := by
  have hF := (summable_logDoubleTerm (p := p) (A := A) (ξ := ξ) w x).hasSum
  have h1 : HasSum (logDoubleTerm p A ξ w x ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd)
      (∑' ji, logDoubleTerm p A ξ w x ji) := (Equiv.hasSum_iff _).mpr hF
  have h : HasSum (fun n : ℕ ↦ ∑ c : Finset.antidiagonal n, logDoubleTerm p A ξ w x (c : ℕ × ℕ))
      (∑' ji, logDoubleTerm p A ξ w x ji) :=
    h1.sigma fun n ↦ hasSum_fintype (fun c : Finset.antidiagonal n ↦ logDoubleTerm p A ξ w x c)
  have he : ∑' ji, logDoubleTerm p A ξ w x ji = logOneAdd p A ξ ⟨w + x, add_mem hw hx⟩ := by
    refine h.unique ((hasSum_logCoeff_mul ⟨w + x, add_mem hw hx⟩).congr_fun fun n ↦ ?_)
    rw [Finset.sum_coe_sort (Finset.antidiagonal n) (logDoubleTerm p A ξ w x),
      Finset.sum_congr rfl fun c hc ↦ by rw [logDoubleTerm, Finset.mem_antidiagonal.mp hc],
      ← Finset.mul_sum, ← map_sum, ← (γ).dpow_add hw hx]
  rwa [he] at hF

/-- The column sums of the double family for `w = (1 + x) y`: the column `j + 1` sums to the
`j`-th term of the logarithm of `1 + y`. -/
private theorem hasSum_logDoubleTerm_succ {x y : D} (hx : x ∈ periodPDEnvelope.pdIdeal p A ξ)
    (hy : y ∈ periodPDEnvelope.pdIdeal p A ξ) (j : ℕ) :
    HasSum (fun i ↦ logDoubleTerm p A ξ ((1 + x) * y) x (j + 1, i))
      (ι ((-1) ^ j * (j.factorial : D) * (γ).dpow (j + 1) y)) := by
  have hw : ι ((γ).dpow (j + 1) ((1 + x) * y)) =
      (1 + ι x) ^ (j + 1) * ι ((γ).dpow (j + 1) y) := by
    rw [(γ).dpow_mul hy, map_mul, map_pow, map_add, map_one]
  have h := (summable_natCast_factorial_add_mul (p := p) (A := A) (ξ := ξ) j
    fun i ↦ (-1) ^ (i + j) * ι ((γ).dpow i x)).hasSum.mul_left
      (ι ((γ).dpow (j + 1) ((1 + x) * y)))
  have hS := one_add_pow_mul_tsum_invTerm hx j
  simp only [invTerm] at hS
  convert h.congr_fun fun i ↦ ?_ using 1
  · rw [hw]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    linear_combination (-ι ((γ).dpow (j + 1) y)) * hS
  · rw [logDoubleTerm, show j + 1 + i = i + j + 1 by omega, logCoeff, map_mul]
    ring

variable (p A ξ) in
/-- **The functional equation of the logarithm.** For `x` and `y` in the base-compatible
divided-power ideal of the principal envelope, `log ((1 + x) (1 + y)) = log (1 + x) + log (1 + y)`
in its ordinary `p`-adic completion. This holds for every prime, including `2`. -/
theorem logOneAdd_add_add_mul (x y : periodPDEnvelope.pdIdeal p A ξ) :
    logOneAdd p A ξ (x + y + (x : D) • y) = logOneAdd p A ξ x + logOneAdd p A ξ y := by
  -- Write `x + y + x y = w + x` with `w = (1 + x) y`, expand `γ_n(w + x)` binomially and sum the
  -- resulting double family first along antidiagonals, then column by column.
  have hw : (1 + (x : D)) * y ∈ periodPDEnvelope.pdIdeal p A ξ := Ideal.mul_mem_left _ _ y.property
  have hF := hasSum_logDoubleTerm_add hw x.property
  have hcol := hF.prod_fiberwise fun j ↦ ((summable_logDoubleTerm (p := p) (A := A) (ξ := ξ)
    ((1 + (x : D)) * y) x).prod_factor j).hasSum
  have h0 : ∑' i, logDoubleTerm p A ξ ((1 + (x : D)) * y) x (0, i) = logOneAdd p A ξ x := by
    refine ((hasSum_logCoeff_mul x).congr_fun fun i ↦ ?_).tsum_eq
    rw [logDoubleTerm, zero_add, (γ).dpow_zero hw, one_mul]
  have hsum : HasSum (fun j ↦ ∑' i, logDoubleTerm p A ξ ((1 + (x : D)) * y) x (j, i))
      (logOneAdd p A ξ x + logOneAdd p A ξ y) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa only [Finset.range_one, Finset.sum_singleton, h0, add_sub_cancel_left,
      (hasSum_logDoubleTerm_succ x.property y.property _).tsum_eq] using hasSum_logOneAdd p A ξ y
  rw [← hcol.unique hsum]
  congr 1
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
  ring

variable (p A ξ) in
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
