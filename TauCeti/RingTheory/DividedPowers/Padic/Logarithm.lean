/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Factorial
import Mathlib.Tactic.LinearCombination

/-!
# The divided-power logarithm in a complete adic ring

We sum the images of the divided powers along a ring homomorphism. This covers both
the completion map of a principal envelope and the identity on a completed ideal envelope.

The series `∑ n ≥ 0, (-1)^n n! γ_{n+1}(x)` converges in a complete `K`-adic target
whenever `K` contains the image of a nonzero natural number `q`. Modulo `K^k`, the
first `q^k` terms suffice. This includes every prime-adic completion, even at `2`.

`DividedPowers.map_logOneAdd` gives naturality under divided-power morphisms with
compatible continuous maps on the targets. In a separated target,
`DividedPowers.logOneAdd_add_add_mul` gives the functional equation
`log ((1 + x) (1 + y)) = log (1 + x) + log (1 + y)`.
-/

public noncomputable section

open Filter Topology Finset

namespace DividedPowers

variable {D Dhat : Type*} [CommRing D] [CommRing Dhat] {I : Ideal D}
  (γ : DividedPowers I) (ι : D →+* Dhat)

section

variable [TopologicalSpace Dhat]

/-- The logarithm of `1 + x` evaluated in the target of a ring map. -/
def logOneAdd (x : I) : Dhat :=
  ∑' n : ℕ, ι ((-1 : D) ^ n * (n.factorial : D) * γ.dpow (n + 1) x)

/-- The series defining the divided-power logarithm. -/
theorem logOneAdd_def (x : I) :
    γ.logOneAdd ι x = ∑' n : ℕ, ι ((-1 : D) ^ n * (n.factorial : D) * γ.dpow (n + 1) x) :=
  (rfl)

@[simp]
theorem logOneAdd_zero : γ.logOneAdd ι 0 = 0 := by
  simp [logOneAdd_def, γ.dpow_eval_zero (Nat.succ_ne_zero _)]

end

variable [UniformSpace Dhat] [IsUniformAddGroup Dhat] [CompleteSpace Dhat]
  {K : Ideal Dhat} (h : IsAdic K) {q : ℕ} (hq : q ≠ 0) (hqK : (q : Dhat) ∈ K)

include h hq hqK in
/-- The logarithmic series converges in a complete adic target. -/
theorem hasSum_logOneAdd (x : I) :
    HasSum (fun n : ℕ ↦ ι ((-1 : D) ^ n * (n.factorial : D) * γ.dpow (n + 1) x))
      (γ.logOneAdd ι x) := by
  apply Summable.hasSum
  simpa only [map_mul, map_pow, map_neg, map_one, map_natCast, mul_assoc, mul_left_comm] using
    h.summable_natCast_factorial_mul hq hqK
      (fun n ↦ (-1 : Dhat) ^ n * ι (γ.dpow (n + 1) x))

include h hq hqK in
/-- A continuous map commuting with a divided-power morphism preserves the logarithm. -/
theorem map_logOneAdd {D' E : Type*} [CommRing D'] [CommRing E] [TopologicalSpace E]
    [T2Space E] {J : Ideal D'} {γ' : DividedPowers J} (ι' : D' →+* E)
    {f : D →+* D'} (hf : IsDPMorphism γ γ' f) (g : Dhat →+* E) (hg : Continuous g)
    (comm : g.comp ι = ι'.comp f) (x : I) :
    g (γ.logOneAdd ι x) =
      γ'.logOneAdd ι' ⟨f x, hf.ideal_comp (Ideal.mem_map_of_mem f x.property)⟩ := by
  symm
  rw [logOneAdd_def]
  apply HasSum.tsum_eq
  refine ((γ.hasSum_logOneAdd ι h hq hqK x).map g hg).congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, ← RingHom.comp_apply, comm]
  simp only [RingHom.comp_apply, map_mul, map_pow, map_neg, map_one, map_natCast,
    hf.map_dpow x.property]

include h hq hqK in
/-- Modulo `K^k`, any partial sum with at least `q^k` terms represents the logarithm. -/
theorem logOneAdd_sub_sum_mem [T2Space Dhat] (x : I) {k N : ℕ} (hN : q ^ k ≤ N) :
    γ.logOneAdd ι x - ι (∑ n ∈ range N,
      (-1 : D) ^ n * (n.factorial : D) * γ.dpow (n + 1) x) ∈ K ^ k := by
  have hs := h.tsum_natCast_factorial_mul_sub_sum_mem hq hqK
    (fun n ↦ (-1 : Dhat) ^ n * ι (γ.dpow (n + 1) x))
    (h.summable_natCast_factorial_mul hq hqK _) hN
  simpa only [logOneAdd_def, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast,
    mul_assoc, mul_left_comm] using hs

variable {γ ι}

/-! ### The functional equation -/

section FunctionalEquation

/-- The coefficients of the logarithm in divided powers: `log (1 + x) = ∑ n, c n γ_n(x)` with
`c 0 = 0` and `c (n + 1) = (-1)^n n!`. -/
private def logCoeff (R : Type*) [Ring R] : ℕ → R
  | 0 => 0
  | n + 1 => (-1) ^ n * n.factorial

/-- The terms `(-1)^(i + j) (i + j)! γ_i(x)` of the expansion of `(-1)^j j! (1 + x)^(-(j + 1))`. -/
private def invTerm (γ : DividedPowers I) (ι : D →+* Dhat) (x : D) (j i : ℕ) : Dhat :=
  ((i + j).factorial : Dhat) * ((-1) ^ (i + j) * ι (γ.dpow i x))

section

omit [UniformSpace Dhat] [IsUniformAddGroup Dhat] [CompleteSpace Dhat]

private theorem invTerm_succ_left (x : D) (j i : ℕ) :
    invTerm γ ι x (j + 1) i = -((i + j + 1 : ℕ) : Dhat) * invTerm γ ι x j i := by
  simp only [invTerm, ← add_assoc, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  ring

private theorem natCast_mul_invTerm_succ {x : D} (hx : x ∈ I)
    (j i : ℕ) :
    ((i + 1 : ℕ) : Dhat) * invTerm γ ι x j (i + 1) = ι x * invTerm γ ι x (j + 1) i := by
  have h := congrArg ι (γ.mul_dpow (m := 1) (n := i) hx)
  simp only [γ.dpow_one hx, Nat.choose_one_right, add_comm 1 i, map_mul, map_natCast] at h
  simp only [invTerm, add_right_comm i 1 j, ← add_assoc]
  push_cast at h ⊢
  linear_combination (-((i + j + 1).factorial : Dhat) * (-1) ^ (i + j + 1)) * h

private theorem invTerm_zero_succ {x : D} (hx : x ∈ I) (i : ℕ) :
    invTerm γ ι x 0 (i + 1) = -ι x * invTerm γ ι x 0 i := by
  have h := congrArg ι (γ.mul_dpow (m := 1) (n := i) hx)
  simp only [γ.dpow_one hx, Nat.choose_one_right, add_comm 1 i, map_mul, map_natCast] at h
  simp only [invTerm, add_zero, Nat.factorial_succ, pow_succ]
  push_cast at h ⊢
  linear_combination ((i.factorial : Dhat) * (-1) ^ i) * h

end

variable [T2Space Dhat] [IsTopologicalRing Dhat]

include h hq hqK

/-- `∑ i, (-1)^(i + j) (i + j)! γ_i(x)` is `(-1)^j j!` times the inverse of `(1 + x)^(j + 1)`. -/
private theorem one_add_pow_mul_tsum_invTerm {x : D} (hx : x ∈ I)
    (j : ℕ) :
    (1 + ι x) ^ (j + 1) * ∑' i, invTerm γ ι x j i = (-1) ^ j * (j.factorial : Dhat) := by
  have hs (j : ℕ) : HasSum (invTerm γ ι x j) (∑' i, invTerm γ ι x j i) :=
    (h.summable_natCast_factorial_add_mul hq hqK j _).hasSum
  induction j with
  | zero =>
    have h := (hasSum_nat_add_iff' 1).mpr (hs 0)
    simp only [Finset.range_one, Finset.sum_singleton, invTerm_zero_succ hx] at h
    have h0 : invTerm γ ι x 0 0 = 1 := by simp [invTerm, γ.dpow_zero hx]
    rw [h0] at h
    have := h.unique ((hs 0).mul_left (-ι x))
    rw [zero_add, pow_one, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    linear_combination this
  | succ j ih =>
    have h := ((hs (j + 1)).neg.sub ((hs j).mul_left ((j + 1 : ℕ) : Dhat)))
    have h' : HasSum (fun i ↦ ((i : ℕ) : Dhat) * invTerm γ ι x j i)
        (-∑' i, invTerm γ ι x (j + 1) i - ((j + 1 : ℕ) : Dhat) * ∑' i, invTerm γ ι x j i) := by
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

/-- The double family `c (j + i) γ_j(w) γ_i(x)`, whose antidiagonal sums are the terms of the
logarithm of `1 + (w + x)`. -/
private def logDoubleTerm (γ : DividedPowers I) (ι : D →+* Dhat) (w x : D) (ji : ℕ × ℕ) : Dhat :=
  logCoeff Dhat (ji.1 + ji.2) * ι (γ.dpow ji.1 w * γ.dpow ji.2 x)

omit [T2Space Dhat] [IsTopologicalRing Dhat] in
private theorem summable_logDoubleTerm (w x : D) : Summable (logDoubleTerm γ ι w x) := by
  have : NonarchimedeanRing Dhat := h ▸ K.nonarchimedean
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  refine h.hasBasis_nhds_zero.tendsto_right_iff.mpr fun k _ ↦ ?_
  refine Filter.eventually_cofinite.mpr
    (((Set.finite_Iic (q ^ k)).prod (Set.finite_Iic (q ^ k))).subset ?_)
  rintro ⟨j, i⟩ hji
  by_contra hle
  simp only [Set.mem_prod, Set.mem_Iic, not_and_or, not_le] at hle
  obtain ⟨n, hn⟩ : ∃ n, j + i = n + 1 := ⟨j + i - 1, by omega⟩
  refine hji ?_
  simp only [logDoubleTerm, hn, logCoeff, SetLike.mem_coe]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
    (Ideal.natCast_factorial_mem_pow _ hq hqK (by omega)))

omit [T2Space Dhat] in
/-- The logarithmic series written with the coefficients `logCoeff`, indexed from `0`. -/
private theorem hasSum_logCoeff_mul (x : I) :
    HasSum (fun n ↦ logCoeff Dhat n * ι (γ.dpow n x)) (logOneAdd γ ι x) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa [logCoeff, mul_assoc] using hasSum_logOneAdd γ ι h hq hqK x

/-- Summing the double family along antidiagonals gives the logarithm of `1 + (w + x)`. -/
private theorem hasSum_logDoubleTerm_add {w x : D} (hw : w ∈ I)
    (hx : x ∈ I) :
    HasSum (logDoubleTerm γ ι w x) (logOneAdd γ ι ⟨w + x, add_mem hw hx⟩) := by
  have hF := (summable_logDoubleTerm h hq hqK (γ := γ) (ι := ι) w x).hasSum
  have h1 : HasSum (logDoubleTerm γ ι w x ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd)
      (∑' ji, logDoubleTerm γ ι w x ji) := (Equiv.hasSum_iff _).mpr hF
  have hsum : HasSum (fun n : ℕ ↦ ∑ c : Finset.antidiagonal n, logDoubleTerm γ ι w x (c : ℕ × ℕ))
      (∑' ji, logDoubleTerm γ ι w x ji) :=
    h1.sigma fun n ↦ hasSum_fintype (fun c : Finset.antidiagonal n ↦ logDoubleTerm γ ι w x c)
  have he : ∑' ji, logDoubleTerm γ ι w x ji = logOneAdd γ ι ⟨w + x, add_mem hw hx⟩ := by
    have hs := hasSum_logCoeff_mul (γ := γ) (ι := ι) h hq hqK ⟨w + x, add_mem hw hx⟩
    refine hsum.unique (hs.congr_fun fun n ↦ ?_)
    rw [Finset.sum_coe_sort (Finset.antidiagonal n) (logDoubleTerm γ ι w x),
      Finset.sum_congr rfl fun c hc ↦ by rw [logDoubleTerm, Finset.mem_antidiagonal.mp hc],
      ← Finset.mul_sum, ← map_sum, ← γ.dpow_add hw hx]
  rwa [he] at hF

/-- The column sums of the double family for `w = (1 + x) y`: the column `j + 1` sums to the
`j`-th term of the logarithm of `1 + y`. -/
private theorem hasSum_logDoubleTerm_succ {x y : D} (hx : x ∈ I)
    (hy : y ∈ I) (j : ℕ) :
    HasSum (fun i ↦ logDoubleTerm γ ι ((1 + x) * y) x (j + 1, i))
      (ι ((-1) ^ j * (j.factorial : D) * γ.dpow (j + 1) y)) := by
  have hw : ι (γ.dpow (j + 1) ((1 + x) * y)) =
      (1 + ι x) ^ (j + 1) * ι (γ.dpow (j + 1) y) := by
    rw [γ.dpow_mul hy, map_mul, map_pow, map_add, map_one]
  have hs := (h.summable_natCast_factorial_add_mul hq hqK j
    fun i ↦ (-1) ^ (i + j) * ι (γ.dpow i x)).hasSum.mul_left
      (ι (γ.dpow (j + 1) ((1 + x) * y)))
  have hS := one_add_pow_mul_tsum_invTerm (γ := γ) (ι := ι) h hq hqK hx j
  simp only [invTerm] at hS
  convert hs.congr_fun fun i ↦ ?_ using 1
  · rw [hw]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    linear_combination (-ι (γ.dpow (j + 1) y)) * hS
  · rw [logDoubleTerm, show j + 1 + i = i + j + 1 by omega, logCoeff, map_mul]
    ring

omit [IsTopologicalRing Dhat] in
variable (γ ι) in
/-- **The functional equation of the logarithm.** For `x` and `y` in the divided-power
ideal, `log ((1 + x) (1 + y)) = log (1 + x) + log (1 + y)`
in the complete separated `K`-adic target. -/
theorem logOneAdd_add_add_mul (x y : I) :
    logOneAdd γ ι (x + y + (x : D) • y) = logOneAdd γ ι x + logOneAdd γ ι y := by
  have : NonarchimedeanRing Dhat := h ▸ K.nonarchimedean
  -- Write `x + y + x y = w + x` with `w = (1 + x) y`, expand `γ_n(w + x)` binomially and sum the
  -- resulting double family first along antidiagonals, then column by column.
  have hw : (1 + (x : D)) * y ∈ I := Ideal.mul_mem_left _ _ y.property
  have hF := hasSum_logDoubleTerm_add (γ := γ) (ι := ι) h hq hqK hw x.property
  have hcol := hF.prod_fiberwise fun j ↦ ((summable_logDoubleTerm h hq hqK (γ := γ) (ι := ι)
    ((1 + (x : D)) * y) x).prod_factor j).hasSum
  have h0 : ∑' i, logDoubleTerm γ ι ((1 + (x : D)) * y) x (0, i) = logOneAdd γ ι x := by
    refine ((hasSum_logCoeff_mul (γ := γ) (ι := ι) h hq hqK x).congr_fun fun i ↦ ?_).tsum_eq
    rw [logDoubleTerm, zero_add, γ.dpow_zero hw, one_mul]
  have hsum : HasSum (fun j ↦ ∑' i, logDoubleTerm γ ι ((1 + (x : D)) * y) x (j, i))
      (logOneAdd γ ι x + logOneAdd γ ι y) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa only [Finset.range_one, Finset.sum_singleton, h0, add_sub_cancel_left,
      (hasSum_logDoubleTerm_succ (γ := γ) (ι := ι) h hq hqK x.property y.property _).tsum_eq] using
      hasSum_logOneAdd γ ι h hq hqK y
  rw [← hcol.unique hsum]
  congr 1
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
  ring

omit [IsTopologicalRing Dhat] in
variable (γ ι) in
/-- **The logarithm of a power.** If `z = (1 + x)^n - 1` for `x` in the divided-power
ideal, then `log (1 + z) = n log (1 + x)`. -/
theorem logOneAdd_eq_nsmul {x z : I} {n : ℕ}
    (hzpow : (z : D) = (1 + (x : D)) ^ n - 1) :
    γ.logOneAdd ι z = n • γ.logOneAdd ι x := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, sub_self] at hzpow
    rw [show z = 0 from Subtype.ext hzpow, logOneAdd_zero, zero_smul]
  | succ n ih =>
    obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one (1 + (x : D)) n
    have hmem : (1 + (x : D)) ^ n - 1 ∈ I := by
      rw [hc, add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ x.property
    have hz : z = ⟨_, hmem⟩ + x + ((1 + (x : D)) ^ n - 1) • x := by
      apply Subtype.ext
      simp only [hzpow, Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
      ring
    rw [hz, γ.logOneAdd_add_add_mul ι h hq hqK, ih rfl, succ_nsmul]

end FunctionalEquation

end DividedPowers
