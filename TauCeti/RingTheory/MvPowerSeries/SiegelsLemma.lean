/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.SiegelsLemma
public import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# Siegel's lemma for vanishing at the origin

Let `G_j`, for `j` in a finite type `ι`, be multivariate power series in finitely many variables.
Suppose that for each monomial `e` of total degree `< α` the coefficients of `e` in the `G_j` are,
after multiplication by a common nonzero factor `w e`, integers of absolute value at most `H`.
Requiring an integer combination `∑ a_j G_j` to vanish to order `α` at the origin imposes one
integer linear equation on `a` per such monomial. If there are fewer monomials, `N`, than
unknowns, `K = card ι`, Siegel's lemma for integer matrices
(`Int.Matrix.exists_ne_zero_int_vec_norm_le`) provides a nonzero solution `a` with
`|a_j| ≤ (K · max 1 H) ^ (N / (K - N))` (`MvPowerSeries.exists_ne_zero_le_order_sum_zsmul`).

This is the construction of auxiliary functions in transcendence proofs that vanish to high order
at a point, as in the arithmetic algebraicity theorem of Calegari, Dimitrov and Tang. There the
`G_j` are separate-variable products of power series whose denominators grow at most
geometrically, `w e = M ^ (degree e)` clears these denominators, and for `α ≥ 1` the number of
monomials of degree `< α` in `d` variables is `(α - 1 + d).choose d`
(`Finsupp.card_degree_le_eq_choose`).
The statement is non-asymptotic: the auxiliary parameters are chosen afterwards.

## Main results

* `MvPowerSeries.exists_ne_zero_le_order_sum_zsmul`: a nonzero integer combination of the `G_j`
  of order at least `α`, with Siegel's bound on its coefficients.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), proof of Lemma 2.1.2, pp. 637–638.
-/

public section

namespace MvPowerSeries

variable {σ ι K : Type*} [Finite σ] [Fintype ι] [CommRing K] [NoZeroDivisors K]

/-- **Siegel's lemma for vanishing at the origin.** Let `G : ι → MvPowerSeries σ K` and let
`N` be the number of monomials of total degree `< α`. Suppose that for each such monomial `e`
there is a nonzero `w e` such that every `w e * coeff e (G i)` is an integer of absolute value at
most `H`. If `N < card ι`, some nonzero `a : ι → ℤ` makes `∑ i, a i • G i` vanish to order at
least `α`, with `|a i| ≤ (card ι * max 1 H) ^ (N / (card ι - N))` for every `i`. -/
theorem exists_ne_zero_le_order_sum_zsmul (G : ι → MvPowerSeries σ K) {α : ℕ}
    {w : (σ →₀ ℕ) → K} (hw : ∀ e : σ →₀ ℕ, e.degree < α → w e ≠ 0) {H : ℝ}
    (hG : ∀ i (e : σ →₀ ℕ), e.degree < α → ∃ n : ℤ, |(n : ℝ)| ≤ H ∧ w e * coeff e (G i) = n)
    (hcard : Nat.card {e : σ →₀ ℕ // e.degree < α} < Fintype.card ι) :
    ∃ a : ι → ℤ, a ≠ 0 ∧ (α : ℕ∞) ≤ (∑ i, a i • G i).order ∧
      ∀ i, |(a i : ℝ)| ≤ (Fintype.card ι * max 1 H) ^
        ((Nat.card {e : σ →₀ ℕ // e.degree < α} : ℝ) /
          (Fintype.card ι - Nat.card {e : σ →₀ ℕ // e.degree < α})) := by
  classical
  set R := {e : σ →₀ ℕ // e.degree < α}
  have : Finite R := Finsupp.finite_of_degree_lt α
  have : Fintype R := Fintype.ofFinite R
  rw [Nat.card_eq_fintype_card] at hcard ⊢
  have hexp : 0 ≤ (Fintype.card R : ℝ) / (Fintype.card ι - Fintype.card R) :=
    div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hcard.le))
  -- the integer matrix of the linear conditions, one row per monomial of degree `< α`
  choose c hcH hc using hG
  let A : Matrix R ι ℤ := Matrix.of fun e i ↦ c i e.val e.property
  obtain ⟨a, ha, hAa, hnorm⟩ : ∃ a : ι → ℤ, a ≠ 0 ∧ A.mulVec a = 0 ∧
      ∀ i, |(a i : ℝ)| ≤ (Fintype.card ι * max 1 H) ^
        ((Fintype.card R : ℝ) / (Fintype.card ι - Fintype.card R)) := by
    rcases (Fintype.card R).eq_zero_or_pos with hR | hR
    · -- no conditions: any coordinate vector works
      have : Nonempty ι := Fintype.card_pos_iff.mp (hR ▸ hcard)
      have : IsEmpty R := Fintype.card_eq_zero_iff.mp hR
      refine ⟨Pi.single (Classical.arbitrary ι) 1, by simp, Subsingleton.elim _ _, fun i ↦ ?_⟩
      rw [hR, Nat.cast_zero, zero_div, Real.rpow_zero]
      rcases eq_or_ne i (Classical.arbitrary ι) with rfl | hi <;> simp [*]
    · let := Matrix.seminormedAddCommGroup (m := R) (n := ι) (α := ℤ)
      obtain ⟨a, ha, hAa, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hcard hR
      refine ⟨a, ha, hAa, fun i ↦ ?_⟩
      have hA : ‖A‖ ≤ max 1 H := (Matrix.norm_le_iff (by positivity)).mpr fun e j ↦ by
        simpa [A, Int.norm_eq_abs] using (hcH j e.val e.property).trans (le_max_right 1 H)
      calc |(a i : ℝ)| = ‖a i‖ := (Int.norm_eq_abs _).symm
        _ ≤ ‖a‖ := norm_le_pi_norm a i
        _ ≤ _ := hnorm
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
            (max_le (le_max_left 1 H) hA) (Nat.cast_nonneg _)) hexp
  refine ⟨a, ha, nat_le_order fun e he ↦ ?_, hnorm⟩
  -- the `e`-th condition says that `w e` times the `e`-th coefficient vanishes
  have hrow : ∑ i, c i e he * a i = 0 := congrFun hAa ⟨e, he⟩
  have : w e * coeff e (∑ i, a i • G i) = 0 := by
    rw [map_sum, Finset.mul_sum]
    simp_rw [map_zsmul, mul_smul_comm, hc _ _ he, zsmul_eq_mul]
    have := congrArg (Int.cast : ℤ → K) hrow
    push_cast at this
    simpa [mul_comm] using this
  exact (mul_eq_zero.mp this).resolve_left (hw e he)

end MvPowerSeries
