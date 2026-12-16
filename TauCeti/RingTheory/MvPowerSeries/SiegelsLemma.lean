/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.SiegelsLemma
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Order
public import TauCeti.RingTheory.PowerSeries.ScaledIntegral
import TauCeti.RingTheory.MvPowerSeries.Equiv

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

For the products `G_j = ∏_s f_{i_s}(X_s) q(X_s)^{k_s}`, indexed by `j = (i, k) : σ → ι × Fin D`,
of series `q` and `f_i` in the integral lattice at scale `M` whose products `f_i q^k` satisfy
Cauchy bounds `B P^k / r^n` with `r ≤ M`, `1 ≤ P` and `1 ≤ B`, the factor `w e = M ^ (degree e)`
makes the coefficients of degree `< α` integers of absolute value at most
`(M / r)^α P^{dD} B^d`, where `d = card σ`
(`TauCeti.exists_ne_zero_le_order_sum_zsmul_prod_toMvPowerSeries`). Finally, if the composites of
the factors with a series `χ` without constant term are integral, so is the pullback of any integer
combination of such products along `χ(X_1), …, χ(X_d)`
(`MvPowerSeries.coeff_subst_sum_zsmul_prod_mem_range`).

## Main results

* `MvPowerSeries.exists_ne_zero_le_order_sum_zsmul`: a nonzero integer combination of the `G_j`
  of order at least `α`, with Siegel's bound on its coefficients.
* `TauCeti.exists_ne_zero_le_order_sum_zsmul_prod_toMvPowerSeries`: the auxiliary function for
  series in a common integral lattice with geometric coefficient bounds.
* `MvPowerSeries.coeff_subst_sum_zsmul_prod_mem_range`: integer combinations of separate-variable
  products of series with integral composites have integral pullbacks.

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

namespace TauCeti

open PowerSeries

variable {ι : Type*} [Fintype ι]

/-- A coefficient of a series in the integral lattice at scale `M`, scaled by `Mⁿ`, is an integer
`z`, and a Cauchy bound `|aₙ| ≤ C / rⁿ` becomes `|z| ≤ (M / r)ⁿ C`. -/
private theorem exists_int_eq_pow_mul_coeff_abs_le {g : ℚ⟦X⟧} {M : ℕ}
    (hg : g ∈ scaledIntegralSeries ℤ (M : ℚ)) {r C : ℝ} (n : ℕ)
    (hgC : |((coeff n g : ℚ) : ℝ)| ≤ C / r ^ n) :
    ∃ z : ℤ, (z : ℚ) = (M : ℚ) ^ n * coeff n g ∧ |(z : ℝ)| ≤ (M / r) ^ n * C := by
  obtain ⟨z, hz⟩ := mem_scaledIntegralSeries_int_iff.mp hg n
  refine ⟨z, hz, ?_⟩
  have hzR : (z : ℝ) = (M : ℝ) ^ n * ((coeff n g : ℚ) : ℝ) := by exact_mod_cast hz
  rw [hzR, abs_mul, abs_of_nonneg (by positivity), div_pow]
  calc _ ≤ (M : ℝ) ^ n * (C / r ^ n) := by gcongr
    _ = _ := by ring

/-- **Auxiliary function for series in a common integral lattice.** Let `q` and the `f i` lie in
the integral lattice at scale `M`, and let every coefficient of every `f i * q ^ k` satisfy
`|aₙ| ≤ B Pᵏ / rⁿ` with `0 < r ≤ M`, `1 ≤ P` and `1 ≤ B`. Let `N` be the number of monomials of
degree `< α` in the variables `σ`, and suppose `N < (m D) ^ d`, where `m = card ι` and
`d = card σ`. Then some nonzero `a : (σ → ι × Fin D) → ℤ` makes
`∑ j, a j • ∏ s, f_{(j s).1}(X_s) q(X_s)^{(j s).2}` vanish to order at least `α`, with
`|a j| ≤ ((m D) ^ d (M / r) ^ α P ^ (d D) B ^ d) ^ (N / ((m D) ^ d - N))`. -/
theorem exists_ne_zero_le_order_sum_zsmul_prod_toMvPowerSeries {σ : Type*} [Fintype σ]
    [DecidableEq σ]
    {q : ℚ⟦X⟧} {f : ι → ℚ⟦X⟧} {M : ℕ} (hM : 0 < M) (hq : q ∈ scaledIntegralSeries ℤ (M : ℚ))
    (hf : ∀ i, f i ∈ scaledIntegralSeries ℤ (M : ℚ)) {r P B : ℝ} (hr : 0 < r) (hrM : r ≤ M)
    (hP : 1 ≤ P) (hB : 1 ≤ B)
    (hcoeff : ∀ i k n, |((coeff n (f i * q ^ k) : ℚ) : ℝ)| ≤ B * P ^ k / r ^ n) {D α : ℕ}
    (hcard : Nat.card {e : σ →₀ ℕ // e.degree < α} < (Fintype.card ι * D) ^ Fintype.card σ) :
    ∃ a : (σ → ι × Fin D) → ℤ, a ≠ 0 ∧
      (α : ℕ∞) ≤ (∑ j : σ → ι × Fin D, a j • ∏ s, (f (j s).1).toMvPowerSeries s *
        q.toMvPowerSeries s ^ ((j s).2 : ℕ)).order ∧
      ∀ j, |(a j : ℝ)| ≤ ((Fintype.card ι * D) ^ Fintype.card σ *
        ((M / r) ^ α * P ^ (Fintype.card σ * D) * B ^ Fintype.card σ)) ^
          ((Nat.card {e : σ →₀ ℕ // e.degree < α} : ℝ) /
            ((Fintype.card ι * D) ^ Fintype.card σ - Nat.card {e : σ →₀ ℕ // e.degree < α})) := by
  classical
  have hMr : 1 ≤ (M : ℝ) / r := (one_le_div hr).mpr hrM
  set H : ℝ := (M / r) ^ α * P ^ (Fintype.card σ * D) * B ^ Fintype.card σ
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hMr) (one_le_pow₀ hP)) (one_le_pow₀ hB)
  have hcard' : Fintype.card (σ → ι × Fin D) = (Fintype.card ι * D) ^ Fintype.card σ := by
    simp
  -- each scaled coefficient of a product is a product of integers, one for each variable
  have hG (j : σ → ι × Fin D) (e : σ →₀ ℕ) (he : e.degree < α) : ∃ n : ℤ, |(n : ℝ)| ≤ H ∧
      (M : ℚ) ^ e.degree * MvPowerSeries.coeff e (∏ s, (f (j s).1).toMvPowerSeries s *
        q.toMvPowerSeries s ^ ((j s).2 : ℕ)) = n := by
    have hg (s : σ) : f (j s).1 * q ^ ((j s).2 : ℕ) ∈ scaledIntegralSeries ℤ (M : ℚ) :=
      mul_mem (hf _) (pow_mem hq _)
    choose z hz hzle using fun s ↦ exists_int_eq_pow_mul_coeff_abs_le (hg s) (e s) (hcoeff _ _ _)
    refine ⟨∏ s, z s, ?_, ?_⟩
    · push_cast
      rw [Finset.abs_prod]
      calc ∏ s, |(z s : ℝ)| ≤ ∏ s, (M / r : ℝ) ^ e s * (B * P ^ D) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ (hzle s).trans <| by
              gcongr
              exact (j s).2.isLt.le
        _ = (M / r : ℝ) ^ e.degree * (B * P ^ D) ^ Fintype.card σ := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
              Finset.card_univ, Finsupp.degree_eq_sum]
        _ ≤ (M / r : ℝ) ^ α * (B * P ^ D) ^ Fintype.card σ := by
            gcongr
        _ = H := by ring
    · simp_rw [← map_pow, ← map_mul, PowerSeries.coeff_prod_toMvPowerSeries,
        Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← hz]
      exact (Int.cast_prod _ _).symm
  obtain ⟨a, ha, hord, hbound⟩ := MvPowerSeries.exists_ne_zero_le_order_sum_zsmul _
    (fun e _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr hM.ne')) hG (hcard'.symm ▸ hcard)
  refine ⟨a, ha, hord, fun j ↦ ?_⟩
  rw [max_eq_right hH, hcard'] at hbound
  exact_mod_cast hbound j

end TauCeti

namespace MvPowerSeries

open scoped PowerSeries

/-- An integer combination of separate-variable products of series `g j s` whose composites with
`χ` are integral has an integral pullback `F(χ(X_1), χ(X_2), …)`. -/
theorem coeff_subst_sum_zsmul_prod_mem_range {σ J : Type*} [Fintype σ] [Fintype J]
    {χ : ℚ⟦X⟧} (hχ : PowerSeries.constantCoeff χ = 0) {g : J → σ → ℚ⟦X⟧}
    (hg : ∀ j s, TauCeti.IntegralSeries ℤ ((g j s).subst χ)) (a : J → ℤ) (e : σ →₀ ℕ) :
    coeff e ((∑ j, a j • ∏ s, (g j s).toMvPowerSeries s).subst
      fun s ↦ χ.toMvPowerSeries s) ∈ (algebraMap ℤ ℚ).range := by
  have hS : ((∑ j, a j • ∏ s, (g j s).toMvPowerSeries s).subst
      fun s ↦ χ.toMvPowerSeries s) ∈ (map (algebraMap ℤ ℚ)).range := by
    rw [← coe_substAlgHom (HasSubst.toMvPowerSeries hχ)]
    simp only [map_sum, map_zsmul, map_prod, coe_substAlgHom
      (HasSubst.toMvPowerSeries hχ), PowerSeries.subst_toMvPowerSeries_toMvPowerSeries hχ]
    refine sum_mem fun j _ ↦ zsmul_mem (prod_mem fun s _ ↦ ?_) _
    obtain ⟨h, hh⟩ := TauCeti.integralSeries_iff_mem_range_map.mp (hg j s)
    exact ⟨h.toMvPowerSeries s, by rw [PowerSeries.map_toMvPowerSeries, hh]⟩
  obtain ⟨G, hG⟩ := hS
  exact ⟨coeff e G, by rw [← hG, coeff_map]⟩

end MvPowerSeries
