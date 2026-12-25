/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecificLimits.ProductMajorant
public import TauCeti.RingTheory.PowerSeries.Entire.Basic

/-!
# Majorants of entire power series

This file supplies the two majorants that control Coleman's spectral transform
`D(B, F)` of an entire series `F` with `F(0) = 1` along an entire series `B` with `B(0) = 0`.

**Newton majorants.** A power series `F = ∑ aⱼ Tʲ` over a normed ring with `‖a₀‖ ≤ 1` is entire
exactly when its coefficients are dominated by the partial products of a positive antitone null
sequence `ρ`:

`‖aⱼ‖ ≤ ∏ i < j, ρᵢ` (`PowerSeries.isEntire_iff_exists_newtonMajorant`).

One direction holds since `‖aⱼ‖ |r| ^ j ≤ ∏ i < j, |ρᵢ| |r|` and the factors `|ρᵢ| |r|` tend to
zero (`PowerSeries.isEntire_of_norm_coeff_le_prod`). For the other, the `j`-th roots
`‖aⱼ‖ ^ (1 / j)` of the coefficients of an entire series tend to zero
(`PowerSeries.IsEntire.tendsto_norm_coeff_rpow_inv_natCast`), and `ρᵢ` is the supremum of the
roots of index greater than `i`, plus `2⁻ⁱ` to make it positive. In terms of `v = -log ‖·‖`, with
the convention `v(0) = +∞`, the bound says that the points `(j, v(aⱼ))` lie above the convex
polygon with slopes `-log ρᵢ`, whence the name; no valuation is needed here.

**Coleman majorants.** For a power series `B = ∑ bₘ Tᵐ` and a radius `r`, the Coleman majorant
is the supremum of the weighted coefficients of positive degree,

`β_B(r) = sup_{m ≥ 1} ‖bₘ‖ rᵐ` (`PowerSeries.colemanMajorant`),

that is, the Gauss norm of `B - B(0)` at radius `r` (`PowerSeries.colemanMajorant_eq_gaussNorm`).

If the weighted coefficients `‖bₘ‖ rᵐ` with `m ≥ 1` are bounded above, for instance if `B` is
restricted at the radius `r` (`PowerSeries.IsRestricted.bddAbove_range_norm_coeff_succ_mul_pow`),
each of them is at most `β_B(r)` (`PowerSeries.norm_coeff_succ_mul_pow_le_colemanMajorant`). If they
are bounded above at a radius `s`, then `β_B` is monotone on `[0, s]` and, since the constant term
is omitted, `β_B(r) ≤ (|r| / s) β_B(s)` for `|r| ≤ s`
(`PowerSeries.colemanMajorant_le_div_mul`).

For every power series `B`, `β_B(r)` tends to zero with `r` (`PowerSeries.tendsto_colemanMajorant`):
on each side of `0`, either the weighted coefficients are bounded at some nonzero radius, and a
linear bound holds near `0`, or they are unbounded at every nonzero radius, and `β_B` takes the junk
value `0` there. Composed with a Newton majorant `ρ` of `F`, the products `∏ i < k, β_B(ρᵢ)`
therefore again form the coefficient bounds of an entire series. In Coleman's construction, `B` is
entire, so these products bound the coefficients of the spectral transform `D(B, F)`, which is
therefore entire.

## Main definitions

* `PowerSeries.colemanMajorant`: `β_B(r) = sup_{m ≥ 1} ‖bₘ‖ rᵐ`.

## Main results

* `PowerSeries.IsEntire.tendsto_norm_coeff_rpow_inv_natCast`: the `n`-th roots of the coefficient
  norms of an entire series tend to zero.
* `PowerSeries.IsEntire.exists_newtonMajorant` and `PowerSeries.isEntire_of_norm_coeff_le_prod`:
  the two directions of `PowerSeries.isEntire_iff_exists_newtonMajorant`.
* `PowerSeries.IsEntire.exists_newtonMajorant_mul`: a Newton majorant dominating the
  convolution of the coefficient norms of two entire series.
* `PowerSeries.norm_coeff_succ_mul_pow_le_colemanMajorant` and
  `PowerSeries.colemanMajorant_le`: `β_B(r)` is the least upper bound of the weighted
  coefficients of positive degree.
* `PowerSeries.monotoneOn_colemanMajorant`, `PowerSeries.colemanMajorant_mul_right_le` and
  `PowerSeries.colemanMajorant_le_div_mul`: monotonicity, scaling of the radius by a factor in
  `[0, 1]`, and the linear bound near `0`.
* `PowerSeries.tendsto_colemanMajorant`: `β_B(ρᵢ) → 0` whenever `ρᵢ → 0`.
* `PowerSeries.norm_coeff_trunc_le_prod` and
  `PowerSeries.norm_coeff_trunc_succ_mul_pow_le_colemanMajorant`: truncations of `F` and `B`
  obey the same Newton and Coleman majorants.
* `PowerSeries.tendsto_colemanMajorant_sub_trunc`: the majorants `β_(B - trunc L B)(r)` of the
  tails of a series restricted at `r` tend to zero as `L → ∞`.

## References

* R. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. 127 (1997),
  417–479, Appendix A.
-/

public section

namespace PowerSeries

open Filter Finset Set
open scoped Topology

variable {R : Type*} [NormedRing R] {F B : R⟦X⟧}

section NewtonMajorant

/-- **Cauchy–Hadamard for entire series.** The `n`-th roots `‖aₙ‖ ^ (1 / n)` of the coefficient
norms of an entire series tend to zero. -/
theorem IsEntire.tendsto_norm_coeff_rpow_inv_natCast (hF : F.IsEntire) :
    Tendsto (fun n : ℕ ↦ ‖coeff n F‖ ^ (n⁻¹ : ℝ)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall fun n ↦
    hb.trans_le (Real.rpow_nonneg (norm_nonneg _) _), fun ε hε ↦ ?_⟩
  have hδ : 0 < ε / 2 := half_pos hε
  -- at the radius `(ε / 2)⁻¹` the weighted coefficients are eventually below `1`
  have hlim := (isRestricted_iff' _ _).1 (hF.isRestricted (ε / 2)⁻¹)
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos), eventually_ne_atTop 0] with n hn hn0
  have hle : ‖coeff n F‖ ≤ (ε / 2) ^ n := by
    rw [inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)] at hn
    exact hn.le
  calc ‖coeff n F‖ ^ (n⁻¹ : ℝ) ≤ ((ε / 2) ^ n) ^ (n⁻¹ : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) hle (by positivity)
    _ = ε / 2 := Real.pow_rpow_inv_natCast hδ.le hn0
    _ < ε := half_lt_self hε

/-- **Newton majorants of entire series.** The coefficients of an entire series `∑ aⱼ Tʲ` with
`‖a₀‖ ≤ 1`, for instance with `a₀ = 1`, are dominated by the partial products of a positive
antitone sequence tending to zero: `‖aⱼ‖ ≤ ∏ i < j, ρᵢ`. -/
theorem IsEntire.exists_newtonMajorant (hF : F.IsEntire) (hF0 : ‖coeff 0 F‖ ≤ 1) :
    ∃ ρ : ℕ → ℝ, (∀ i, 0 < ρ i) ∧ Antitone ρ ∧ Tendsto ρ atTop (𝓝 0) ∧
      ∀ j, ‖coeff j F‖ ≤ ∏ i ∈ range j, ρ i := by
  set x : ℕ → ℝ := fun n ↦ ‖coeff n F‖ ^ (n⁻¹ : ℝ) with hx_def
  have hx0 (n : ℕ) : 0 ≤ x n := Real.rpow_nonneg (norm_nonneg _) _
  have hx : Tendsto x atTop (𝓝 0) := hF.tendsto_norm_coeff_rpow_inv_natCast
  -- `s i` is the supremum of the roots of index greater than `i`
  set s : ℕ → ℝ := fun i ↦ ⨆ j : ℕ, x (i + j + 1)
  have hbdd (i : ℕ) : BddAbove (Set.range fun j ↦ x (i + j + 1)) :=
    hx.bddAbove_range.mono (Set.range_subset_iff.2 fun j ↦ Set.mem_range_self (i + j + 1))
  have hs0 (i : ℕ) : 0 ≤ s i := Real.iSup_nonneg fun j ↦ hx0 _
  have hxs {i j : ℕ} (hij : i < j) : x j ≤ s i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    exact le_ciSup (hbdd i) k
  have hs_anti : Antitone s := antitone_nat_of_succ_le fun i ↦
    ciSup_le fun j ↦ hxs (by omega)
  have hs : Tendsto s atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall fun i ↦ hb.trans_le (hs0 i),
      fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually (ge_mem_nhds (half_pos hε)))
    filter_upwards [eventually_ge_atTop N] with i hi
    exact (ciSup_le fun j ↦ hN _ (by omega)).trans_lt (half_lt_self hε)
  have hq0 : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  have hq1 : (2⁻¹ : ℝ) < 1 := by norm_num
  refine ⟨fun i ↦ s i + 2⁻¹ ^ i, fun i ↦ by have := hs0 i; positivity,
    hs_anti.add fun i j hij ↦ pow_le_pow_of_le_one hq0 hq1.le hij,
    by simpa using hs.add (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1), fun j ↦ ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using hF0
  calc ‖coeff j F‖ = ∏ _i ∈ range j, x j := by
        rw [prod_const, card_range, hx_def, Real.rpow_inv_natCast_pow (norm_nonneg _) hj]
    _ ≤ ∏ i ∈ range j, (s i + 2⁻¹ ^ i) :=
        prod_le_prod₀ (fun _ _ ↦ hx0 j) fun i hi ↦
          (hxs (mem_range.1 hi)).trans (le_add_of_nonneg_right (by positivity))

/-- A power series whose coefficients are dominated by the partial products of a sequence tending
to zero, `‖aⱼ‖ ≤ ∏ i < j, σᵢ`, is entire. -/
theorem isEntire_of_norm_coeff_le_prod {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0))
    (hF : ∀ j, ‖coeff j F‖ ≤ ∏ i ∈ range j, σ i) : F.IsEntire := by
  refine isEntire_iff.2 fun r ↦ ?_
  rw [← isRestricted_abs_iff, isRestricted_iff']
  have habs : Tendsto (fun i ↦ |σ i|) cofinite (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hσ.abs
  have h := TauCeti.tendsto_mul_pow_of_forall_prod_le habs
    (x := fun n ↦ ∏ i ∈ range n, |σ i|) (fun n ↦ prod_nonneg fun i _ ↦ abs_nonneg _)
    (fun n c _ hc ↦ hc (range n) (card_range n)) r
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) h
  gcongr
  exact (hF n).trans ((le_abs_self _).trans (abs_prod _ _).le)

/-- **Newton majorants characterise entire series.** A power series `∑ aⱼ Tʲ` with `‖a₀‖ ≤ 1` is
entire exactly when `‖aⱼ‖ ≤ ∏ i < j, ρᵢ` for a positive antitone sequence `ρ` tending to zero. -/
theorem isEntire_iff_exists_newtonMajorant (hF0 : ‖coeff 0 F‖ ≤ 1) :
    F.IsEntire ↔ ∃ ρ : ℕ → ℝ, (∀ i, 0 < ρ i) ∧ Antitone ρ ∧ Tendsto ρ atTop (𝓝 0) ∧
      ∀ j, ‖coeff j F‖ ≤ ∏ i ∈ range j, ρ i :=
  ⟨fun hF ↦ hF.exists_newtonMajorant hF0,
    fun ⟨_, _, _, hρ, hF⟩ ↦ isEntire_of_norm_coeff_le_prod hρ hF⟩

/-- **Newton majorants of products.** For entire series `F = ∑ aⱼ Tʲ` and `G = ∑ bⱼ Tʲ` with
`‖a₀‖ ≤ 1` and `‖b₀‖ ≤ 1`, one positive antitone sequence `ρ` tending to zero dominates the
convolution of their coefficient norms: `∑ i + l = j, ‖aᵢ‖ ‖bₗ‖ ≤ ∏ i < j, ρᵢ`. It is therefore
a Newton majorant of `F * G` and of every product of truncations of `F` and `G`. -/
theorem IsEntire.exists_newtonMajorant_mul {G : R⟦X⟧} (hF : F.IsEntire) (hG : G.IsEntire)
    (hF0 : ‖coeff 0 F‖ ≤ 1) (hG0 : ‖coeff 0 G‖ ≤ 1) :
    ∃ ρ : ℕ → ℝ, (∀ i, 0 < ρ i) ∧ Antitone ρ ∧ Tendsto ρ atTop (𝓝 0) ∧
      ∀ j, ∑ x ∈ antidiagonal j, ‖coeff x.1 F‖ * ‖coeff x.2 G‖ ≤ ∏ i ∈ range j, ρ i := by
  -- the real series of coefficient norms of an entire series is entire
  have hnorm {H : R⟦X⟧} (hH : H.IsEntire) : (mk fun n ↦ ‖coeff n H‖ : ℝ⟦X⟧).IsEntire :=
    isEntire_iff.2 fun r ↦ by simpa [isRestricted_iff'] using hH.isRestricted r
  obtain ⟨ρ, hρ₀, hρ, hlim, hρFG⟩ := ((hnorm hF).mul (hnorm hG)).exists_newtonMajorant (by
    simpa [coeff_mul] using mul_le_mul hF0 hG0 (norm_nonneg _) zero_le_one)
  refine ⟨ρ, hρ₀, hρ, hlim, fun j ↦ ?_⟩
  have hsum : 0 ≤ ∑ x ∈ antidiagonal j, ‖coeff x.1 F‖ * ‖coeff x.2 G‖ :=
    sum_nonneg fun x _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  simpa [coeff_mul, abs_of_nonneg hsum] using hρFG j

/-- Truncation preserves a Newton majorant: `‖coeff j (trunc b F)‖ ≤ ∏ i < j, ρ i` whenever
`‖coeff j F‖ ≤ ∏ i < j, ρ i` for all `j`. -/
theorem norm_coeff_trunc_le_prod {ρ : ℕ → ℝ}
    (hF : ∀ j, ‖coeff j F‖ ≤ ∏ i ∈ range j, ρ i) (b j : ℕ) :
    ‖(trunc b F).coeff j‖ ≤ ∏ i ∈ range j, ρ i := by
  rw [coeff_trunc]
  split_ifs
  · exact hF j
  · simpa using (norm_nonneg _).trans (hF j)

end NewtonMajorant

section ColemanMajorant

/-- The **Coleman majorant** `β_B(r) = sup_{m ≥ 1} ‖bₘ‖ rᵐ` of a power series `B = ∑ bₘ Tᵐ` at the
radius `r`. It is the Gauss norm of `B - B(0)`
(`PowerSeries.colemanMajorant_eq_gaussNorm`). It is a genuine supremum whenever the weighted
coefficients `‖bₘ‖ rᵐ` are bounded above, for instance when `B` is restricted at the radius `r`
(`PowerSeries.IsRestricted.bddAbove_range_norm_coeff_succ_mul_pow`); only for an unbounded family
does it take the junk value `0` of an unbounded real supremum. -/
noncomputable def colemanMajorant (B : R⟦X⟧) (r : ℝ) : ℝ :=
  ⨆ m : ℕ, ‖coeff (m + 1) B‖ * r ^ (m + 1)

/-- The defining supremum of the Coleman majorant. -/
theorem colemanMajorant_def (B : R⟦X⟧) (r : ℝ) :
    colemanMajorant B r = ⨆ m : ℕ, ‖coeff (m + 1) B‖ * r ^ (m + 1) :=
  (rfl)

/-- The Coleman majorant at the radius `0` vanishes. -/
@[simp]
theorem colemanMajorant_zero_right (B : R⟦X⟧) : colemanMajorant B 0 = 0 := by
  simp [colemanMajorant_def]

/-- The Coleman majorant is nonnegative at every radius, including negative ones. -/
@[simp]
theorem colemanMajorant_nonneg (B : R⟦X⟧) (r : ℝ) : 0 ≤ colemanMajorant B r :=
  -- the weighted coefficient of degree two is nonnegative
  Real.iSup_nonneg' ⟨1, mul_nonneg (norm_nonneg _) (by simpa using sq_nonneg r)⟩

/-- The Coleman majorant of `B` is the Gauss norm of `B - B(0)`. -/
theorem colemanMajorant_eq_gaussNorm (r : ℝ) :
    colemanMajorant B r = (B - C (coeff 0 B)).gaussNorm norm r := by
  have hnonneg := colemanMajorant_nonneg B r
  rw [colemanMajorant_def] at hnonneg
  rw [gaussNorm_eq, colemanMajorant_def]
  set f : ℕ → ℝ := fun i ↦ ‖coeff i (B - C (coeff 0 B))‖ * r ^ i
  have hf0 : f 0 = 0 := by simp [f]
  have hf : (fun m ↦ ‖coeff (m + 1) B‖ * r ^ (m + 1)) = fun m ↦ f (m + 1) :=
    funext fun m ↦ by simp [f, coeff_C]
  rw [hf] at hnonneg ⊢
  by_cases hb : BddAbove (range f)
  · refine le_antisymm (ciSup_le fun m ↦ le_ciSup hb _) (ciSup_le fun i ↦ ?_)
    cases i with
    | zero => exact hf0.le.trans hnonneg
    | succ m =>
      exact le_ciSup (f := fun m ↦ f (m + 1))
        (hb.mono (range_subset_iff.2 fun m ↦ mem_range_self _)) m
  · -- both suprema take the junk value `0`
    have hb' : ¬BddAbove (range fun m ↦ f (m + 1)) := fun ⟨M, hM⟩ ↦ hb ⟨max M 0, by
      rintro _ ⟨i, rfl⟩
      cases i with
      | zero => exact hf0.le.trans (le_max_right _ _)
      | succ m => exact (hM ⟨m, rfl⟩).trans (le_max_left _ _)⟩
    rw [Real.iSup_of_not_bddAbove hb, Real.iSup_of_not_bddAbove hb']

/-- The Coleman majorant is at most any bound for the weighted coefficients of positive degree. -/
theorem colemanMajorant_le {r c : ℝ} (h : ∀ m, ‖coeff (m + 1) B‖ * r ^ (m + 1) ≤ c) :
    colemanMajorant B r ≤ c :=
  ciSup_le h

/-- **The Coleman majorant bounds the coefficients.** If the weighted coefficients
`‖bₘ‖ rᵐ` of positive degree are bounded above, each of them is at most `β_B(r)`. -/
theorem norm_coeff_succ_mul_pow_le_colemanMajorant {r : ℝ}
    (hB : BddAbove (range fun m ↦ ‖coeff (m + 1) B‖ * r ^ (m + 1))) (m : ℕ) :
    ‖coeff (m + 1) B‖ * r ^ (m + 1) ≤ colemanMajorant B r :=
  le_ciSup hB m

/-- If the weighted coefficients of `B` of positive degree are bounded above at the radius `s`, the
Coleman majorant of `B` at a radius `r` with `|r| ≤ s` is at most the one at `s`. -/
theorem colemanMajorant_le_colemanMajorant {r s : ℝ}
    (hB : BddAbove (range fun m ↦ ‖coeff (m + 1) B‖ * s ^ (m + 1))) (hrs : |r| ≤ s) :
    colemanMajorant B r ≤ colemanMajorant B s :=
  colemanMajorant_le fun m ↦ (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((abs_pow r _).trans_le (pow_le_pow_left₀ (abs_nonneg r) hrs _)))
    (norm_nonneg _)).trans (norm_coeff_succ_mul_pow_le_colemanMajorant hB m)

/-- The Coleman majorant of an entire series is monotone on the nonnegative radii. -/
theorem monotoneOn_colemanMajorant (hB : B.IsEntire) : MonotoneOn (colemanMajorant B) (Ici 0) :=
  fun _ hr _ _ hrs ↦ colemanMajorant_le_colemanMajorant
    (hB.isRestricted _).bddAbove_range_norm_coeff_succ_mul_pow ((abs_of_nonneg hr).trans_le hrs)

/-- **Scaling the radius.** If the weighted coefficients of `B` of positive degree are bounded above
at the radius `s`, of any sign, then `β_B(q s) ≤ q β_B(s)` for `0 ≤ q ≤ 1`, since the constant term
is omitted. -/
theorem colemanMajorant_mul_right_le {q s : ℝ}
    (hB : BddAbove (range fun m ↦ ‖coeff (m + 1) B‖ * s ^ (m + 1))) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    colemanMajorant B (q * s) ≤ q * colemanMajorant B s := by
  refine colemanMajorant_le fun m ↦ ?_
  calc ‖coeff (m + 1) B‖ * (q * s) ^ (m + 1)
      = q ^ (m + 1) * (‖coeff (m + 1) B‖ * s ^ (m + 1)) := by ring
    _ ≤ q ^ (m + 1) * colemanMajorant B s :=
        mul_le_mul_of_nonneg_left (norm_coeff_succ_mul_pow_le_colemanMajorant hB m)
          (pow_nonneg hq₀ _)
    _ ≤ q * colemanMajorant B s :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one hq₀ hq₁ m.succ_ne_zero)
          (colemanMajorant_nonneg B s)

/-- **Linear bound near zero.** Since the constant term is omitted, `β_B(r) ≤ (|r| / s) β_B(s)`
for `|r| ≤ s` when the weighted coefficients of `B` of positive degree are bounded above at the
radius `s`. -/
theorem colemanMajorant_le_div_mul {r s : ℝ}
    (hB : BddAbove (range fun m ↦ ‖coeff (m + 1) B‖ * s ^ (m + 1))) (hrs : |r| ≤ s) :
    colemanMajorant B r ≤ |r| / s * colemanMajorant B s := by
  obtain rfl | hs := ((abs_nonneg r).trans hrs).eq_or_lt
  · simp [abs_nonpos_iff.1 hrs]
  have hBr : BddAbove (range fun m ↦ ‖coeff (m + 1) B‖ * |r| ^ (m + 1)) :=
    hB.range_mono _ fun m ↦ by gcongr
  calc colemanMajorant B r ≤ colemanMajorant B |r| := colemanMajorant_le_colemanMajorant hBr le_rfl
    _ = colemanMajorant B (|r| / s * s) := by rw [div_mul_cancel₀ _ hs.ne']
    _ ≤ |r| / s * colemanMajorant B s := colemanMajorant_mul_right_le hB
        (div_nonneg (abs_nonneg r) hs.le) ((div_le_one hs).2 hrs)

/-- **Decay of the Coleman majorant.** The majorants `β_B(ρᵢ)` tend to zero along every family of
radii `ρᵢ` tending to zero, for every power series `B`: where the weighted coefficients of `B` are
not bounded above, `β_B` takes the junk value `0`. -/
theorem tendsto_colemanMajorant {ι : Type*} {l : Filter ι} {ρ : ι → ℝ} (B : R⟦X⟧)
    (hρ : Tendsto ρ l (𝓝 0)) : Tendsto (fun i ↦ colemanMajorant B (ρ i)) l (𝓝 0) := by
  -- along each ray, `β_B` is linearly bounded near `0`
  have key (s : ℝ) : ∃ c δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → t ≤ δ → colemanMajorant B (t * s) ≤ t * c := by
    by_cases h : ∃ δ, 0 < δ ∧ BddAbove (range fun m ↦ ‖coeff (m + 1) B‖ * (δ * s) ^ (m + 1))
    · obtain ⟨δ, hδ, hb⟩ := h
      refine ⟨colemanMajorant B (δ * s) / δ, δ, hδ, fun t ht htδ ↦ ?_⟩
      calc colemanMajorant B (t * s) = colemanMajorant B (t / δ * (δ * s)) := by
            rw [← mul_assoc, div_mul_cancel₀ _ hδ.ne']
        _ ≤ t / δ * colemanMajorant B (δ * s) :=
            colemanMajorant_mul_right_le hb (div_nonneg ht hδ.le) ((div_le_one hδ).2 htδ)
        _ = t * (colemanMajorant B (δ * s) / δ) := by ring
    · refine ⟨0, 1, one_pos, fun t ht _ ↦ ?_⟩
      obtain rfl | ht := ht.eq_or_lt
      · simp
      · rw [colemanMajorant_def, Real.iSup_of_not_bddAbove fun hb ↦ h ⟨t, ht, hb⟩, mul_zero]
  obtain ⟨c₁, δ₁, hδ₁, h₁⟩ := key 1
  obtain ⟨c₂, δ₂, hδ₂, h₂⟩ := key (-1)
  have hρ' : Tendsto (fun i ↦ |ρ i|) l (𝓝 0) := by simpa using hρ.abs
  refine squeeze_zero' (Eventually.of_forall fun i ↦ colemanMajorant_nonneg B _) ?_
    (by simpa using hρ'.mul_const (max c₁ c₂))
  filter_upwards [hρ'.eventually (ge_mem_nhds (lt_min hδ₁ hδ₂))] with i hi
  have hi₀ : 0 ≤ |ρ i| := abs_nonneg _
  obtain h | h := abs_choice (ρ i)
  · simpa [h] using (h₁ _ hi₀ (hi.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_left (le_max_left c₁ c₂) hi₀)
  · simpa [h] using (h₂ _ hi₀ (hi.trans (min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_left (le_max_right c₁ c₂) hi₀)

/-- Truncation does not increase the Coleman majorant at a radius where the weighted
coefficients of the series of positive degree are bounded above. -/
theorem colemanMajorant_trunc_le {r : ℝ}
    (hB : BddAbove (range fun m ↦ ‖coeff (m + 1) B‖ * r ^ (m + 1))) (n : ℕ) :
    colemanMajorant (trunc n B : R⟦X⟧) r ≤ colemanMajorant B r := by
  refine colemanMajorant_le fun m ↦ ?_
  rw [Polynomial.coeff_coe, coeff_trunc]
  split_ifs
  · exact norm_coeff_succ_mul_pow_le_colemanMajorant hB m
  · simp

/-- The weighted coefficients of positive degree of a truncation of `B` are bounded by the
Coleman majorant of `B` at any radius where those of `B` are bounded above. -/
theorem norm_coeff_trunc_succ_mul_pow_le_colemanMajorant {r : ℝ}
    (hB : BddAbove (range fun m ↦ ‖coeff (m + 1) B‖ * r ^ (m + 1))) (a j : ℕ) :
    ‖(trunc a B).coeff (j + 1)‖ * r ^ (j + 1) ≤ colemanMajorant B r := by
  simpa [Polynomial.coeff_coe] using (norm_coeff_succ_mul_pow_le_colemanMajorant
    (TauCeti.PowerSeries.isRestricted_polynomial
      (trunc a B)).bddAbove_range_norm_coeff_succ_mul_pow j).trans
    (colemanMajorant_trunc_le hB a)

/-- **Decay of the tail majorants.** If `B` is restricted at the radius `r`, the Coleman majorants
of its tails `B - trunc L B`, the suprema `sup_{m ≥ max L 1} ‖bₘ‖ rᵐ`, tend to zero as
`L → ∞`. -/
theorem tendsto_colemanMajorant_sub_trunc {r : ℝ} (hB : B.IsRestricted r) :
    Tendsto (fun L ↦ colemanMajorant (B - (trunc L B : R⟦X⟧)) r) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε ↦ Eventually.of_forall fun L ↦
    hε.trans_le (colemanMajorant_nonneg _ r), fun ε hε ↦ ?_⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    (((isRestricted_iff' _ _).1 hB).eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [eventually_ge_atTop J] with L hL
  refine (colemanMajorant_le fun m ↦ ?_).trans_lt (half_lt_self hε)
  rw [map_sub, Polynomial.coeff_coe, coeff_trunc]
  split_ifs with hm
  · simpa using (half_pos hε).le
  · rw [sub_zero]
    exact (hJ _ (by omega)).le

/-- The Coleman majorant ignores the constant term. -/
@[simp]
theorem colemanMajorant_C (a : R) (r : ℝ) : colemanMajorant (C a) r = 0 := by
  simp [colemanMajorant_def]

/-- The Coleman majorant of the zero series vanishes. -/
@[simp]
theorem colemanMajorant_zero (r : ℝ) : colemanMajorant (0 : R⟦X⟧) r = 0 := by
  simpa using colemanMajorant_C (0 : R) r

/-- The Coleman majorant of a monomial `Tᵏ` of positive degree is `rᵏ` at a radius `r ≥ 0`. -/
@[simp]
theorem colemanMajorant_X_pow [NormOneClass R] {k : ℕ} (hk : k ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    colemanMajorant (X ^ k : R⟦X⟧) r = r ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  refine le_antisymm (colemanMajorant_le fun m ↦ ?_) ?_
  · rw [coeff_X_pow]
    split_ifs with h
    · rw [h, norm_one, one_mul]
    · simpa using pow_nonneg hr _
  · simpa using norm_coeff_succ_mul_pow_le_colemanMajorant
      ((isEntire_X (R := R)).pow (k + 1) |>.isRestricted r).bddAbove_range_norm_coeff_succ_mul_pow k

/-- The Coleman majorant of `T` is the radius `r ≥ 0` itself. -/
@[simp]
theorem colemanMajorant_X [NormOneClass R] {r : ℝ} (hr : 0 ≤ r) :
    colemanMajorant (X : R⟦X⟧) r = r := by
  simpa using colemanMajorant_X_pow (R := R) one_ne_zero hr

end ColemanMajorant

end PowerSeries
