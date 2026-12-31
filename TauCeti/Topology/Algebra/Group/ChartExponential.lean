/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.Topology.Algebra.Group.Separation
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The exponential of a compact commutative group with one chart

Let `G` be a compact commutative topological group and `V` a real normed space, with maps
`φ : G → V` and `ψ : V → G` such that `φ 0 = 0`, `ψ ∘ φ` is the identity near `0`, `φ` is
continuous near `0`, `ψ` is continuous at `0`, and addition read in the chart,
`m (p, q) = φ (ψ p + ψ q)`, satisfies `‖m (p, q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`. Then the
exponential `e = chartExp ψ : V →+ G` is a continuous additive homomorphism with
`ψ (φ (e v)) = e v` near `0` and `φ (e v) = v + O(‖v‖²)`, and `φ ∘ e` has strict derivative the
identity at `0`.

No Lie group structure on `G` is used. The value `e v` is a limit, along the ultrafilter
`Filter.hyperfilter ℕ`, of the `n`-fold sums `n • ψ (v / n)`; it exists because `G` is compact. The
bound on `m` shows, by induction on `k`, that `φ (k • ψ a) = k a + O(k² ‖a‖²)` while `k ‖a‖` is
small, which makes `n • ψ ((v + w) / n) - n • ψ (v / n) - n • ψ (w / n)` tend to `0`. Hence `e` is
additive. `G` is Hausdorff because `φ` separates the points of a neighbourhood of `0`
(`IsTopologicalAddGroup.t2Space_of_continuousAt_of_eventually_ne`).

## Main results

* `chartExp ψ`: the exponential, an additive homomorphism `V →+ G`.
* `tendsto_nsmul_chartExp`: `chartExp ψ v` is the limit of `n • ψ (v / n)` along
  `Filter.hyperfilter ℕ`; `tendsto_nsmul_chartExp_of_tendsto`: also of `n • ψ (u n)` when
  `n • u n → v`; `chartExp_eq_of_tendsto`: an additive homomorphism to which `n • ψ (v / n)`
  tends is `chartExp ψ`; `chartExp_congr`: `chartExp ψ` depends only on the germ of `ψ` at `0`.
* `ChartExponential.eventually_φ_ψ`: `φ ∘ ψ` is the identity near `0`, from `ψ 0 = 0` and the
  bound on addition in the chart.
* `continuous_chartExp`, `eventually_ψ_φ_chartExp`, `isBigO_φ_chartExp_sub`,
  `hasStrictFDerivAt_φ_chartExp`: `chartExp ψ` is continuous, `ψ (φ (e v)) = e v` near `0`,
  `φ (e v) - v = O(‖v‖²)`, and `φ ∘ e` has strict derivative the identity at `0`
  (`hasFDerivAt_φ_chartExp` is the derivative).
* `hasFDerivAt_φ_chartExp_of_hasFDerivAt`: for every `u`, if the translation by `e u` read in the
  chart, `q ↦ φ (e u + ψ q)`, has derivative `g'` at `0`, over any normed field over which `V` is
  a normed space, then `φ ∘ e` has derivative `g'` at `u`.

## References

* The construction of `e` as a limit, along an ultrafilter on `ℕ`, of `n • ψ (v / n)` is the
  method recorded for `New.exists_lie_exponential` in the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207. The
  statement here assumes the bound on `φ (ψ p + ψ q) - p - q` in place of analyticity of addition
  in the chart and gives only the first conclusions of that result.
* `TauCeti.lieExpAddMonoidHom` is the exponential of a commutative Lie group, built from
  one-parameter subgroups; it needs a Lie group structure on `G`, which one chart does not give.
-/

public section

open Filter Topology Asymptotics

variable {G V : Type*} [AddCommGroup G] [TopologicalSpace G] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

namespace TauCeti

namespace ChartExponential

/-- Radii `r ≤ R`, a constant `C` and a closed set `S` on which the chart `(φ, ψ)` behaves as the
construction needs: on the `R`-ball the bound on addition in the chart holds and `φ ∘ ψ = id`; on
the `r`-ball sums and differences of values of `ψ` stay where `ψ ∘ φ = id`, and `ψ` maps into
`S`, where `ψ ∘ φ = id` and `φ` is continuous. -/
private structure Good (φ : G → V) (ψ : V → G) (R r C : ℝ) (S : Set G) : Prop where
  r_pos : 0 < r
  r_le : r ≤ R
  C_nonneg : 0 ≤ C
  two_C_r : 2 * C * r ≤ 1
  φ_zero : φ 0 = 0
  ψ_zero : ψ 0 = 0
  φ_ψ : ∀ p : V, ‖p‖ < R → φ (ψ p) = p
  bound : ∀ p q : V, ‖p‖ < R → ‖q‖ < R → ‖φ (ψ p + ψ q) - p - q‖ ≤ C * ‖p‖ * ‖q‖
  ψ_φ_add : ∀ p q : V, ‖p‖ < r → ‖q‖ < r → ψ (φ (ψ p + ψ q)) = ψ p + ψ q
  ψ_φ_sub : ∀ p q : V, ‖p‖ < r → ‖q‖ < r → ψ (φ (ψ p - ψ q)) = ψ p - ψ q
  φ_sub_lt : ∀ p q : V, ‖p‖ < r → ‖q‖ < r → ‖φ (ψ p - ψ q)‖ < R
  isClosed : IsClosed S
  ψ_mem : ∀ p : V, ‖p‖ < r → ψ p ∈ S
  mem : ∀ x ∈ S, ψ (φ x) = x ∧ ContinuousAt φ x

/-- The `n`-fold sum of `ψ (v / n)`; for a chart satisfying the hypotheses of
`tendsto_nsmul_chartExp`, its limit along `Filter.hyperfilter ℕ` is `chartExp ψ v`. -/
private noncomputable def approxSum (ψ : V → G) (n : ℕ) (v : V) : G :=
  n • ψ ((n : ℝ)⁻¹ • v)

variable {φ : G → V} {ψ : V → G} {R r C : ℝ} {S : Set G}

omit [NormedSpace ℝ V] in
/-- Differences: `ψ a - ψ b = ψ c` with `‖c‖ ≤ 2 ‖a - b‖`, for `a`, `b` in the `r`-ball. -/
private theorem Good.sub (h : Good φ ψ R r C S) {a b : V} (ha : ‖a‖ < r) (hb : ‖b‖ < r) :
    ψ (φ (ψ a - ψ b)) = ψ a - ψ b ∧ ‖φ (ψ a - ψ b)‖ ≤ 2 * ‖a - b‖ := by
  have hc := h.ψ_φ_sub a b ha hb
  refine ⟨hc, ?_⟩
  set c := φ (ψ a - ψ b)
  have hbc : ‖a - b - c‖ ≤ C * ‖b‖ * ‖c‖ := by
    have := h.bound b c (hb.trans_le h.r_le) (h.φ_sub_lt a b ha hb)
    rwa [hc, add_sub_cancel, h.φ_ψ a (ha.trans_le h.r_le)] at this
  have hCb : C * ‖b‖ ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hb.le h.C_nonneg, h.two_C_r]
  have := mul_le_mul_of_nonneg_right hCb (norm_nonneg c)
  have := norm_sub_le (a - b) (a - b - c)
  rw [sub_sub_cancel] at this
  linarith

/-- Iteration: while `4 n ‖a‖ < r`, the multiples `k • ψ a` with `k ≤ n` stay in the chart, with
`φ (k • ψ a) = k a + O(C k² ‖a‖²)` and `‖φ (k • ψ a)‖ ≤ 2 k ‖a‖`. -/
private theorem Good.nsmul (h : Good φ ψ R r C S) {a : V} {n : ℕ} (hn : 4 * (n * ‖a‖) < r) :
    ∀ k ≤ n, ψ (φ (k • ψ a)) = k • ψ a ∧ ‖φ (k • ψ a) - (k : ℝ) • a‖ ≤ C * (k * ‖a‖) ^ 2 ∧
      ‖φ (k • ψ a)‖ ≤ 2 * (k * ‖a‖) := by
  intro k hk
  induction k with
  | zero => simp [h.φ_zero, h.ψ_zero]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    set x := φ (k • ψ a)
    have hka : (k : ℝ) * ‖a‖ ≤ n * ‖a‖ := by gcongr; exact_mod_cast (by omega : k ≤ n)
    have ha : ‖a‖ ≤ n * ‖a‖ :=
      le_mul_of_one_le_left (norm_nonneg a) (by exact_mod_cast (by omega : 1 ≤ n))
    have e : (k + 1) • ψ a = ψ x + ψ a := by rw [succ_nsmul, h1]
    have hxr : ‖x‖ < r := by linarith [h.r_pos]
    have har : ‖a‖ < r := by linarith [h.r_pos]
    have hb := h.bound x a (hxr.trans_le h.r_le) (har.trans_le h.r_le)
    have hxa : C * ‖x‖ * ‖a‖ ≤ C * (2 * (k * ‖a‖)) * ‖a‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 h.C_nonneg) (norm_nonneg a)
    have hy : ‖φ (ψ x + ψ a) - ((k + 1 : ℕ) : ℝ) • a‖ ≤ C * ((k + 1 : ℕ) * ‖a‖) ^ 2 := by
      calc ‖φ (ψ x + ψ a) - ((k + 1 : ℕ) : ℝ) • a‖
          = ‖(φ (ψ x + ψ a) - x - a) + (x - (k : ℝ) • a)‖ := by
            congr 1; push_cast; module
        _ ≤ C * ‖x‖ * ‖a‖ + C * (k * ‖a‖) ^ 2 := (norm_add_le _ _).trans (add_le_add hb h2)
        _ ≤ C * ((k + 1 : ℕ) * ‖a‖) ^ 2 := by
          push_cast; nlinarith [mul_nonneg h.C_nonneg (sq_nonneg ‖a‖)]
    rw [e]
    refine ⟨h.ψ_φ_add x a hxr har, hy, ?_⟩
    -- with `t = (k + 1) ‖a‖`, `C t ≤ 1 / 8`, so the quadratic error is at most `t / 8`
    have htn : ((k + 1 : ℕ) : ℝ) * ‖a‖ ≤ n * ‖a‖ := by gcongr
    set t : ℝ := ((k + 1 : ℕ) : ℝ) * ‖a‖
    have ht : 0 ≤ t := by positivity
    have hC : C * t ≤ 1 / 8 := by
      have htn : t ≤ r / 4 := by linarith
      have := mul_le_mul_of_nonneg_left htn h.C_nonneg
      linarith [h.two_C_r]
    have hCt : C * t ^ 2 ≤ t / 8 := by nlinarith [mul_le_mul_of_nonneg_right hC ht]
    have := norm_sub_norm_le (φ (ψ x + ψ a)) (((k + 1 : ℕ) : ℝ) • a)
    rw [norm_smul, Real.norm_natCast] at this
    linarith

/-- For `4 ‖v‖ < r` and `n ≥ 1`, the sum `approxSum ψ n v` lies in `S` and
`‖φ (approxSum ψ n v) - v‖ ≤ C ‖v‖²`. -/
private theorem Good.approxSum_mem (h : Good φ ψ R r C S) {v : V} (hv : 4 * ‖v‖ < r) {n : ℕ}
    (hn : 1 ≤ n) :
    approxSum ψ n v ∈ S ∧ ‖φ (approxSum ψ n v) - v‖ ≤ C * ‖v‖ ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e : (n : ℝ) * ‖(n : ℝ)⁻¹ • v‖ = ‖v‖ := by
    simp [norm_smul, hn']
  obtain ⟨h1, h2, h3⟩ := h.nsmul (n := n) (a := (n : ℝ)⁻¹ • v) (by rwa [e]) n le_rfl
  rw [e, smul_inv_smul₀ hn'] at h2
  rw [e] at h3
  refine ⟨?_, h2⟩
  rw [approxSum, ← h1]
  exact h.ψ_mem _ (by linarith [norm_nonneg v])

/-- Near-additivity for one `n`: once `n` is large compared with `v` and `w`, the defect
`approxSum ψ n v + approxSum ψ n w - approxSum ψ n (v + w)` is `ψ z` with
`‖z‖ ≤ 4 C ‖v‖ ‖w‖ / n`. -/
private theorem Good.exists_approxSum_add (h : Good φ ψ R r C S) {v w : V} {n : ℕ}
    (hn : 1 ≤ n) (h₁ : (‖v‖ + ‖w‖) / n < r / 2) (h₂ : 8 * (C * ‖v‖ * ‖w‖ / n) < r) :
    ∃ z, approxSum ψ n v + approxSum ψ n w - approxSum ψ n (v + w) = ψ z ∧
      ‖z‖ ≤ 4 * (C * ‖v‖ * ‖w‖ / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set p := (n : ℝ)⁻¹ • v
  set q := (n : ℝ)⁻¹ • w
  have hp : ‖p‖ = ‖v‖ / n := by simp [p, norm_smul, div_eq_inv_mul]
  have hq : ‖q‖ = ‖w‖ / n := by simp [q, norm_smul, div_eq_inv_mul]
  have hpq : ‖p‖ + ‖q‖ < r / 2 := by rwa [hp, hq, ← add_div]
  have hp' : ‖p‖ < r := by linarith [norm_nonneg q, h.r_pos]
  have hq' : ‖q‖ < r := by linarith [norm_nonneg p, h.r_pos]
  set b := φ (ψ p + ψ q)
  have hb := h.bound p q (hp'.trans_le h.r_le) (hq'.trans_le h.r_le)
  -- the defect of `b` from `p + q` is `C ‖v‖ ‖w‖ / n²`
  have hnb : (n : ℝ) * ‖b - (p + q)‖ ≤ C * ‖v‖ * ‖w‖ / n := by
    rw [← sub_sub]
    calc (n : ℝ) * ‖b - p - q‖ ≤ n * (C * ‖p‖ * ‖q‖) := by gcongr
      _ = C * ‖v‖ * ‖w‖ / n := by rw [hp, hq]; field_simp
  have hCq : C * ‖p‖ * ‖q‖ ≤ ‖q‖ / 2 := by
    have : C * ‖p‖ ≤ 1 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hp'.le h.C_nonneg, h.two_C_r]
    nlinarith [mul_le_mul_of_nonneg_right this (norm_nonneg q)]
  have hb' : ‖b‖ < r := by
    have hb2 : ‖b - (p + q)‖ ≤ C * ‖p‖ * ‖q‖ := by rwa [← sub_sub]
    linarith [norm_sub_norm_le b (p + q), norm_add_le p q, norm_nonneg p, h.r_pos]
  have hpq' : ‖p + q‖ < r := by linarith [norm_add_le p q]
  obtain ⟨hc, hc'⟩ := h.sub hb' hpq'
  have hnc : (n : ℝ) * ‖φ (ψ b - ψ (p + q))‖ ≤ 2 * (C * ‖v‖ * ‖w‖ / n) := by
    nlinarith [mul_le_mul_of_nonneg_left hc' hn'.le]
  obtain ⟨h1, -, h3⟩ := h.nsmul (n := n) (a := φ (ψ b - ψ (p + q))) (by linarith) n le_rfl
  refine ⟨_, ?_, h3.trans (by linarith)⟩
  rw [h1, hc, approxSum, approxSum, approxSum, smul_add, ← nsmul_add,
    ← h.ψ_φ_add p q hp' hq', nsmul_sub]

/-- The defect of additivity of `approxSum ψ n` tends to `0` as `n → ∞`. -/
private theorem Good.tendsto_approxSum_add (h : Good φ ψ R r C S) (hψ : ContinuousAt ψ 0)
    (v w : V) :
    Tendsto (fun n ↦ approxSum ψ n v + approxSum ψ n w - approxSum ψ n (v + w)) atTop (𝓝 0) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ (‖v‖ + ‖w‖) / n < r / 2 ∧ 8 * (C * ‖v‖ * ‖w‖ / n) < r := by
    have h₁ := (tendsto_const_div_atTop_nhds_zero_nat (‖v‖ + ‖w‖)).eventually
      (gt_mem_nhds (half_pos h.r_pos))
    have h₂ := (tendsto_const_div_atTop_nhds_zero_nat (C * ‖v‖ * ‖w‖)).eventually
      (gt_mem_nhds (by linarith [h.r_pos] : (0 : ℝ) < r / 8))
    filter_upwards [eventually_ge_atTop 1, h₁, h₂] with n h₀ h₁ h₂ using ⟨h₀, h₁, by linarith⟩
  have key : ∀ n : ℕ, ∃ z, (1 ≤ n ∧ (‖v‖ + ‖w‖) / n < r / 2 ∧ 8 * (C * ‖v‖ * ‖w‖ / n) < r) →
      approxSum ψ n v + approxSum ψ n w - approxSum ψ n (v + w) = ψ z ∧
        ‖z‖ ≤ 4 * (C * ‖v‖ * ‖w‖ / n) := by
    intro n
    by_cases hn : 1 ≤ n ∧ (‖v‖ + ‖w‖) / n < r / 2 ∧ 8 * (C * ‖v‖ * ‖w‖ / n) < r
    · obtain ⟨z, hz⟩ := h.exists_approxSum_add hn.1 hn.2.1 hn.2.2
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, fun h' ↦ absurd h' hn⟩
  choose z hz using key
  have hz0 : Tendsto z atTop (𝓝 0) := squeeze_zero_norm' (hev.mono fun n hn ↦ (hz n hn).2) <| by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (C * ‖v‖ * ‖w‖)).const_mul 4
  have hψz : Tendsto (fun n ↦ ψ (z n)) atTop (𝓝 0) := by
    have := hψ.tendsto.comp hz0
    rwa [h.ψ_zero] at this
  exact hψz.congr' (hev.mono fun n hn ↦ ((hz n hn).1).symm)

/-- Varying inputs: if `n • u n → v`, then `n • ψ (u n) - approxSum ψ n v → 0` as `n → ∞`. -/
private theorem Good.tendsto_nsmul_sub_approxSum (h : Good φ ψ R r C S) (hψ : ContinuousAt ψ 0)
    {u : ℕ → V} {v : V} (hu : Tendsto (fun n : ℕ ↦ (n : ℝ) • u n) atTop (𝓝 v)) :
    Tendsto (fun n ↦ n • ψ (u n) - approxSum ψ n v) atTop (𝓝 0) := by
  -- the difference is `ψ (z n)`, where `c = φ (ψ (u n) - ψ (v / n))` and `z n = φ (n • ψ c)`
  let z (n : ℕ) : V := φ (n • ψ (φ (ψ (u n) - ψ ((n : ℝ)⁻¹ • v))))
  have hd : Tendsto (fun n : ℕ ↦ ‖(n : ℝ) • u n - v‖) atTop (𝓝 0) := by
    simpa using (hu.sub_const v).norm
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul hu
    rw [zero_smul] at this
    exact this.congr' ((eventually_ge_atTop 1).mono fun n hn ↦
      inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega)) _)
  have hb0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
  have key : ∀ᶠ n : ℕ in atTop,
      n • ψ (u n) - approxSum ψ n v = ψ (z n) ∧ ‖z n‖ ≤ 4 * ‖(n : ℝ) • u n - v‖ := by
    filter_upwards [eventually_ge_atTop 1,
      hu0.norm.eventually (gt_mem_nhds (by simpa using h.r_pos)),
      hb0.norm.eventually (gt_mem_nhds (by simpa using h.r_pos)),
      hd.eventually (gt_mem_nhds (by linarith [h.r_pos] : (0 : ℝ) < r / 8))]
      with n hn ha hb hdn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    obtain ⟨hc, hc'⟩ := h.sub ha hb
    have hs : (n : ℝ) • (u n - (n : ℝ)⁻¹ • v) = (n : ℝ) • u n - v := by
      rw [smul_sub, smul_inv_smul₀ hn']
    have he : (n : ℝ) * ‖u n - (n : ℝ)⁻¹ • v‖ = ‖(n : ℝ) • u n - v‖ := by
      rw [← hs, norm_smul, Real.norm_natCast]
    have hnc := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (α := ℝ) n)
    obtain ⟨h1, -, h3⟩ :=
      h.nsmul (a := φ (ψ (u n) - ψ ((n : ℝ)⁻¹ • v))) (n := n) (by linarith) n le_rfl
    refine ⟨?_, h3.trans (by linarith)⟩
    simp only [z]
    rw [h1, hc, approxSum, nsmul_sub]
  have hz : Tendsto z atTop (𝓝 0) := squeeze_zero_norm' (key.mono fun n hn ↦ hn.2) <| by
    simpa using hd.const_mul 4
  have hψz := hψ.tendsto.comp hz
  rw [h.ψ_zero] at hψz
  exact hψz.congr' (key.mono fun n hn ↦ hn.1.symm)

/-- If `ψ 0 = 0` and `‖φ (ψ p + ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖` for `(p, q)` near `0`, then
`φ (ψ p) = p` for `p` near `0`. Of the addition of `G` only `x + 0 = x` is used. -/
theorem eventually_φ_ψ {G V : Type*} [AddZeroClass G] [NormedAddGroup V] {φ : G → V} {ψ : V → G}
    (hψ0 : ψ 0 = 0)
    (hm : ∃ C : ℝ, ∀ᶠ x : V × V in 𝓝 0, ‖φ (ψ x.1 + ψ x.2) - x.1 - x.2‖ ≤ C * ‖x.1‖ * ‖x.2‖) :
    ∀ᶠ p in 𝓝 (0 : V), φ (ψ p) = p := by
  obtain ⟨C, hC⟩ := hm
  -- the bound at `q = 0`
  filter_upwards [((Continuous.prodMk_left (0 : V)).tendsto' 0 0 rfl).eventually hC] with p hp
  simpa [hψ0, sub_eq_zero] using hp

variable [IsTopologicalAddGroup G]

omit [NormedSpace ℝ V] in
/-- Radii, a constant and a closed set as in `Good` exist for a chart satisfying the hypotheses of
`tendsto_nsmul_chartExp` (compactness is not needed here). -/
private theorem exists_good (hφ0 : φ 0 = 0) (hψφ : ∀ᶠ x in 𝓝 (0 : G), ψ (φ x) = x)
    (hφ : ∀ᶠ x in 𝓝 (0 : G), ContinuousAt φ x) (hψ : ContinuousAt ψ 0) {C₀ : ℝ}
    (hm : ∀ᶠ x : V × V in 𝓝 0, ‖φ (ψ x.1 + ψ x.2) - x.1 - x.2‖ ≤ C₀ * ‖x.1‖ * ‖x.2‖) :
    ∃ R r C S, Good φ ψ R r C S := by
  set C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hψ0 : ψ 0 = 0 := by simpa [hφ0] using hψφ.self_of_nhds
  -- a radius `R` for the bound and for `φ ∘ ψ = id`
  obtain ⟨R, hR, hRm⟩ := Metric.eventually_nhds_iff.1 <| hm.and <|
    (continuous_fst.tendsto (0 : V × V)).eventually (eventually_φ_ψ hψ0 ⟨C₀, hm⟩)
  have hRb : ∀ p q : V, ‖p‖ < R → ‖q‖ < R → ‖φ (ψ p + ψ q) - p - q‖ ≤ C * ‖p‖ * ‖q‖ :=
    fun p q hp hq ↦ (@hRm (p, q) (by simpa [Prod.norm_def] using max_lt hp hq)).1.trans
      (by gcongr; exact le_max_left _ _)
  have hφψ : ∀ p : V, ‖p‖ < R → φ (ψ p) = p := fun p hp ↦
    (@hRm (p, 0) (by simpa [Prod.norm_def] using hp)).2
  obtain ⟨S, hS, hSc, hSW⟩ := exists_mem_nhds_isClosed_subset (hψφ.and hφ)
  have hW : ∀ᶠ x in 𝓝 (0 : G), ψ (φ x) = x ∧ ‖φ x‖ < R :=
    hψφ.and (hφ.self_of_nhds.norm.eventually (gt_mem_nhds (by simpa [hφ0] using hR)))
  have hadd : Tendsto (fun z : G × G ↦ z.1 + z.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
    simpa using (tendsto_fst (f := 𝓝 (0 : G)) (g := 𝓝 0)).add tendsto_snd
  have hsub : Tendsto (fun z : G × G ↦ z.1 - z.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
    simpa using (tendsto_fst (f := 𝓝 (0 : G)) (g := 𝓝 0)).sub tendsto_snd
  obtain ⟨T, hT, hTW⟩ := (eventually_prod_self_iff (r := fun x y : G ↦
    (ψ (φ (x + y)) = x + y ∧ ‖φ (x + y)‖ < R) ∧ (ψ (φ (x - y)) = x - y ∧ ‖φ (x - y)‖ < R))).1
      ((hadd.eventually hW).and (hsub.eventually hW))
  obtain ⟨ε, hε, hεψ⟩ := Metric.mem_nhds_iff.1
    (hψ.preimage_mem_nhds (by rw [hψ0]; exact inter_mem hT hS))
  have hball : ∀ p : V, ‖p‖ < ε → ψ p ∈ T ∧ ψ p ∈ S := fun p hp ↦ hεψ (by simpa using hp)
  have hC1 : (0 : ℝ) < 2 * C + 1 := by linarith
  refine ⟨R, min ε (min R (1 / (2 * C + 1))), C, S, ?_⟩
  have hr : ∀ p : V, ‖p‖ < min ε (min R (1 / (2 * C + 1))) → ‖p‖ < ε :=
    fun p hp ↦ hp.trans_le (min_le_left _ _)
  have hTW' := fun p q hp hq ↦ hTW _ (hball p (hr p hp)).1 _ (hball q (hr q hq)).1
  have hr1 : min ε (min R (1 / (2 * C + 1))) ≤ 1 / (2 * C + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  exact
    { r_pos := lt_min hε (lt_min hR (by positivity))
      r_le := (min_le_right _ _).trans (min_le_left _ _)
      C_nonneg := hC
      two_C_r := by
        have := (le_div_iff₀ hC1).1 hr1
        nlinarith [lt_min hε (lt_min hR (by positivity : (0 : ℝ) < 1 / (2 * C + 1)))]
      φ_zero := hφ0
      ψ_zero := hψ0
      φ_ψ := hφψ
      bound := hRb
      ψ_φ_add := fun p q hp hq ↦ (hTW' p q hp hq).1.1
      ψ_φ_sub := fun p q hp hq ↦ (hTW' p q hp hq).2.1
      φ_sub_lt := fun p q hp hq ↦ (hTW' p q hp hq).2.2
      isClosed := hSc
      ψ_mem := fun p hp ↦ (hball p (hr p hp)).2
      mem := hSW }

/-- The point that `Ultrafilter.lim` selects for the image of `Filter.hyperfilter ℕ` under
`n ↦ approxSum ψ n v`: a limit of `approxSum ψ n v` along `Filter.hyperfilter ℕ` when one exists
(always, for compact `G`), and an arbitrary point of `G` otherwise. -/
private noncomputable def limApprox (ψ : V → G) (v : V) : G :=
  ((hyperfilter ℕ : Ultrafilter ℕ).map (approxSum ψ · v)).lim

end ChartExponential

open ChartExponential

open Classical in
/-- **The exponential of a commutative topological group with one chart.** For each `v`, take the
point that `Ultrafilter.lim` selects for `n • ψ (v / n)` along the ultrafilter
`Filter.hyperfilter ℕ`; it is a limit when the sequence converges along it, and arbitrary
otherwise. If these selected points are additive in `v`, `chartExp ψ` is the map `v ↦` (selected
point); otherwise `chartExp ψ` is `0`. Actual convergence is the content of
`tendsto_nsmul_chartExp` and `chartExp_eq_of_tendsto`. For a chart `(φ, ψ)` of a compact group as
in `tendsto_nsmul_chartExp`, `chartExp ψ v` is the limit of `n • ψ (v / n)` and of
`n • ψ (u n)` whenever `n • u n → v` (`tendsto_nsmul_chartExp_of_tendsto`), `chartExp ψ` is
continuous (`continuous_chartExp`), `ψ (φ (chartExp ψ v)) = chartExp ψ v` near `0`
(`eventually_ψ_φ_chartExp`), `φ (chartExp ψ v) - v = O(‖v‖²)` (`isBigO_φ_chartExp_sub`), and
`φ ∘ chartExp ψ` has derivative the identity at `0` (`hasFDerivAt_φ_chartExp`). -/
noncomputable def chartExp (ψ : V → G) : V →+ G :=
  if h : ∀ v w, limApprox ψ (v + w) = limApprox ψ v + limApprox ψ w then
    AddMonoidHom.mk' (limApprox ψ) h else 0

/-- If, for every `v`, `n • ψ (v / n)` tends along `Filter.hyperfilter ℕ` to `e v` for an additive
homomorphism `e` into a Hausdorff group, then `chartExp ψ = e`. -/
theorem chartExp_eq_of_tendsto [T2Space G] {ψ : V → G} {e : V →+ G}
    (h : ∀ v, Tendsto (fun n : ℕ ↦ n • ψ ((n : ℝ)⁻¹ • v)) (hyperfilter ℕ) (𝓝 (e v))) :
    chartExp ψ = e := by
  have hl (v : V) : limApprox ψ v = e v :=
    lim_eq (f := ((hyperfilter ℕ : Ultrafilter ℕ).map (approxSum ψ · v) : Filter G)) (h v)
  ext v
  simp [chartExp, hl]

/-- `chartExp ψ` depends only on the germ of `ψ` at `0`. -/
theorem chartExp_congr {ψ₁ ψ₂ : V → G} (h : ψ₁ =ᶠ[𝓝 (0 : V)] ψ₂) :
    chartExp ψ₁ = chartExp ψ₂ := by
  have hl : limApprox ψ₁ = limApprox ψ₂ := by
    funext v
    -- `v / n → 0`, so the two sums agree for large `n`
    have hb0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
    have hev : (approxSum ψ₁ · v) =ᶠ[(hyperfilter ℕ : Filter ℕ)] (approxSum ψ₂ · v) :=
      ((hb0.eventually h).mono fun n hn ↦ by simp only [approxSum, hn]).filter_mono
        Nat.hyperfilter_le_atTop
    have hU : (hyperfilter ℕ : Ultrafilter ℕ).map (approxSum ψ₁ · v) =
        (hyperfilter ℕ : Ultrafilter ℕ).map (approxSum ψ₂ · v) :=
      Ultrafilter.coe_injective <| by simpa only [Ultrafilter.coe_map] using map_congr hev
    simp only [limApprox, hU]
  rw [chartExp, chartExp, hl]

/-- Suppose that on the `δ`-ball `ψ ∘ φ` fixes the values of `e = chartExp ψ`,
`‖φ (e u) - u‖ ≤ C ‖u‖²`, and addition in the chart satisfies its bound with the constant `C`.
Then for `w` and `u` of norm less than `δ / 2` with `C ‖w‖ ≤ 1` and `C ‖u‖ ≤ 1`,
`‖φ (e (w + u)) - φ (e w) - u‖ ≤ 4 C ‖w‖ ‖u‖ + C ‖u‖²`. -/
private theorem norm_φ_chartExp_add_sub_sub_le {φ : G → V} {ψ : V → G} {δ C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : V, ‖u‖ < δ →
      ψ (φ (chartExp ψ u)) = chartExp ψ u ∧ ‖φ (chartExp ψ u) - u‖ ≤ C * ‖u‖ ^ 2)
    (hadd : ∀ p q : V, ‖p‖ < δ → ‖q‖ < δ → ‖φ (ψ p + ψ q) - p - q‖ ≤ C * ‖p‖ * ‖q‖)
    {w u : V} (hw : 2 * ‖w‖ < δ) (hu : 2 * ‖u‖ < δ) (hCw : C * ‖w‖ ≤ 1) (hCu : C * ‖u‖ ≤ 1) :
    ‖φ (chartExp ψ (w + u)) - φ (chartExp ψ w) - u‖ ≤ 4 * C * ‖w‖ * ‖u‖ + C * ‖u‖ ^ 2 := by
  -- `‖φ (e x)‖ ≤ 2 ‖x‖` for the two vectors
  have h2 (x : V) (hx : 2 * ‖x‖ < δ) (hCx : C * ‖x‖ ≤ 1) : ‖φ (chartExp ψ x)‖ ≤ 2 * ‖x‖ :=
    calc ‖φ (chartExp ψ x)‖ ≤ ‖x‖ + ‖φ (chartExp ψ x) - x‖ := norm_le_insert' _ _
      _ ≤ ‖x‖ + C * ‖x‖ ^ 2 := by gcongr; exact (hb x (by linarith [norm_nonneg x])).2
      _ = ‖x‖ + C * ‖x‖ * ‖x‖ := by ring
      _ ≤ ‖x‖ + 1 * ‖x‖ := by gcongr
      _ = 2 * ‖x‖ := by ring
  have hw' := hb w (by linarith [norm_nonneg w])
  have hu' := hb u (by linarith [norm_nonneg u])
  -- `e (w + u) = e w + e u`, read in the chart
  have key : φ (chartExp ψ (w + u)) = φ (ψ (φ (chartExp ψ w)) + ψ (φ (chartExp ψ u))) := by
    rw [hw'.1, hu'.1, map_add]
  have h1 := hadd (φ (chartExp ψ w)) (φ (chartExp ψ u)) ((h2 w hw hCw).trans_lt hw)
    ((h2 u hu hCu).trans_lt hu)
  rw [← key] at h1
  calc ‖φ (chartExp ψ (w + u)) - φ (chartExp ψ w) - u‖
      = ‖(φ (chartExp ψ (w + u)) - φ (chartExp ψ w) - φ (chartExp ψ u))
          + (φ (chartExp ψ u) - u)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖φ (chartExp ψ (w + u)) - φ (chartExp ψ w) - φ (chartExp ψ u)‖
          + ‖φ (chartExp ψ u) - u‖ := norm_add_le _ _
    _ ≤ C * ‖φ (chartExp ψ w)‖ * ‖φ (chartExp ψ u)‖ + C * ‖u‖ ^ 2 := add_le_add h1 hu'.2
    _ ≤ C * (2 * ‖w‖) * (2 * ‖u‖) + C * ‖u‖ ^ 2 := by
      gcongr
      exacts [h2 w hw hCw, h2 u hu hCu]
    _ = 4 * C * ‖w‖ * ‖u‖ + C * ‖u‖ ^ 2 := by ring

section Chart

/- The hypotheses on the chart: `G` is compact, `φ 0 = 0`, `ψ ∘ φ = id` near `0`, `φ` is
continuous near `0`, `ψ` is continuous at `0`, and addition in the chart satisfies
`‖φ (ψ p + ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`. -/
variable [IsTopologicalAddGroup G] [CompactSpace G] {φ : G → V} {ψ : V → G}
  (hφ0 : φ 0 = 0) (hψφ : ∀ᶠ x in 𝓝 (0 : G), ψ (φ x) = x)
  (hφ : ∀ᶠ x in 𝓝 (0 : G), ContinuousAt φ x) (hψ : ContinuousAt ψ 0)
  (hm : ∃ C : ℝ, ∀ᶠ x : V × V in 𝓝 0, ‖φ (ψ x.1 + ψ x.2) - x.1 - x.2‖ ≤ C * ‖x.1‖ * ‖x.2‖)
include hφ0 hψφ hφ hψ hm

/-- For a chart as in this section, `chartExp ψ v` is the limit of `approxSum ψ n v`, and near
`0` it lies in a set where `ψ ∘ φ = id` and `φ` is continuous, with
`‖φ (chartExp ψ v) - v‖ ≤ C ‖v‖²`. -/
private theorem exists_chartExp : ∃ (C : ℝ) (S : Set G),
    (∀ v, Tendsto (approxSum ψ · v) (hyperfilter ℕ) (𝓝 (chartExp ψ v))) ∧
    (∀ x ∈ S, ψ (φ x) = x ∧ ContinuousAt φ x) ∧
    ∀ᶠ v in 𝓝 (0 : V), chartExp ψ v ∈ S ∧ ‖φ (chartExp ψ v) - v‖ ≤ C * ‖v‖ ^ 2 := by
  have := IsTopologicalAddGroup.t2Space_of_continuousAt_of_eventually_eq hφ.self_of_nhds hψφ
  obtain ⟨C₀, hC₀⟩ := hm
  obtain ⟨R, r, C, S, h⟩ := exists_good hφ0 hψφ hφ hψ hC₀
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hf (v : V) : Tendsto (approxSum ψ · v) (hyperfilter ℕ) (𝓝 (limApprox ψ v)) :=
    Ultrafilter.le_nhds_lim _
  have hadd (v w : V) : limApprox ψ (v + w) = limApprox ψ v + limApprox ψ w :=
    tendsto_nhds_unique (hf (v + w)) <| by
      simpa using ((hf v).add (hf w)).sub ((h.tendsto_approxSum_add hψ v w).mono_left hU)
  have he (v : V) : chartExp ψ v = limApprox ψ v := by
    simp [chartExp, hadd]
  refine ⟨C, S, fun v ↦ he v ▸ hf v, h.mem, ?_⟩
  -- near `0`, the sums lie in `S` and satisfy the bound, which pass to the limit
  filter_upwards [Metric.ball_mem_nhds (0 : V) (by linarith [h.r_pos] : (0 : ℝ) < r / 4)]
    with v hv
  have hv' : 4 * ‖v‖ < r := by rw [mem_ball_zero_iff] at hv; linarith
  have hev := ((eventually_ge_atTop 1).filter_mono hU).mono fun n hn ↦ h.approxSum_mem hv' hn
  have hmem : limApprox ψ v ∈ S := h.isClosed.mem_of_tendsto (hf v) (hev.mono fun _ h ↦ h.1)
  rw [he]
  exact ⟨hmem, le_of_tendsto (((h.mem _ hmem).2.tendsto.comp (hf v)).sub_const v).norm
    (hev.mono fun _ h ↦ h.2)⟩

/-- For a chart `(φ, ψ)` of a compact commutative group `G` (`φ 0 = 0`, `ψ ∘ φ = id` near `0`,
`φ` continuous near `0`, `ψ` continuous at `0`, and `‖φ (ψ p + ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖` near
`0`), `chartExp ψ v` is the limit of `n • ψ (v / n)` along `Filter.hyperfilter ℕ`. The bound on
addition in the chart holds when the map `(p, q) ↦ φ (ψ p + ψ q)` is `C²` (for instance analytic)
on a neighbourhood of `(0, 0)` and equals `p` on the axis `q = 0` and `q` on the axis `p = 0`;
smoothness of `φ` and `ψ` alone does not give it. -/
theorem tendsto_nsmul_chartExp (v : V) :
    Tendsto (fun n : ℕ ↦ n • ψ ((n : ℝ)⁻¹ • v)) (hyperfilter ℕ) (𝓝 (chartExp ψ v)) := by
  obtain ⟨-, -, h, -⟩ := exists_chartExp hφ0 hψφ hφ hψ hm
  exact h v

/-- For a chart as in `tendsto_nsmul_chartExp`, if `(n : ℝ) • u n → v` as `n → ∞`, then
`n • ψ (u n)` tends to `chartExp ψ v` along `Filter.hyperfilter ℕ`. -/
theorem tendsto_nsmul_chartExp_of_tendsto {u : ℕ → V} {v : V}
    (hu : Tendsto (fun n : ℕ ↦ (n : ℝ) • u n) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ n • ψ (u n)) (hyperfilter ℕ) (𝓝 (chartExp ψ v)) := by
  have hv := tendsto_nsmul_chartExp hφ0 hψφ hφ hψ hm v
  obtain ⟨C₀, hC₀⟩ := hm
  obtain ⟨R, r, C, S, h⟩ := exists_good hφ0 hψφ hφ hψ hC₀
  simpa [approxSum] using
    hv.add ((h.tendsto_nsmul_sub_approxSum hψ hu).mono_left Nat.hyperfilter_le_atTop)

/-- For a chart as in `tendsto_nsmul_chartExp`, `ψ ∘ φ` fixes `chartExp ψ v` for `v` near `0`. -/
theorem eventually_ψ_φ_chartExp : ∀ᶠ v in 𝓝 (0 : V), ψ (φ (chartExp ψ v)) = chartExp ψ v := by
  obtain ⟨_, S, -, hS, h⟩ := exists_chartExp hφ0 hψφ hφ hψ hm
  exact h.mono fun v hv ↦ (hS _ hv.1).1

/-- For a chart as in `tendsto_nsmul_chartExp`, `φ (chartExp ψ v) = v + O(‖v‖²)` at `0`. -/
theorem isBigO_φ_chartExp_sub : (fun v ↦ φ (chartExp ψ v) - v) =O[𝓝 0] fun v ↦ ‖v‖ ^ 2 := by
  obtain ⟨C, S, -, -, h⟩ := exists_chartExp hφ0 hψφ hφ hψ hm
  exact IsBigO.of_bound C (h.mono fun v hv ↦ by rw [norm_pow, norm_norm]; exact hv.2)

/-- For a chart as in `tendsto_nsmul_chartExp`, there are a radius `δ` and a constant `C` such
that on the `δ`-ball `ψ ∘ φ` fixes the values of `e = chartExp ψ`, `‖φ (e u) - u‖ ≤ C ‖u‖²`, and
addition in the chart satisfies `‖φ (ψ p + ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖`. -/
private theorem exists_chartExp_bounds : ∃ δ > 0, ∃ C ≥ 0,
    (∀ u : V, ‖u‖ < δ →
      ψ (φ (chartExp ψ u)) = chartExp ψ u ∧ ‖φ (chartExp ψ u) - u‖ ≤ C * ‖u‖ ^ 2) ∧
    ∀ p q : V, ‖p‖ < δ → ‖q‖ < δ → ‖φ (ψ p + ψ q) - p - q‖ ≤ C * ‖p‖ * ‖q‖ := by
  obtain ⟨C₁, h₁⟩ := isBigO_iff.1 (isBigO_φ_chartExp_sub hφ0 hψφ hφ hψ hm)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_ψ_φ_chartExp hφ0 hψφ hφ hψ hm).and h₁)
  -- the bound on addition in the chart, on the `R`-ball with a constant `C₂ ≥ 0`
  obtain ⟨C₀, hC₀⟩ := hm
  obtain ⟨R, r, C₂, S, hg⟩ := exists_good hφ0 hψφ hφ hψ hC₀
  refine ⟨min δ₁ R, lt_min hδ₁ (hg.r_pos.trans_le hg.r_le), max C₁ C₂,
    le_max_of_le_right hg.C_nonneg, fun u hu ↦ ?_, fun p q hp hq ↦ ?_⟩
  · obtain ⟨h, h'⟩ := hb₁ u (mem_ball_zero_iff.2 (hu.trans_le (min_le_left _ _)))
    rw [norm_pow, norm_norm] at h'
    exact ⟨h, h'.trans (by gcongr; exact le_max_left _ _)⟩
  · exact (hg.bound p q (hp.trans_le (min_le_right _ _)) (hq.trans_le (min_le_right _ _))).trans
      (by gcongr; exact le_max_right _ _)

/-- For a chart as in `tendsto_nsmul_chartExp`, `φ ∘ chartExp ψ` has strict derivative the
identity at `0`. -/
theorem hasStrictFDerivAt_φ_chartExp :
    HasStrictFDerivAt (fun v ↦ φ (chartExp ψ v)) (ContinuousLinearMap.id ℝ V) 0 := by
  obtain ⟨δ, hδ, C, hC, hb, hadd⟩ := exists_chartExp_bounds hφ0 hψφ hφ hψ hm
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  -- `N p = ‖p.2‖ + ‖p.1 - p.2‖` is small near `(0, 0)`
  have hN : Tendsto (fun p : V × V ↦ ‖p.2‖ + ‖p.1 - p.2‖) (𝓝 (0, 0)) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hN' : Tendsto (fun p : V × V ↦ 4 * C * (‖p.2‖ + ‖p.1 - p.2‖)) (𝓝 (0, 0)) (𝓝 0) := by
    simpa only [mul_zero] using hN.const_mul (4 * C)
  filter_upwards [hN.eventually (eventually_lt_nhds (half_pos hδ)),
    hN'.eventually (eventually_lt_nhds (lt_min hc one_pos))] with p hp hp'
  obtain ⟨hpc, hp1⟩ := lt_min_iff.1 hp'
  have hw := norm_nonneg p.2
  have hu := norm_nonneg (p.1 - p.2)
  have hCw : C * ‖p.2‖ ≤ 1 := by linarith [mul_nonneg hC hw, mul_nonneg hC hu]
  have hCu : C * ‖p.1 - p.2‖ ≤ 1 := by linarith [mul_nonneg hC hw, mul_nonneg hC hu]
  -- with `w = p.2` and `u = p.1 - p.2`: `‖h p.1 - h p.2 - u‖ ≤ 4 C ‖w‖ ‖u‖ + C ‖u‖²`
  have h := norm_φ_chartExp_add_sub_sub_le hC hb hadd (w := p.2) (u := p.1 - p.2)
    (by linarith) (by linarith) hCw hCu
  rw [add_sub_cancel] at h
  rw [ContinuousLinearMap.id_apply]
  calc ‖φ (chartExp ψ p.1) - φ (chartExp ψ p.2) - (p.1 - p.2)‖
      ≤ 4 * C * ‖p.2‖ * ‖p.1 - p.2‖ + C * ‖p.1 - p.2‖ ^ 2 := h
    _ ≤ 4 * C * (‖p.2‖ + ‖p.1 - p.2‖) * ‖p.1 - p.2‖ := by
      linarith [mul_nonneg (mul_nonneg hC hu) hu]
    _ ≤ c * ‖p.1 - p.2‖ := by gcongr

/-- For a chart as in `tendsto_nsmul_chartExp`, `φ ∘ chartExp ψ` has derivative the identity at
`0`. -/
theorem hasFDerivAt_φ_chartExp :
    HasFDerivAt (fun v ↦ φ (chartExp ψ v)) (ContinuousLinearMap.id ℝ V) 0 :=
  (hasStrictFDerivAt_φ_chartExp hφ0 hψφ hφ hψ hm).hasFDerivAt

/-- **The derivative of the exponential of a compact commutative group with one chart, read in
the chart.** For a chart as in `tendsto_nsmul_chartExp` and any `u : V`, if the translation by
`chartExp ψ u` read in the chart, `q ↦ φ (chartExp ψ u + ψ q)`, has derivative `g'` at `0` over a
normed field `𝕜` over which `V` is a normed space, then `φ ∘ chartExp ψ` has derivative `g'` at
`u`. No compatibility between the `𝕜`-structure of `V` and its real structure is assumed. -/
theorem hasFDerivAt_φ_chartExp_of_hasFDerivAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 V] {u : V} {g' : V →L[𝕜] V}
    (hg : HasFDerivAt (fun q ↦ φ (chartExp ψ u + ψ q)) g' 0) :
    HasFDerivAt (fun v ↦ φ (chartExp ψ v)) g' u := by
  -- the derivative at `0` is the identity over `𝕜` too: `φ (e v) - φ (e 0) - (v - 0) = o(v - 0)`
  -- does not involve the scalars
  have h₀ : HasFDerivAt (fun v ↦ φ (chartExp ψ v)) (ContinuousLinearMap.id 𝕜 V) 0 := by
    have h := hasFDerivAt_iff_isLittleO.1 (hasFDerivAt_φ_chartExp hφ0 hψφ hφ hψ hm)
    rw [hasFDerivAt_iff_isLittleO]
    simpa using h
  -- `φ (e (u + v)) = φ (e u + ψ (φ (e v)))` for `v` near `0`
  have heq : (fun v ↦ φ (chartExp ψ (u + v))) =ᶠ[𝓝 0]
      fun v ↦ φ (chartExp ψ u + ψ (φ (chartExp ψ v))) :=
    (eventually_ψ_φ_chartExp hφ0 hψφ hφ hψ hm).mono fun v hv ↦ by simp only [map_add, hv]
  have hg' : HasFDerivAt (fun q ↦ φ (chartExp ψ u + ψ q)) g' (φ (chartExp ψ 0)) := by
    rwa [map_zero, hφ0]
  simpa using (hasFDerivAt_comp_add_left u).1 ((hg'.comp 0 h₀).congr_of_eventuallyEq heq)

/-- For a chart as in `tendsto_nsmul_chartExp`, `chartExp ψ` is continuous. -/
theorem continuous_chartExp : Continuous (chartExp ψ) :=
  continuous_of_continuousAt_zero _ <|
    (hψ.comp_of_eq (hasFDerivAt_φ_chartExp hφ0 hψφ hφ hψ hm).continuousAt (by simp [hφ0])).congr
      (eventually_ψ_φ_chartExp hφ0 hψφ hφ hψ hm)

end Chart

end TauCeti

end
