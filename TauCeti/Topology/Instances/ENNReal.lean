/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Limits of `ℝ≥0∞`-valued functions

This file collects squeeze arguments for functions valued in `ℝ≥0∞`, where the usual
subtraction-based estimates are unavailable, and the superadditivity of the lower limit of
`ℝ≥0∞`-valued families, the counterpart of Mathlib's `le_liminf_add` for ordered groups.

## Main declarations

* `TauCeti.tendsto_nhds_zero_of_le_enorm_mul`: a quantity dominated near `0` by `‖h‖ₑ` times a
  finite constant vanishes as `h → 0`.
* `ENNReal.tendsto_mul_add_pow_mul_of_tendsto_zero`: `C (b + cᵢ)^k cᵢ → 0` when `cᵢ → 0` and
  `C`, `b` are finite.
* `TauCeti.tendsto_of_le_add_of_le_add`: a family within `wᵢ` of `b` from both sides converges
  to `b` when `wᵢ → 0`.
* `ENNReal.tendsto_of_le_liminf_of_le_div`: a family with lower limit at least `a`, bounded by
  quotients `gᵢ / dᵢ` with `gᵢ → a` and `dᵢ → 1`, converges to `a`.
* `TauCeti.tendsto_ofReal_div_mul_add_mul_enorm_sub`: the bounds
  `ENNReal.ofReal (K / m i) * T + M * ‖s i - a‖ₑ` converge to `ENNReal.ofReal (K / m₀) * T` along
  a filter on which `m i → m₀ > 0` and `s i → a`, for finite `M`.
* `ENNReal.le_liminf_add` and `ENNReal.sum_liminf_le_liminf_sum`: the sum of the lower limits of
  finitely many `ℝ≥0∞`-valued families is at most the lower limit of their sum.
* `ENNReal.le_add_of_forall_one_lt_le_add_mul`: if `a ≤ b + t c` for every `t > 1`, then
  `a ≤ b + c`.
* `ENNReal.tendsto_inv_natCast_add_nhds_zero`: `((k : ℝ≥0∞) + c)⁻¹` converges to `0` as `k → ∞`.
* `ENNReal.le_of_forall_pos_le_add_ofReal_mul`: if `a ≤ b + ε C` for every `ε > 0`, with `C`
  finite, then `a ≤ b`.
* `ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul`: if `a ≤ c ^ k b` for every real `c > 1`, then
  `a ≤ b`.
* `TauCeti.truncated_cost_le_add_of_label_eq`: an `ℝ≥0∞`-valued cost truncated at `M` on a
  rectangle varies by at most `η` between points with the same labels.
* `ENNReal.ofReal_truncateToReal_le`: the truncation `truncateToReal t x` of `x` at `t`, read back
  in `ℝ≥0∞`, is at most `x`.
* `ENNReal.truncateToReal_lt_iff`: below a finite truncation level `t`, with `ε ≤ t.toReal`,
  `truncateToReal t a < ε` exactly when `a < ENNReal.ofReal ε`.
* `ENNReal.truncateToReal_le_of_le_ofReal`: `truncateToReal t a ≤ r` whenever
  `a ≤ ENNReal.ofReal r` and `0 ≤ r`.
* `ENNReal.truncateToReal_lt_toReal_min_iff` and `ENNReal.lt_of_truncateToReal_lt_toReal_min`:
  for finite `t`, `truncateToReal t a < (min ε t).toReal` exactly when `a < min ε t`, so then
  `a < ε`.
* `Continuous.ennreal_toReal`: a continuous `ℝ≥0∞`-valued function that avoids `∞` has continuous
  real projection `fun z ↦ (c z).toReal`.
* `Continuous.exists_forall_le_coe_of_ne_top`: on a compact space, a continuous `ℝ≥0∞`-valued
  function that avoids `∞` is bounded above by a finite `ℝ≥0` constant.
-/

public section

namespace TauCeti

open scoped ENNReal NNReal Topology

variable {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]

/-- A quantity dominated, for `h` near `0`, by `‖h‖ₑ` times a finite constant vanishes as `h → 0`.
This is the form in which a linear modulus of continuity yields the qualitative limit. -/
theorem tendsto_nhds_zero_of_le_enorm_mul {G : E → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hG : ∀ᶠ h in 𝓝 (0 : E), G h ≤ ‖h‖ₑ * C) :
    Filter.Tendsto G (𝓝 0) (𝓝 0) := by
  have h0 : Filter.Tendsto (fun h : E => ‖h‖ₑ) (𝓝 0) (𝓝 0) :=
    continuous_eNorm.tendsto' 0 0 (by simp)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hC)) (.of_forall fun _ => zero_le) hG

/-- In `ℝ≥0∞`, a family that is within `wᵢ` of a fixed value `b` from both sides converges to `b`
when `wᵢ → 0`. -/
theorem tendsto_of_le_add_of_le_add {ι : Type*} {l : Filter ι} {a w : ι → ℝ≥0∞}
    {b : ℝ≥0∞} (hw : Filter.Tendsto w l (nhds 0)) (hle : ∀ᶠ i in l, a i ≤ b + w i)
    (hge : ∀ᶠ i in l, b ≤ a i + w i) : Filter.Tendsto a l (nhds b) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun i ↦ b - w i)
    (h := fun i ↦ b + w i) ?_ ?_ (hge.mono fun i hi ↦ tsub_le_iff_right.2 hi) hle
  · simpa using ENNReal.Tendsto.sub tendsto_const_nhds hw (Or.inr ENNReal.zero_ne_top)
  · simpa using tendsto_const_nhds.add hw

/-- In `ℝ≥0∞`, if `cᵢ → 0` and the constants `C` and `b` are finite, then
`C (b + cᵢ)^k cᵢ → 0`. -/
theorem _root_.ENNReal.tendsto_mul_add_pow_mul_of_tendsto_zero {ι : Type*} {l : Filter ι}
    {c : ι → ℝ≥0∞} (hc : Filter.Tendsto c l (𝓝 0)) {C b : ℝ≥0∞} (hC : C ≠ ∞) (hb : b ≠ ∞)
    (k : ℕ) : Filter.Tendsto (fun i => C * (b + c i) ^ k * c i) l (𝓝 0) := by
  have h₁ : Filter.Tendsto (fun i => C * (b + c i) ^ k) l (𝓝 (C * (b + 0) ^ k)) :=
    ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (tendsto_const_nhds.add hc)) (Or.inr hC)
  have hfin : C * (b + 0) ^ k ≠ ∞ := ENNReal.mul_ne_top hC (ENNReal.pow_ne_top (by simpa))
  simpa using ENNReal.Tendsto.mul h₁ (Or.inr ENNReal.zero_ne_top) hc (Or.inr hfin)

/-- In `ℝ≥0∞`, a family whose lower limit is at least `a` and which is bounded by quotients
`gᵢ / dᵢ`, with `gᵢ → a` and `dᵢ → 1`, converges to `a`. -/
theorem _root_.ENNReal.tendsto_of_le_liminf_of_le_div {ι : Type*} {l : Filter ι}
    {f g d : ι → ℝ≥0∞} {a : ℝ≥0∞} (hg : Filter.Tendsto g l (𝓝 a))
    (hd : Filter.Tendsto d l (𝓝 1)) (hinf : a ≤ Filter.liminf f l)
    (hle : ∀ᶠ i in l, f i ≤ g i / d i) : Filter.Tendsto f l (𝓝 a) := by
  rcases l.eq_or_neBot with rfl | _
  · exact Filter.tendsto_bot
  have hq : Filter.Tendsto (fun i ↦ g i / d i) l (𝓝 a) := by
    simpa using ENNReal.Tendsto.div hg (Or.inr one_ne_zero) hd (Or.inl ENNReal.one_ne_top)
  exact tendsto_of_le_liminf_of_limsup_le hinf
    ((Filter.limsup_le_limsup hle).trans_eq hq.limsup_eq)

/-- The sum of the lower limits of two `ℝ≥0∞`-valued families is at most the lower limit of their
sum. -/
theorem _root_.ENNReal.le_liminf_add {ι : Type*} {l : Filter ι} (u v : ι → ℝ≥0∞) :
    Filter.liminf u l + Filter.liminf v l ≤ Filter.liminf (fun i ↦ u i + v i) l := by
  rcases eq_or_ne (Filter.liminf u l) 0 with hu | hu
  · rw [hu, zero_add]
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun i ↦ le_add_self)
  rcases eq_or_ne (Filter.liminf v l) 0 with hv | hv
  · rw [hv, add_zero]
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun i ↦ le_self_add)
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ := ENNReal.exists_lt_add_of_lt_add hc hu hv
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_lt_of_lt_liminf ha, Filter.eventually_lt_of_lt_liminf hb]
    with i hai hbi
  exact hab.le.trans (add_le_add hai.le hbi.le)

/-- The sum of the lower limits of finitely many `ℝ≥0∞`-valued families is at most the lower
limit of their sum. -/
theorem _root_.ENNReal.sum_liminf_le_liminf_sum {ι κ : Type*} {l : Filter ι} (s : Finset κ)
    (f : κ → ι → ℝ≥0∞) :
    ∑ j ∈ s, Filter.liminf (f j) l ≤ Filter.liminf (fun i ↦ ∑ j ∈ s, f j i) l := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    simp only [Finset.sum_cons]
    exact (add_le_add le_rfl ih).trans (ENNReal.le_liminf_add _ _)

/-- If `a ≤ b + t c` for every factor `t > 1`, then `a ≤ b + c`. This lets a family of estimates
with an arbitrarily small loss factor pass to the sharp estimate. -/
theorem _root_.ENNReal.le_add_of_forall_one_lt_le_add_mul {a b c : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, 1 < t → a ≤ b + t * c) : a ≤ b + c := by
  rcases eq_or_ne c ∞ with rfl | hc
  · simp
  have h1 : Filter.Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (ENNReal.continuous_coe.tendsto 1).mono_left nhdsWithin_le_nhds
  have hlim : Filter.Tendsto (fun t : ℝ≥0 => b + t * c) (𝓝[>] 1) (𝓝 (b + c)) := by
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.mul_const h1 (Or.inr hc))
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall h)

/-- For any `c : ℝ≥0∞`, `((k : ℝ≥0∞) + c)⁻¹` converges to `0` as `k → ∞`. -/
protected theorem _root_.ENNReal.tendsto_inv_natCast_add_nhds_zero (c : ℝ≥0∞) :
    Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ≥0∞) + c)⁻¹) Filter.atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ ↦ zero_le) fun _ ↦ ENNReal.inv_le_inv.mpr le_self_add

/-- If `a ≤ b + ε C` for every `ε > 0`, with `C` finite, then `a ≤ b`. This is the form in which
an approximation with error `ε` against a finite mass `C` passes to the limit. -/
theorem _root_.ENNReal.le_of_forall_pos_le_add_ofReal_mul {a b C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ENNReal.ofReal ε * C) : a ≤ b := by
  have hlim : Filter.Tendsto (fun ε : ℝ => b + ENNReal.ofReal ε * C) (𝓝[>] 0)
      (𝓝 (b + 0 * C)) := by
    refine tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ?_ (Or.inr hC))
    simpa using (ENNReal.tendsto_ofReal (Filter.tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
      nhdsWithin_le_nhds
  simpa using ge_of_tendsto hlim (eventually_nhdsWithin_of_forall h)

/-- If `a ≤ c ^ k b` for every real `c > 1`, then `a ≤ b`. This lets a family of estimates
with a loss factor `c ^ k` that may be taken arbitrarily close to `1` pass to the sharp
estimate. -/
theorem _root_.ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul (k : ℕ) {a b : ℝ≥0∞}
    (h : ∀ c : ℝ, 1 < c → a ≤ ENNReal.ofReal c ^ k * b) : a ≤ b := by
  have hlim : Filter.Tendsto (fun c : ℝ ↦ ENNReal.ofReal c ^ k * b) (𝓝[>] 1) (𝓝 b) := by
    have := ENNReal.Tendsto.mul_const (b := b)
      (ENNReal.Tendsto.pow (n := k) (ENNReal.continuous_ofReal.tendsto 1)) (Or.inl (by simp))
    simpa using this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall h)

/-- The cost truncated at `M` on a rectangle `K ×ˢ L` and equal to `M` off it varies by at most `η`
between points with the same labels. Here the labels `p` and `q` determine membership in `K` and
`L`, points of `K` (resp. `L`) with the same label are `ρ`-close, and the cost varies by less than
`η` between `ρ`-close points of the rectangle. -/
theorem truncated_cost_le_add_of_label_eq {X Y ι κ : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : Set X} {L : Set Y}
    {p : X → ι} {q : Y → κ} {c : X × Y → ℝ≥0} {c' : X × Y → ℝ≥0∞} {M : ℝ≥0∞} {ρ : ℝ} {η : ℝ≥0}
    [∀ z, Decidable (z ∈ K ×ˢ L)]
    (hc' : ∀ z, c' z = if z ∈ K ×ˢ L then min (c z : ℝ≥0∞) M else M)
    (hxK : ∀ x x', p x = p x' → (x ∈ K ↔ x' ∈ K)) (hyL : ∀ y y', q y = q y' → (y ∈ L ↔ y' ∈ L))
    (hpρ : ∀ x ∈ K, ∀ x' ∈ K, p x = p x' → dist x x' < ρ)
    (hqρ : ∀ y ∈ L, ∀ y' ∈ L, q y = q y' → dist y y' < ρ)
    (hcρ : ∀ z ∈ K ×ˢ L, ∀ z' ∈ K ×ˢ L, dist z z' < ρ → dist (c z) (c z') < η) :
    ∀ x x' y y', p x = p x' → q y = q y' → c' (x, y) ≤ c' (x', y') + η := by
  intro x x' y y' hpx hqy
  replace hxK := hxK x x' hpx
  replace hyL := hyL y y' hqy
  by_cases hxy : x ∈ K ∧ y ∈ L
  · have hx' := hxK.1 hxy.1
    have hy' := hyL.1 hxy.2
    have hd : dist (x, y) (x', y') < ρ := by
      rw [Prod.dist_eq]
      exact max_lt (hpρ x hxy.1 x' hx' hpx) (hqρ y hxy.2 y' hy' hqy)
    have hcd := hcρ (x, y) ⟨hxy.1, hxy.2⟩ (x', y') ⟨hx', hy'⟩ hd
    rw [NNReal.dist_eq] at hcd
    have h1 : (c (x, y) : ℝ≥0∞) ≤ c (x', y') + η := by
      rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_add]
      linarith [(abs_lt.1 hcd).2]
    rw [hc', hc', ite_eq_left (Set.mk_mem_prod hxy.1 hxy.2), ite_eq_left (Set.mk_mem_prod hx' hy'),
      ← min_add_add_right]
    exact min_le_min h1 le_self_add
  · have hxy' : ¬(x' ∈ K ∧ y' ∈ L) := by rwa [← hxK, ← hyL]
    rw [hc', hc', ite_eq_right (by simpa using hxy), ite_eq_right (by simpa using hxy')]
    exact le_self_add

/-- The bounds `ENNReal.ofReal (K / m i) * T + M * ‖s i - a‖ₑ` converge to
`ENNReal.ofReal (K / m₀) * T` along a filter on which `m i → m₀ > 0` and `s i → a`, for finite
`M`. The real constant `K` may be negative; the quotients are truncated at `0` by
`ENNReal.ofReal`. -/
theorem tendsto_ofReal_div_mul_add_mul_enorm_sub {ι F : Type*} [NormedAddCommGroup F]
    {l : Filter ι} {K m₀ : ℝ} {a : F} {m : ι → ℝ} {s : ι → F} {T M : ℝ≥0∞} (hm₀ : 0 < m₀)
    (hm : Filter.Tendsto m l (𝓝 m₀)) (hs : Filter.Tendsto s l (𝓝 a)) (hM : M ≠ ∞) :
    Filter.Tendsto (fun i => ENNReal.ofReal (K / m i) * T + M * ‖s i - a‖ₑ) l
      (𝓝 (ENNReal.ofReal (K / m₀) * T)) := by
  have h0 : Filter.Tendsto (fun i ↦ s i - a) l (𝓝 0) := by simpa using hs.sub_const a
  have h1 : Filter.Tendsto (fun i => ENNReal.ofReal (K / m i) * T) l
      (𝓝 (ENNReal.ofReal (K / m₀) * T)) := by
    rcases le_or_gt K 0 with hK | hK
    · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hK hm₀.le), zero_mul]
      refine tendsto_const_nhds.congr' ((hm.eventually (lt_mem_nhds hm₀)).mono fun i hi ↦ ?_)
      beta_reduce
      rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hK hi.le), zero_mul]
    refine ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal (tendsto_const_nhds.div hm hm₀.ne')) (Or.inl ?_)
    exact (ENNReal.ofReal_pos.2 (div_pos hK hm₀)).ne'
  have h2 : Filter.Tendsto (fun i => M * ‖s i - a‖ₑ) l (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto (0 : F)).comp h0) (Or.inr hM))
  simpa using h1.add h2

/-- The truncation `truncateToReal t x = (min t x).toReal` of `x` at `t`, read back in `ℝ≥0∞`, is
at most `x`. -/
theorem _root_.ENNReal.ofReal_truncateToReal_le (t x : ℝ≥0∞) :
    ENNReal.ofReal (ENNReal.truncateToReal t x) ≤ x := by
  rw [ENNReal.truncateToReal]
  exact ENNReal.ofReal_toReal_le.trans (min_le_right t x)

/-- Below a finite truncation level `t`, the truncated real cast of `a` is less than `ε` exactly
when `a` is less than `ε`. -/
theorem _root_.ENNReal.truncateToReal_lt_iff {t a : ℝ≥0∞} {ε : ℝ} (ht : t ≠ ∞)
    (hε : ε ≤ t.toReal) : ENNReal.truncateToReal t a < ε ↔ a < ENNReal.ofReal ε := by
  have hεt : ENNReal.ofReal ε ≤ t := ENNReal.ofReal_le_of_le_toReal hε
  rw [ENNReal.truncateToReal, ← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (min_lt_of_left_lt ht.lt_top).ne, min_lt_iff, or_iff_right hεt.not_gt]

/-- For `0 ≤ r`, the truncated real cast of `a` is at most `r` whenever `a ≤ ENNReal.ofReal r`. -/
theorem _root_.ENNReal.truncateToReal_le_of_le_ofReal {t a : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    (h : a ≤ ENNReal.ofReal r) : ENNReal.truncateToReal t a ≤ r := by
  rw [ENNReal.truncateToReal, ← ENNReal.toReal_ofReal hr]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_right _ _).trans h)

/-- Below a finite truncation level `t`, the truncated real cast of `a` is less than the real cast
of `min ε t` exactly when `a` is less than `min ε t`. -/
theorem _root_.ENNReal.truncateToReal_lt_toReal_min_iff {t a : ℝ≥0∞} (ht : t ≠ ∞) (ε : ℝ≥0∞) :
    ENNReal.truncateToReal t a < (min ε t).toReal ↔ a < min ε t := by
  rw [ENNReal.truncateToReal_lt_iff ht (ENNReal.toReal_mono ht (min_le_right _ _)),
    ENNReal.ofReal_toReal (min_lt_of_right_lt ht.lt_top).ne]

/-- If `a` has truncated real cast less than the real cast of `min ε t` for a finite truncation
level `t`, then `a` is less than `ε`. -/
theorem _root_.ENNReal.lt_of_truncateToReal_lt_toReal_min {t a ε : ℝ≥0∞} (ht : t ≠ ∞)
    (h : ENNReal.truncateToReal t a < (min ε t).toReal) : a < ε :=
  ((ENNReal.truncateToReal_lt_toReal_min_iff ht ε).1 h).trans_le (min_le_left _ _)

/-- A continuous `ℝ≥0∞`-valued function that avoids `∞` has continuous real projection
`fun z ↦ (c z).toReal`. -/
theorem _root_.Continuous.ennreal_toReal {Z : Type*} [TopologicalSpace Z] {c : Z → ℝ≥0∞}
    (hc : Continuous c) (hfin : ∀ z, c z ≠ ∞) : Continuous fun z ↦ (c z).toReal :=
  ENNReal.continuousOn_toReal.comp_continuous hc hfin

/-- On a compact space, a continuous `ℝ≥0∞`-valued function that avoids `∞` is bounded above by a
finite `ℝ≥0` constant. -/
theorem _root_.Continuous.exists_forall_le_coe_of_ne_top {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] {c : Z → ℝ≥0∞} (hc : Continuous c) (hfin : ∀ z, c z ≠ ∞) :
    ∃ B : ℝ≥0, ∀ z, c z ≤ B := by
  obtain ⟨M, hM⟩ := (isCompact_range (hc.ennreal_toReal hfin)).bddAbove
  refine ⟨Real.toNNReal M, fun z ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal (hfin z), ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal ((hM (Set.mem_range_self z)).trans (Real.le_coe_toNNReal M))

end TauCeti
