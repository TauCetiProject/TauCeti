/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Data.ENNReal.Inv

/-!
# Limits of `ℝ≥0∞`-valued functions

This file collects squeeze arguments for functions valued in `ℝ≥0∞`, where the usual
subtraction-based estimates are unavailable, and the superadditivity of the lower limit of
finitely many `ℝ≥0∞`-valued families.

## Main declarations

* `TauCeti.tendsto_nhds_zero_of_le_enorm_mul`: a quantity dominated near `0` by `‖h‖ₑ` times a
  finite constant vanishes as `h → 0`.
* `ENNReal.tendsto_pow_nhds_zero_iff`: `uᵢ ^ n → 0` if and only if `uᵢ → 0`, for `n ≠ 0`.
* `ENNReal.tendsto_mul_add_pow_mul_of_tendsto_zero`: `C (b + cᵢ)^k cᵢ → 0` when `cᵢ → 0` and
  `C`, `b` are finite.
* `TauCeti.tendsto_of_le_add_of_le_add`: a family within `wᵢ` of `b` from both sides converges
  to `b` when `wᵢ → 0`.
* `ENNReal.tendsto_prod_nhds_zero_of_le_add`: a function of `(i, j)` bounded by `bᵢ + cⱼ`, with
  `bᵢ → 0` and `cⱼ → 0`, tends to `0` along the product filter.
* `TauCeti.tendsto_of_eventually_le_add_tsub_iInf`: consistency from an oracle inequality; a
  family bounded below by `t` and above by `t + ((A h + ρ h i) - ⨅ A)` for every `h`, with
  `ρ h i → 0` for each fixed `h`, converges to `t`.
* `ENNReal.tendsto_of_le_liminf_of_le_div`: a family with lower limit at least `a`, bounded by
  quotients `gᵢ / dᵢ` with `gᵢ → a` and `dᵢ → 1`, converges to `a`.
* `ENNReal.tendsto_of_le_liminf_of_le_liminf_of_add_eq`: if `aᵢ + bᵢ = cᵢ` with `cᵢ → a₀ + b₀`
  finite, and `a₀`, `b₀` bound the lower limits of `a` and `b`, then `aᵢ → a₀`.
* `ENNReal.tendsto_of_eventually_le_mul_and_le_mul`: a convergent family controls a second
  family under reciprocal multiplicative bounds whose factor tends to one.
* `ENNReal.continuousOn_of_le_mul`: reciprocal bounds between values imply continuity
  when the real distortion factors tend to one.
* `ENNReal.tendsto_of_eventually_mul_bounds`: two-sided bounds at nearby arguments give convergence
  as the distortion factor tends to one.
* `TauCeti.tendsto_ofReal_div_mul_add_mul_enorm_sub`: the bounds
  `ENNReal.ofReal (K / m i) * T + M * ‖s i - a‖ₑ` converge to `ENNReal.ofReal (K / m₀) * T` along
  a filter on which `m i → m₀ > 0` and `s i → a`, for finite `M`.
* `ENNReal.sum_liminf_le_liminf_sum`: the sum of the lower limits of finitely many `ℝ≥0∞`-valued
  families is at most the lower limit of their sum, extending Mathlib's `ENNReal.le_liminf_add`.
* `ENNReal.limsup_div_pow_le_of_eventually_le_comp_add`: a fixed argument shift does not affect
  comparison of upper limits after normalization by a power.
* `ENNReal.le_add_of_forall_one_lt_le_add_mul`: if `a ≤ b + t c` for every `t > 1`, then
  `a ≤ b + c`.
* `ENNReal.tendsto_inv_natCast_add_nhds_zero`: `((k : ℝ≥0∞) + c)⁻¹` converges to `0` as `k → ∞`.
* `ENNReal.exists_seq_add_eq_one_tendsto_one_zero`: sequences of weights `a n + b n = 1` with
  `a n → 1` and `b n → 0`, where `a n ≥ 1 / 2` and `b n ≠ 0`.
* `ENNReal.tendsto_const_div_atTop_nhds_zero_nat`: `c / n → 0` for finite `c`.
* `ENNReal.le_of_forall_pos_le_add_ofReal_mul`: if `a ≤ b + ε C` for every `ε > 0`, with `C`
  finite, then `a ≤ b`.
* `ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul`: if `a ≤ c ^ k b` for every real `c > 1`, then
  `a ≤ b`.
* `ENNReal.le_ofReal_mul_of_isGLB`: if `a ≤ ofReal x * C` for every `x` in a set of reals with
  greatest lower bound `M`, with `C` finite, then `a ≤ ofReal M * C`.
* `TauCeti.truncated_cost_le_add_of_label_eq`: an `ℝ≥0∞`-valued cost truncated at `M` on a
  rectangle varies by at most `η` between points with the same labels.
* `ENNReal.ofReal_truncateToReal_le`: the truncation `truncateToReal t x` of `x` at `t`, read back
  in `ℝ≥0∞`, is at most `x`.
* `Continuous.ennreal_toReal`: a continuous `ℝ≥0∞`-valued function that avoids `∞` has continuous
  real projection `fun z ↦ (c z).toReal`.
* `Continuous.exists_forall_le_coe_of_ne_top`: on a compact space, a continuous `ℝ≥0∞`-valued
  function that avoids `∞` is bounded above by a finite `ℝ≥0` constant.
* `Filter.Tendsto.ofReal_sub_le_liminf`: if `v → y` and `u` is eventually below each number above
  `x`, then `(y - x)⁺ ≤ liminf (v - u)⁺`.
* `Filter.Tendsto.limsup_eq_of_liminf_ofReal_sub_le`: if moreover `x ≤ y` and
  `liminf (v - u)⁺ ≤ y - x`, then `limsup u = x`.
* `ContinuousOn.ennreal_ofReal_comp_toReal`: `x ↦ ENNReal.ofReal (φ x.toReal)` is continuous on
  `(0, ∞)` if `φ` is.
* `ENNReal.iInf_eventually_le_eq_limsup` and `ENNReal.iInf_frequently_le_eq_liminf`: the infimum
  of `d : ℝ≥0` eventually (respectively frequently) bounding `f : α → ℝ≥0∞` is `limsup f`
  (respectively `liminf f`).

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Corollary 44.1.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

namespace TauCeti

open scoped ENNReal NNReal Topology

open Filter in
/-- An eventual bound by a fixed translate gives a bound on upper limits after division by
the same power of the argument. -/
theorem _root_.ENNReal.limsup_div_pow_le_of_eventually_le_comp_add {u v : ℝ → ℝ≥0∞} {c : ℝ}
    (n : ℕ) (h : ∀ᶠ r in atTop, u r ≤ v (r + c)) :
    limsup (fun r ↦ u r / ENNReal.ofReal r ^ n) atTop ≤
      limsup (fun r ↦ v r / ENNReal.ofReal r ^ n) atTop := by
  let f (r : ℝ) := v r / ENNReal.ofReal r ^ n
  let w (r : ℝ) := ENNReal.ofReal ((1 + c / r) ^ n)
  have hw : Tendsto w atTop (𝓝 1) := by
    have hd := (tendsto_id : Tendsto (fun r : ℝ ↦ r) atTop atTop).const_div_atTop c
    simpa only [w, id_eq, add_zero, one_pow, ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal ((hd.const_add 1).pow n)
  have hs : limsup (f ∘ (· + c)) atTop = limsup f atTop := by
    rw [limsup_comp, map_add_atTop_eq]
  have hle : ∀ᶠ r : ℝ in atTop, u r / ENNReal.ofReal r ^ n ≤ f (r + c) * w r := by
    filter_upwards [h, eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-c)] with r hr hr0 hrc
    have hp : 0 < r + c := by linarith
    have hden : ENNReal.ofReal (r + c) ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hp).ne'
    calc
      _ ≤ v (r + c) / ENNReal.ofReal r ^ n := by gcongr
      _ = f (r + c) * w r := by
        dsimp only [f, w]
        rw [one_add_div hr0.ne', div_pow, ENNReal.ofReal_div_of_pos (pow_pos hr0 _),
          ENNReal.ofReal_pow hp.le, ENNReal.ofReal_pow hr0.le,
          ENNReal.div_mul_div_cancel hden (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine (limsup_le_limsup hle).trans ?_
  have hb : limsup (fun r ↦ (f ∘ (· + c)) r * w r) atTop ≤ _ :=
    ENNReal.limsup_mul_le' (u := f ∘ (· + c)) (v := w) (f := atTop)
      (Or.inr (hw.limsup_eq.trans_ne ENNReal.one_ne_top))
      (Or.inr (hw.limsup_eq.trans_ne one_ne_zero))
  rw [hw.limsup_eq, mul_one, hs] at hb
  simpa only [f, Function.comp_def] using hb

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

/-- For `n ≠ 0`, the powers `uᵢ ^ n` of a family in `[0, ∞]` tend to `0` if and only if the family
tends to `0`. -/
theorem _root_.ENNReal.tendsto_pow_nhds_zero_iff {ι : Type*} {l : Filter ι} {u : ι → ℝ≥0∞} {n : ℕ}
    (hn : n ≠ 0) :
    Filter.Tendsto (fun i ↦ u i ^ n) l (𝓝 0) ↔ Filter.Tendsto u l (𝓝 0) := by
  have h : Filter.Tendsto u l (𝓝 0) ↔ Filter.Tendsto (fun i ↦ u i ^ n) l (𝓝 (0 ^ n)) :=
    (ENNReal.powOrderIso n hn).toHomeomorph.isEmbedding.tendsto_nhds_iff
  rw [h, zero_pow hn]

/-- In `ℝ≥0∞`, a family that is within `wᵢ` of a fixed value `b` from both sides converges to `b`
when `wᵢ → 0`. -/
theorem tendsto_of_le_add_of_le_add {ι : Type*} {l : Filter ι} {a w : ι → ℝ≥0∞}
    {b : ℝ≥0∞} (hw : Filter.Tendsto w l (nhds 0)) (hle : ∀ᶠ i in l, a i ≤ b + w i)
    (hge : ∀ᶠ i in l, b ≤ a i + w i) : Filter.Tendsto a l (nhds b) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun i ↦ b - w i)
    (h := fun i ↦ b + w i) ?_ ?_ (hge.mono fun i hi ↦ tsub_le_iff_right.2 hi) hle
  · simpa using ENNReal.Tendsto.sub tendsto_const_nhds hw (Or.inr ENNReal.zero_ne_top)
  · simpa using tendsto_const_nhds.add hw

open Filter in
/-- A squeeze argument in two variables: a function of a pair `(i, j)` which is eventually at most
`b i + c j`, where `b` tends to `0` along `l` and `c` tends to `0` along `l'`, tends to `0` along
the product filter. -/
theorem _root_.ENNReal.tendsto_prod_nhds_zero_of_le_add {ι κ : Type*} {l : Filter ι} {l' : Filter κ}
    {F : ι × κ → ℝ≥0∞} {b : ι → ℝ≥0∞} {c : κ → ℝ≥0∞} (hb : Tendsto b l (𝓝 0))
    (hc : Tendsto c l' (𝓝 0)) (hF : ∀ᶠ q in l ×ˢ l', F q ≤ b q.1 + c q.2) :
    Tendsto F (l ×ˢ l') (𝓝 0) := by
  have h : Tendsto (fun q : ι × κ ↦ b q.1 + c q.2) (l ×ˢ l') (𝓝 0) := by
    simpa using (hb.comp tendsto_fst).add (hc.comp tendsto_snd)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ ↦ zero_le) hF

open Filter in
/-- **Consistency from an oracle inequality**, for general error terms. Let `e i ≥ t` (eventually
along `l`). Suppose that for every comparison element `h`, eventually along `l`,
`e i ≤ t + ((A h + ρ h i) - ⨅ A)`, where the error term `ρ h i` tends to `0` along `l` for this
fixed `h`. Then `e i → t`. When `⨅ A` is finite, the bound says that `e i` exceeds `t` by at most
the approximation error `A h - ⨅ A` of `h` plus `ρ h i`.

The least value `⨅ A` may be `∞`; then every `A h` is `∞`, the truncated difference vanishes,
and the hypothesis reads `e i ≤ t`. -/
theorem tendsto_of_eventually_le_add_tsub_iInf {ι T : Type*} [Nonempty T] {l : Filter ι}
    {e : ι → ℝ≥0∞} {t : ℝ≥0∞} (A : T → ℝ≥0∞) {ρ : T → ι → ℝ≥0∞}
    (hρ : ∀ h, Tendsto (ρ h) l (𝓝 0)) (hle : ∀ᶠ i in l, t ≤ e i)
    (hup : ∀ h, ∀ᶠ i in l, e i ≤ t + (A h + ρ h i - ⨅ h', A h')) :
    Tendsto e l (𝓝 t) := by
  refine ENNReal.tendsto_nhds_of_Icc fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- A comparison element whose approximation error is at most `ε / 2`.
  obtain ⟨h, hh⟩ : ∃ h, A h ≤ (⨅ h', A h') + ε / 2 := by
    rcases eq_or_ne (⨅ h', A h') ∞ with htop | hfin
    · exact ⟨Classical.arbitrary T, by simp [htop]⟩
    · obtain ⟨h, hh⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right hfin hε2.ne')
      exact ⟨h, hh.le⟩
  filter_upwards [hle, hup h, (hρ h).eventually (gt_mem_nhds hε2)] with i hlei hupi hρi
  refine ⟨tsub_le_self.trans hlei, hupi.trans ?_⟩
  gcongr
  rw [tsub_le_iff_left]
  calc A h + ρ h i ≤ ((⨅ h', A h') + ε / 2) + ε / 2 := add_le_add hh hρi.le
    _ = (⨅ h', A h') + ε := by rw [add_assoc, ENNReal.add_halves]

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

open Filter in
/-- In `ℝ≥0∞`, if `aᵢ + bᵢ = cᵢ` with `cᵢ → a₀ + b₀ < ∞`, while `a₀ ≤ liminf a` and
`b₀ ≤ liminf b`, then `aᵢ → a₀`: neither lower bound can be strict in the limit. -/
theorem _root_.ENNReal.tendsto_of_le_liminf_of_le_liminf_of_add_eq {ι : Type*} {l : Filter ι}
    {a b c : ι → ℝ≥0∞} {a₀ b₀ : ℝ≥0∞}
    (habc : ∀ i, a i + b i = c i) (hc : Tendsto c l (𝓝 (a₀ + b₀))) (hfin : a₀ + b₀ ≠ ∞)
    (ha : a₀ ≤ liminf a l) (hb : b₀ ≤ liminf b l) : Tendsto a l (𝓝 a₀) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  refine tendsto_of_le_liminf_of_limsup_le ha ?_
  have hb₀ : b₀ ≠ ∞ := ne_top_of_le_ne_top hfin le_add_self
  have hc0 : Tendsto (fun i ↦ c i - (a₀ + b₀)) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.sub hc (tendsto_const_nhds (x := a₀ + b₀)) (.inl hfin)
  calc limsup a l
      ≤ limsup ((fun i ↦ c i - (a₀ + b₀)) + fun i ↦ (a₀ + b₀) - b i) l := by
        -- Eventually `c i` is finite, so `a i = c i - b i`.
        refine limsup_le_limsup ?_
        filter_upwards [hc.eventually_lt_const (lt_top_iff_ne_top.2 hfin)] with i hi
        have hbi : b i ≠ ∞ := ne_top_of_le_ne_top (habc i ▸ hi.ne) le_add_self
        exact (ENNReal.le_sub_of_add_le_right hbi (habc i).le).trans tsub_le_tsub_add_tsub
    _ ≤ limsup (fun i ↦ c i - (a₀ + b₀)) l + limsup (fun i ↦ (a₀ + b₀) - b i) l :=
        ENNReal.limsup_add_le _ _
    _ ≤ a₀ := by
        rw [hc0.limsup_eq, zero_add, ENNReal.limsup_const_sub _ _ hfin]
        exact (tsub_le_tsub_left hb _).trans (ENNReal.add_sub_cancel_right hb₀).le

/-- If two extended nonnegative families bound each other up to a factor tending to one,
convergence of one implies convergence of the other to the same value. -/
theorem _root_.ENNReal.tendsto_of_eventually_le_mul_and_le_mul {ι : Type*} {l : Filter ι}
    {f g c : ι → ℝ≥0∞} {a : ℝ≥0∞} (hg : Filter.Tendsto g l (𝓝 a))
    (hc : Filter.Tendsto c l (𝓝 1))
    (h : ∀ᶠ i in l, f i ≤ c i * g i ∧ g i ≤ c i * f i) :
    Filter.Tendsto f l (𝓝 a) := by
  have hlo : Filter.Tendsto (fun i ↦ g i / c i) l (𝓝 a) := by
    simpa using ENNReal.Tendsto.div hg (Or.inr one_ne_zero) hc (Or.inl ENNReal.one_ne_top)
  have hhi : Filter.Tendsto (fun i ↦ c i * g i) l (𝓝 a) := by
    simpa using ENNReal.Tendsto.mul hc (Or.inl one_ne_zero) hg (Or.inr ENNReal.one_ne_top)
  refine hlo.squeeze' hhi ?_ (h.mono fun _ hi ↦ hi.1)
  filter_upwards [h, hc.eventually_const_lt zero_lt_one,
    hc.eventually_lt_const ENNReal.one_lt_top] with i hi hi₀ hi₁
  exact (ENNReal.div_le_iff' hi₀.ne' hi₁.ne).2 hi.2

/-- An extended nonnegative function is continuous on a set if reciprocal multiplicative
bounds hold between its values and the real comparison factors tend to one. -/
theorem _root_.ENNReal.continuousOn_of_le_mul {A : Type*} [TopologicalSpace A]
    {W : A → ℝ≥0∞} {S : Set A} {c : A → A → ℝ}
    (hc : ∀ s ∈ S, Filter.Tendsto (c s) (𝓝[S] s) (𝓝 1))
    (hW : ∀ s ∈ S, ∀ t ∈ S,
      W t ≤ ENNReal.ofReal (c s t) * W s ∧ W s ≤ ENNReal.ofReal (c s t) * W t) :
    ContinuousOn W S := by
  intro s hs
  have hlim : Filter.Tendsto (fun t ↦ ENNReal.ofReal (c s t)) (𝓝[S] s) (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp (hc s hs)
  refine ENNReal.tendsto_of_eventually_le_mul_and_le_mul tendsto_const_nhds hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hW s hs t ht

/-- Two-sided bounds at nearby arguments `c * r` and `r / c`, with distortion `c ^ n`,
imply convergence to `V r` when `V` is continuous there and `c` tends to one from above. -/
theorem _root_.ENNReal.tendsto_of_eventually_mul_bounds
    {A : Type*} {l : Filter A} {f : A → ℝ≥0∞} {r : ℝ}
    (V : ℝ → ℝ≥0∞) (n : ℕ) (hV : ContinuousAt V r)
    (hbounds : ∀ᶠ c : ℝ in 𝓝[>] 1, ∀ᶠ a in l,
      f a ≤ ENNReal.ofReal c ^ n * V (c * r) ∧
        V (r / c) ≤ ENNReal.ofReal c ^ n * f a) :
    Filter.Tendsto f l (𝓝 (V r)) := by
  have hpower : Filter.Tendsto (fun c : ℝ ↦ ENNReal.ofReal c ^ n) (𝓝 1) (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one, one_pow] using
      ((ENNReal.continuous_pow n).comp ENNReal.continuous_ofReal).tendsto 1
  have hmul : Filter.Tendsto (fun c : ℝ ↦ c * r) (𝓝 1) (𝓝 r) := by
    have h : ContinuousAt (fun c : ℝ ↦ c * r) 1 := by fun_prop
    simpa only [one_mul] using h.tendsto
  have hdiv : Filter.Tendsto (fun c : ℝ ↦ r / c) (𝓝 1) (𝓝 r) := by
    have h : ContinuousAt (fun c : ℝ ↦ r / c) 1 := by fun_prop (disch := norm_num)
    simpa only [div_one] using h.tendsto
  have hU : Filter.Tendsto (fun c : ℝ ↦ ENNReal.ofReal c ^ n * V (c * r))
      (𝓝 1) (𝓝 (V r)) := by
    simpa using ENNReal.Tendsto.mul hpower (Or.inl one_ne_zero)
      (hV.tendsto.comp hmul) (Or.inr ENNReal.one_ne_top)
  have hL : Filter.Tendsto (fun c : ℝ ↦ V (r / c) / ENNReal.ofReal c ^ n)
      (𝓝 1) (𝓝 (V r)) := by
    simpa using ENNReal.Tendsto.div (hV.tendsto.comp hdiv) (Or.inr one_ne_zero)
      hpower (Or.inl ENNReal.one_ne_top)
  have hc : ∀ᶠ c : ℝ in 𝓝[>] 1, 1 < c := self_mem_nhdsWithin
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨c, hc, hbc, hbound⟩ :=
      (hc.and (((hL.eventually_const_lt hb).filter_mono nhdsWithin_le_nhds).and hbounds)).exists
    filter_upwards [hbound] with a ha
    exact hbc.trans_le ((ENNReal.div_le_iff'
      (pow_ne_zero n (ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans hc)))
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).2 ha.2)
  · intro b hb
    obtain ⟨c, hcb, hbound⟩ :=
      (((hU.eventually_lt_const hb).filter_mono nhdsWithin_le_nhds).and hbounds).exists
    filter_upwards [hbound] with a ha
    exact ha.1.trans_lt hcb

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

/-- There are weights `a n` and `b n` of sum `1` for convex combinations, such that `a n` converges
to `1` and `b n` converges to `0`, with `a n` at least `1 / 2` and `b n` nonzero. -/
theorem _root_.ENNReal.exists_seq_add_eq_one_tendsto_one_zero :
    ∃ a b : ℕ → ℝ≥0∞, (∀ n, 2⁻¹ ≤ a n) ∧ (∀ n, b n ≠ 0) ∧ (∀ n, a n + b n = 1) ∧
      Filter.Tendsto a Filter.atTop (𝓝 1) ∧ Filter.Tendsto b Filter.atTop (𝓝 0) := by
  have hb := ENNReal.tendsto_inv_natCast_add_nhds_zero 2
  have hle (n : ℕ) : ((n : ℝ≥0∞) + 2)⁻¹ ≤ 2⁻¹ := ENNReal.inv_le_inv.2 le_add_self
  refine ⟨fun n ↦ 1 - ((n : ℝ≥0∞) + 2)⁻¹, fun n ↦ ((n : ℝ≥0∞) + 2)⁻¹, fun n ↦ ?_, fun n ↦ by simp,
    fun n ↦ tsub_add_cancel_of_le ((hle n).trans (by simp)), ?_, hb⟩
  · exact ENNReal.one_sub_inv_two.symm.trans_le (tsub_le_tsub_left (hle n) 1)
  · simpa using ENNReal.Tendsto.sub tendsto_const_nhds hb (.inl ENNReal.one_ne_top)

/-- For finite `c`, the sequence `c / n` tends to `0` in `ℝ≥0∞`. -/
theorem _root_.ENNReal.tendsto_const_div_atTop_nhds_zero_nat {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Filter.Tendsto (fun n : ℕ ↦ c / n) Filter.atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hc)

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

/-- If `a ≤ ofReal x * C` for every `x` in a set `S` of reals with greatest lower bound `M`, with
`C` finite, then `a ≤ ofReal M * C`: the map `x ↦ ofReal x * C` is monotone and continuous, so it
sends the infimum of `S` to the infimum of the image. This passes a family of estimates indexed
by a parameter, such as a scale, to the infimum of their constants. -/
theorem _root_.ENNReal.le_ofReal_mul_of_isGLB {S : Set ℝ} {M : ℝ} {a C : ℝ≥0∞} (hC : C ≠ ∞)
    (hM : IsGLB S M) (h : ∀ x ∈ S, a ≤ ENNReal.ofReal x * C) : a ≤ ENNReal.ofReal M * C := by
  refine (hM.isGLB_of_tendsto (f := fun x => ENNReal.ofReal x * C)
    (fun _ _ _ _ hxy => mul_le_mul_left (ENNReal.ofReal_mono hxy) C) hM.nonempty
    ((((ENNReal.continuous_mul_const hC).comp ENNReal.continuous_ofReal).tendsto M).mono_left
      nhdsWithin_le_nhds)).2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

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

/-- If `v` converges to `y` and `u` is eventually below each number above `x`, then `(y - x)⁺`
bounds from below the lower limit of `(v - u)⁺`. -/
theorem _root_.Filter.Tendsto.ofReal_sub_le_liminf {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    {x y : ℝ} (hv : Filter.Tendsto v l (𝓝 y)) (hu : ∀ c > x, ∀ᶠ i in l, u i < c) :
    ENNReal.ofReal (y - x) ≤ Filter.liminf (fun i ↦ ENNReal.ofReal (v i - u i)) l := by
  refine (Filter.le_liminf_iff').2 fun c hc ↦ ?_
  lift c to ℝ≥0 using hc.ne_top
  rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal] at hc
  filter_upwards [hu (x + (y - x - c) / 2) (by linarith),
    hv.eventually_const_lt (show y - (y - x - c) / 2 < y by linarith)] with i h1 h2
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- If `v` converges to `y ≥ x`, if `u` is eventually below each number above `x`, and if the
lower limit of `(v - u)⁺` is at most `y - x`, then the upper limit of `u` is `x`. -/
theorem _root_.Filter.Tendsto.limsup_eq_of_liminf_ofReal_sub_le {ι : Type*} {l : Filter ι}
    {u v : ι → ℝ} {x y : ℝ} (hv : Filter.Tendsto v l (𝓝 y)) (hxy : x ≤ y)
    (hu : ∀ c > x, ∀ᶠ i in l, u i < c)
    (h : Filter.liminf (fun i ↦ ENNReal.ofReal (v i - u i)) l ≤ ENNReal.ofReal (y - x)) :
    Filter.limsup u l = x := by
  have hfreq (c : ℝ) (hc : c < x) : ∃ᶠ i in l, c ≤ u i := by
    -- Otherwise the lower limit of `(v - u)⁺` is at least `y - c > y - x`.
    refine fun hlt ↦ (((hv.ofReal_sub_le_liminf fun c' hc' ↦
      hlt.mono fun i hi ↦ (not_le.1 hi).trans hc').trans h).not_gt ?_)
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) l u :=
    ⟨x + 1, (hu _ (lt_add_one _)).mono fun _ ↦ le_of_lt⟩
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) l u := .of_frequently_ge (hfreq _ (sub_one_lt _))
  exact le_antisymm ((Filter.limsup_le_iff hcob hbdd).2 hu)
    ((Filter.le_limsup_iff' hcob hbdd).2 hfreq)

/-- If `φ : ℝ → ℝ` is continuous on `(0, ∞)`, then so is its positive part, as a function on
`ℝ≥0∞`. -/
theorem _root_.ContinuousOn.ennreal_ofReal_comp_toReal {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Ioi 0)) :
    ContinuousOn (fun x : ℝ≥0∞ ↦ ENNReal.ofReal (φ x.toReal)) (Set.Ioo 0 ∞) :=
  ENNReal.continuous_ofReal.comp_continuousOn (hφ.comp
    (ENNReal.continuousOn_toReal.mono fun _ hx ↦ hx.2.ne)
    fun _ hx ↦ ENNReal.toReal_pos hx.1.ne' hx.2.ne)

/-- The infimum of exponents `d : ℝ≥0` that eventually bound `f : α → ℝ≥0∞` along `l` equals
`limsup f l`. -/
theorem _root_.ENNReal.iInf_eventually_le_eq_limsup {α : Type*} (f : α → ℝ≥0∞) (l : Filter α) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l, f a ≤ d), (d : ℝ≥0∞)) = Filter.limsup f l := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd => ?_
    exact iInf₂_le d ((Filter.eventually_lt_of_limsup_lt hd).mono fun _ h => h.le)
  · exact le_iInf₂ fun _ hd => Filter.limsup_le_of_le (by isBoundedDefault) hd

/-- The infimum of exponents `d : ℝ≥0` that frequently bound `f : α → ℝ≥0∞` along `l` equals
`liminf f l`. -/
theorem _root_.ENNReal.iInf_frequently_le_eq_liminf {α : Type*} (f : α → ℝ≥0∞) (l : Filter α) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l, f a ≤ d), (d : ℝ≥0∞)) = Filter.liminf f l := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd => ?_
    exact iInf₂_le d ((Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hd).mono
      fun _ h => h.le)
  · exact le_iInf₂ fun _ hd => Filter.liminf_le_of_frequently_le' hd

end TauCeti
