/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.MetricRegularity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The Lyusternik–Graves perturbation theorem

Let `X` be a complete pseudometric space, `G` a seminormed additive group, and `F : X → Set G`
metrically regular at `x₀` for `y₀` with modulus `κ`, with graph locally closed at `(x₀, y₀)`.
If `g : X → G` is Lipschitz with constant `μ` near `x₀` and `κ μ < 1`, then the map
`x ↦ g x + F x = {y | y - g x ∈ F x}` is metrically regular at `x₀` for `g x₀ + y₀` with every
modulus `κ' > κ / (1 - κ μ)` (`TauCeti.MetricallyRegularAt.add_lipschitzOnWith`).

The proof is the iteration of Dontchev and Rockafellar. To solve `y ∈ g x + F x` near `x`, move
from `x_k` to a solution `x_{k+1}` of `y - g x_k ∈ F x'`, chosen by the metric regularity of `F`
at distance at most about `κ` times the residual `d(y - g x_k, F x_k)`; the residual at `x_{k+1}`
is then at most `‖g x_k - g x_{k+1}‖ ≤ μ d(x_k, x_{k+1})`. The steps decrease geometrically with
ratio about `κ μ`, the sequence converges in the complete space `X`, and the local closedness of
the graph puts its limit in the solution set, within about `κ / (1 - κ μ)` times the initial
residual of `x`. When the residual is too large for the iteration to stay near `x₀`, the iteration
from `x₀` itself bounds the distance to the solution set.

Taking for `F` a surjective continuous linear map `A` with a nonlinear right inverse `A'`, which
is metrically regular with modulus the bound of `A'`, and for `g` the remainder `f - A` of a map
`f` with strict derivative `A` at `x₀`, whose Lipschitz constant near `x₀` is arbitrarily small,
gives the Lyusternik–Graves theorem: `f` is metrically regular at `x₀` with every modulus larger
than the bound of `A'`.

## Main results

* `TauCeti.MetricallyRegularAt.exists_dist_lt`: metric regularity as removal of residuals by
  moving the point less than `k` times the residual, for any `k > κ`.
* `TauCeti.MetricallyRegularAt.add_lipschitzOnWith`: the Lyusternik–Graves perturbation theorem.
* `TauCeti.ContinuousLinearMap.NonlinearRightInverse.metricallyRegularAt`: a continuous linear
  map with a nonlinear right inverse is metrically regular.
* `TauCeti.metricallyRegularAt_of_hasStrictFDerivAt`: the Lyusternik–Graves theorem for maps with
  surjective strict derivative.

## References

* A. L. Dontchev and R. T. Rockafellar, *Implicit Functions and Solution Mappings: A View from
  Variational Analysis*, Springer, 2009, Theorem 5E.1, p. 280, and Theorem 5D.5, p. 279.
-/

public section

open Filter Set Topology Metric
open scoped NNReal ENNReal

namespace TauCeti

variable {X G : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup G]

/-- A metrically regular map with modulus `κ` admits, for every `k > κ`, a radius `b` such that
near `(x₀, y₀)` any residual `dist v w < t` with `w ∈ F u` is removed by moving `u` less than
`k t`. -/
theorem MetricallyRegularAt.exists_dist_lt {Y : Type*} [PseudoMetricSpace Y] {F : X → Set Y}
    {x₀ : X} {y₀ : Y} {κ : ℝ≥0} (hF : MetricallyRegularAt F x₀ y₀ κ) {k : ℝ} (hk : κ < k) :
    ∃ b > 0, ∀ u ∈ ball x₀ b, ∀ v ∈ ball y₀ b, ∀ t > 0, (∃ w ∈ F u, dist v w < t) →
      ∃ u', v ∈ F u' ∧ dist u u' < k * t := by
  obtain ⟨b, hb, hreg⟩ := Metric.eventually_nhds_iff.1 hF.eventually_infEDist_le
  refine ⟨b, hb, fun u hu v hv t ht ⟨w, hw, hvw⟩ ↦ ?_⟩
  have hD : infEDist v (F u) < ENNReal.ofReal t :=
    infEDist_lt_iff.2 ⟨w, hw, edist_lt_ofReal.2 hvw⟩
  have huv := hreg (y := (u, v)) (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨mem_ball.1 hu, mem_ball.1 hv⟩)
  have hlt : infEDist u {x | v ∈ F x} < ENNReal.ofReal (k * t) := calc
    _ ≤ κ * infEDist v (F u) := huv
    _ ≤ κ * ENNReal.ofReal t := by gcongr
    _ = ENNReal.ofReal (κ * t) := by
      rw [ENNReal.ofReal_mul κ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ < ENNReal.ofReal (k * t) := (ENNReal.ofReal_lt_ofReal_iff
      (mul_pos (κ.coe_nonneg.trans_lt hk) ht)).2 (mul_lt_mul_of_pos_right hk ht)
  obtain ⟨u', hu', huu'⟩ := infEDist_lt_iff.1 hlt
  exact ⟨u', hu', edist_lt_ofReal.1 huu'⟩

/-- The sequence of the Lyusternik–Graves iteration. On the closed ball `closedBall x₀ a`, suppose
that every residual `dist v w < t` of `v ∈ V` against `F u` can be removed by moving `u` less than
`k t`, that `g` is `μ`-Lipschitz, and that `y - g u ∈ V`. If `μ k < q < 1` and the residual of
`x` is less than `t₀`, with room `dist x x₀ + k t₀ / (1 - q) ≤ a`, then there is a sequence from
`x` in the ball whose steps solve `y - g (s n) ∈ F (s (n + 1))` and shrink geometrically. -/
private theorem exists_seq_of_iterate {F : X → Set G} {g : X → G}
    {x₀ x : X} {y : G} {V : Set G} {a k q t₀ : ℝ} {μ : ℝ≥0}
    (hreg : ∀ u ∈ closedBall x₀ a, ∀ v ∈ V, ∀ t > 0, (∃ w ∈ F u, dist v w < t) →
      ∃ u', v ∈ F u' ∧ dist u u' < k * t)
    (hg : LipschitzOnWith μ g (closedBall x₀ a)) (hyV : ∀ u ∈ closedBall x₀ a, y - g u ∈ V)
    (hk : 0 ≤ k) (hμq : μ * k < q) (hq0 : 0 < q) (hq1 : q < 1) (ht₀ : 0 < t₀)
    (hx : ∃ w ∈ F x, dist (y - g x) w < t₀) (hroom : dist x x₀ + k * t₀ / (1 - q) ≤ a) :
    ∃ s : ℕ → X, s 0 = x ∧ ∀ n, s n ∈ closedBall x₀ a ∧ y - g (s n) ∈ F (s (n + 1)) ∧
      dist (s n) (s (n + 1)) ≤ k * t₀ * q ^ n := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  -- One step of the iteration, as a function of the current point and the residual bound.
  have step : ∀ (u : X) (t : ℝ),
      u ∈ closedBall x₀ a ∧ 0 < t ∧ (∃ w ∈ F u, dist (y - g u) w < t) →
      ∃ u', y - g u ∈ F u' ∧ dist u u' < k * t := fun u t ⟨hu, ht, hw⟩ ↦
    hreg u hu _ (hyV u hu) t ht hw
  choose! nxt hnxt using step
  let s : ℕ → X := fun n ↦ Nat.rec x (fun n u ↦ nxt u (q ^ n * t₀)) n
  have hs0 : s 0 = x := rfl
  have hs_succ (n : ℕ) : s (n + 1) = nxt (s n) (q ^ n * t₀) := rfl
  -- The invariant: `s n` stays in the ball, within the partial geometric sum of `x`, with
  -- residual below `q ^ n * t₀`.
  have hinv (n : ℕ) : s n ∈ closedBall x₀ a ∧ dist x (s n) ≤ k * t₀ * (1 - q ^ n) / (1 - q) ∧
      ∃ w ∈ F (s n), dist (y - g (s n)) w < q ^ n * t₀ := by
    induction n with
    | zero =>
      rw [hs0]
      refine ⟨mem_closedBall.2 (le_trans (le_add_of_nonneg_right ?_) hroom), by simp,
        by simpa using hx⟩
      positivity
    | succ n ih =>
      obtain ⟨hmem, hdist, hres⟩ := ih
      obtain ⟨hF', hd'⟩ := hnxt (s n) (q ^ n * t₀) ⟨hmem, by positivity, hres⟩
      rw [← hs_succ] at hF' hd'
      have hsum : dist x (s (n + 1)) ≤ k * t₀ * (1 - q ^ (n + 1)) / (1 - q) := by
        calc dist x (s (n + 1)) ≤ dist x (s n) + dist (s n) (s (n + 1)) := dist_triangle _ _ _
          _ ≤ k * t₀ * (1 - q ^ n) / (1 - q) + k * (q ^ n * t₀) := add_le_add hdist hd'.le
          _ = k * t₀ * (1 - q ^ (n + 1)) / (1 - q) := by field_simp; ring
      have hmem' : s (n + 1) ∈ closedBall x₀ a := by
        have : dist x (s (n + 1)) ≤ k * t₀ / (1 - q) := hsum.trans <|
          div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
            (sub_le_self _ (by positivity))) h1q.le
        rw [mem_closedBall]
        linarith [dist_triangle_left (s (n + 1)) x₀ x]
      refine ⟨hmem', hsum, y - g (s n), hF', ?_⟩
      rw [dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm]
      calc dist (g (s n)) (g (s (n + 1))) ≤ μ * dist (s n) (s (n + 1)) :=
            hg.dist_le_mul _ hmem _ hmem'
        _ ≤ μ * (k * (q ^ n * t₀)) := by gcongr
        _ = (μ * k) * (q ^ n * t₀) := by ring
        _ < q * (q ^ n * t₀) := mul_lt_mul_of_pos_right hμq (by positivity)
        _ = q ^ (n + 1) * t₀ := by ring
  refine ⟨s, hs0, fun n ↦ ?_⟩
  obtain ⟨hF', hd'⟩ := hnxt (s n) (q ^ n * t₀) ⟨(hinv n).1, by positivity, (hinv n).2.2⟩
  exact ⟨(hinv n).1, hF', hd'.le.trans_eq (by ring)⟩

/-- The limit of the Lyusternik–Graves iteration. Under the hypotheses of the sequence of the
iteration, and if moreover the graph of `F` is closed over the ball and `V`, then some `x'` with
`y - g x' ∈ F x'` lies within `k t₀ / (1 - q)` of `x`. -/
private theorem exists_solution_of_iterate [CompleteSpace X] {F : X → Set G} {g : X → G}
    {x₀ x : X} {y : G} {V : Set G} {T : Set (X × G)} {a k q t₀ : ℝ} {μ : ℝ≥0}
    (hreg : ∀ u ∈ closedBall x₀ a, ∀ v ∈ V, ∀ t > 0, (∃ w ∈ F u, dist v w < t) →
      ∃ u', v ∈ F u' ∧ dist u u' < k * t)
    (hg : LipschitzOnWith μ g (closedBall x₀ a)) (hyV : ∀ u ∈ closedBall x₀ a, y - g u ∈ V)
    (hcl : IsClosed ({p : X × G | p.2 ∈ F p.1} ∩ T)) (hT : closedBall x₀ a ×ˢ V ⊆ T)
    (hk : 0 ≤ k) (hμq : μ * k < q) (hq0 : 0 < q) (hq1 : q < 1) (ht₀ : 0 < t₀)
    (hx : ∃ w ∈ F x, dist (y - g x) w < t₀) (hroom : dist x x₀ + k * t₀ / (1 - q) ≤ a) :
    ∃ x', y - g x' ∈ F x' ∧ dist x x' ≤ k * t₀ / (1 - q) := by
  obtain ⟨s, hs0, hs⟩ := exists_seq_of_iterate hreg hg hyV hk hμq hq0 hq1 ht₀ hx hroom
  -- The sequence converges, within `k t₀ / (1 - q)` of `x`, to a point of the ball.
  obtain ⟨x', hx'⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric q (k * t₀) hq1 fun n ↦ (hs n).2.2)
  have hdist : dist x x' ≤ k * t₀ / (1 - q) := hs0 ▸
    dist_le_of_le_geometric_of_tendsto₀ q (k * t₀) hq1 (fun n ↦ (hs n).2.2) hx'
  have hx'B : x' ∈ closedBall x₀ a := isClosed_closedBall.mem_of_tendsto hx'
    (Eventually.of_forall fun n ↦ (hs n).1)
  -- The pairs `(s (n + 1), y - g (s n))` lie on the closed part of the graph and converge.
  have hg' : Tendsto (fun n ↦ g (s n)) atTop (𝓝 (g x')) :=
    ((hg.continuousOn x' hx'B).tendsto).comp
      (tendsto_nhdsWithin_iff.2 ⟨hx', Eventually.of_forall fun n ↦ (hs n).1⟩)
  have hlim : Tendsto (fun n ↦ (s (n + 1), y - g (s n))) atTop (𝓝 (x', y - g x')) :=
    ((tendsto_add_atTop_iff_nat 1).2 hx').prodMk_nhds (tendsto_const_nhds.sub hg')
  have hmem := hcl.mem_of_tendsto hlim (Eventually.of_forall fun n ↦
    ⟨(hs n).2.1, hT ⟨(hs (n + 1)).1, hyV _ (hs n).1⟩⟩)
  exact ⟨x', hmem.1, hdist⟩

/-- The two cases of the Lyusternik–Graves estimate. Suppose that from every start `x₁` with
residual less than `t₀` against `y` and with room `dist x₁ x₀ + L t₀ ≤ a`, some solution of
`y - g x' ∈ F x'` lies within `L t₀` of `x₁`. If `x` is within `a / 4` of `x₀`, `y` is within
`a / (4 L)` of `g x₀ + y₀` with `y₀ ∈ F x₀`, and `L < κ'`, then the distance from `x` to the
solutions is at most `κ'` times the residual `infEDist y (g x + F x)`. A small residual is
handled by the iteration from `x`, a large one by the iteration from `x₀`. -/
private theorem infEDist_le_of_iterate {F : X → Set G} {g : X → G} {x₀ x : X} {y₀ y : G}
    {a L : ℝ} {κ' : ℝ≥0} (ha : 0 < a) (hL : 0 < L) (hLκ : L < κ') (hy₀ : y₀ ∈ F x₀)
    (hx : dist x x₀ < a / 4) (hy : dist y (g x₀ + y₀) < a / (4 * L))
    (hit : ∀ x₁ t₀, 0 < t₀ → (∃ w ∈ F x₁, dist (y - g x₁) w < t₀) → dist x₁ x₀ + L * t₀ ≤ a →
      ∃ x', y - g x' ∈ F x' ∧ dist x₁ x' ≤ L * t₀) :
    infEDist x {x' | y - g x' ∈ F x'} ≤ κ' * infEDist y {y' | y' - g x ∈ F x} := by
  set D := infEDist y {y' | y' - g x ∈ F x}
  set S := {x' | y - g x' ∈ F x'}
  have hκ' : (0 : ℝ) ≤ κ' := κ'.coe_nonneg
  -- Every `t` above the residual and below `a / (2 L)` bounds the distance by `L t`.
  have key : ∀ t, D < ENNReal.ofReal t → t ≤ a / (2 * L) →
      infEDist x S ≤ ENNReal.ofReal (L * t) := by
    intro t hDt hta
    obtain ⟨w', hw', hyw'⟩ := infEDist_lt_iff.1 hDt
    have ht : 0 < t := ENNReal.ofReal_pos.1 (pos_of_gt hyw')
    have hLt : L * t ≤ a / 2 := calc
      L * t ≤ L * (a / (2 * L)) := mul_le_mul_of_nonneg_left hta hL.le
      _ = a / 2 := by field_simp
    obtain ⟨x', hx', hxx'⟩ := hit x t ht ⟨w' - g x, hw', by
      rw [dist_sub_right]; exact edist_lt_ofReal.1 hyw'⟩ (by linarith)
    exact (infEDist_le_edist_of_mem (s := S) hx').trans
      (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxx')
  rcases lt_or_ge D (ENNReal.ofReal (a / (2 * L))) with hD | hD
  · -- A small residual `d`: the bound `L t` for all `t > d` gives `L d ≤ κ' d`.
    have hDtop : D ≠ ⊤ := ne_top_of_lt hD
    have hda : D.toReal < a / (2 * L) := (ENNReal.lt_ofReal_iff_toReal_lt hDtop).1 hD
    refine le_trans (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_)
      (b := ENNReal.ofReal (L * D.toReal)) ?_
    · rcases eq_or_ne c ⊤ with rfl | hc'
      · exact le_top
      have hc'' : L * D.toReal < c.toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hc').1 hc
      refine (key (min (c.toReal / L) (a / (2 * L))) ?_ (min_le_right _ _)).trans ?_
      · rw [ENNReal.lt_ofReal_iff_toReal_lt hDtop]
        exact lt_min ((lt_div_iff₀ hL).2 (by linarith)) hda
      · refine (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (min_le_left _ _) hL.le).trans
          (by rw [mul_div_cancel₀ _ hL.ne']))).trans_eq (ENNReal.ofReal_toReal hc')
    · calc ENNReal.ofReal (L * D.toReal) ≤ ENNReal.ofReal (κ' * D.toReal) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLκ.le ENNReal.toReal_nonneg)
        _ = κ' * D := by
          rw [ENNReal.ofReal_mul hκ', ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hDtop]
  · -- A large residual: iterate from `x₀`, whose residual is `dist y (g x₀ + y₀)`.
    have hLa : L * (a / (4 * L)) = a / 4 := by field_simp
    obtain ⟨x', hx', hxx'⟩ := hit x₀ (a / (4 * L)) (by positivity) ⟨y₀, hy₀, by
      rwa [dist_eq_norm, sub_sub, ← dist_eq_norm]⟩ (by rw [dist_self, zero_add, hLa]; linarith)
    have hxx'' : dist x x' ≤ a / 2 := by linarith [dist_triangle x x₀ x']
    calc infEDist x S ≤ ENNReal.ofReal (a / 2) := (infEDist_le_edist_of_mem (s := S) hx').trans
          (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxx'')
      _ ≤ κ' * ENNReal.ofReal (a / (2 * L)) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hκ']
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ κ' * D := by gcongr

/-- Slack in the Lyusternik–Graves constants: if `κ μ < 1` and `κ / (1 - κ μ) < κ'`, then some
`k > κ` and `q < 1` with `μ k < q` still satisfy `k / (1 - q) < κ'`. -/
private theorem exists_lt_constants {κ μ κ' : ℝ} (hκμ : κ * μ < 1)
    (hκ' : κ / (1 - κ * μ) < κ') :
    ∃ k q : ℝ, κ < k ∧ μ * k < q ∧ q < 1 ∧ k / (1 - q) < κ' := by
  let h : ℝ → ℝ := fun ε ↦ (κ + ε) / (1 - (μ * (κ + ε) + ε))
  have hden : 1 - (μ * (κ + 0) + 0) ≠ 0 := by rw [add_zero, add_zero, mul_comm]; linarith
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), h ε < κ' := by
    have hc : ContinuousAt h 0 := by fun_prop (disch := exact hden)
    refine hc.eventually (gt_mem_nhds ?_)
    simpa [h, mul_comm μ] using hκ'
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), μ * (κ + ε) + ε < 1 := by
    have hc : ContinuousAt (fun ε : ℝ ↦ μ * (κ + ε) + ε) 0 := by fun_prop
    refine hc.eventually (gt_mem_nhds ?_)
    simpa [mul_comm μ] using hκμ
  obtain ⟨ε, ⟨hε1, hε2⟩, hε⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨κ + ε, μ * (κ + ε) + ε, lt_add_of_pos_right _ hε, lt_add_of_pos_right _ hε, hε2, hε1⟩

/-- **Lyusternik–Graves perturbation theorem.** If `F` is metrically regular at `x₀` for `y₀`
with modulus `κ`, its graph is closed near `(x₀, y₀)`, and `g` is `μ`-Lipschitz near `x₀` with
`κ μ < 1`, then `x ↦ g x + F x` is metrically regular at `x₀` for `g x₀ + y₀` with every modulus
`κ' > κ / (1 - κ μ)`. -/
theorem MetricallyRegularAt.add_lipschitzOnWith [CompleteSpace X] {F : X → Set G} {x₀ : X}
    {y₀ : G} {κ μ : ℝ≥0} (hF : MetricallyRegularAt F x₀ y₀ κ)
    (hcl : ∃ r > 0, IsClosed ({p : X × G | p.2 ∈ F p.1} ∩ closedBall (x₀, y₀) r))
    {g : X → G} {U : Set X} (hU : U ∈ 𝓝 x₀) (hg : LipschitzOnWith μ g U) (hκμ : κ * μ < 1)
    {κ' : ℝ≥0} (hκ' : κ / (1 - κ * μ) < κ') :
    MetricallyRegularAt (fun x => {y | y - g x ∈ F x}) x₀ (g x₀ + y₀) κ' := by
  obtain ⟨r, hr, hcl⟩ := hcl
  obtain ⟨k, q, hκk, hμq, hq1, hkq⟩ := exists_lt_constants
    (by exact_mod_cast hκμ) (by rwa [← NNReal.coe_lt_coe, NNReal.coe_div,
      NNReal.coe_sub hκμ.le, NNReal.coe_one, NNReal.coe_mul] at hκ')
  have hk : 0 < k := lt_of_le_of_lt κ.coe_nonneg hκk
  have hq0 : 0 < q := lt_of_le_of_lt (mul_nonneg μ.coe_nonneg hk.le) hμq
  set L := k / (1 - q)
  have hL : 0 < L := div_pos hk (sub_pos.2 hq1)
  -- Radii: `b` for the regularity of `F` and the closed graph, then `a` for the iteration.
  obtain ⟨b₀, hb₀, hreg⟩ := hF.exists_dist_lt hκk
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  set b := min b₀ r
  have hb : 0 < b := lt_min hb₀ hr
  set a := min (min (b / 2) (ρ / 2)) (min (b / (2 * (μ + 1))) (L * b))
  have ha : 0 < a := by positivity
  have hab : a < b := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hb))
  have haρ : closedBall x₀ a ⊆ U := (closedBall_subset_ball ((min_le_left _ _).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self hρ)))).trans hρU
  have hμa : μ * a ≤ b / 2 := by
    have : a ≤ b / (2 * (μ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [μ.coe_nonneg]
  have haL : a / (4 * L) < b / 2 := by
    have : a ≤ L * b := (min_le_right _ _).trans (min_le_right _ _)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  refine (metricallyRegularAt_def).2 ⟨by simpa using hF.mem, Metric.eventually_nhds_iff.2
    ⟨min (a / 4) (a / (4 * L)), by positivity, fun {p} hp ↦ ?_⟩⟩
  rw [Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff] at hp
  refine infEDist_le_of_iterate ha hL hkq hF.mem hp.1.1 hp.2.2 fun x₁ t₀ ht₀ hres hroom ↦ ?_
  have hLt : L * t₀ = k * t₀ / (1 - q) := div_mul_eq_mul_div _ _ _
  rw [hLt] at hroom ⊢
  refine exists_solution_of_iterate (V := ball y₀ b) ?_ (hg.mono haρ) ?_ hcl ?_ hk.le hμq hq0 hq1
    ht₀ hres hroom
  · exact fun u hu v hv ↦ hreg u (closedBall_subset_ball (hab.trans_le (min_le_left _ _)) hu) v
      (ball_subset_ball (min_le_left _ _) hv)
  · -- The targets `y - g u` stay in the ball around `y₀`.
    intro u hu
    have hgu : dist (g x₀) (g u) ≤ μ * a := (hg.mono haρ).dist_le_mul _
      (mem_closedBall_self ha.le) _ hu |>.trans (by
        rw [dist_comm]; exact mul_le_mul_of_nonneg_left (mem_closedBall.1 hu) μ.coe_nonneg)
    rw [mem_ball, dist_eq_norm, show p.2 - g u - y₀ = (p.2 - (g x₀ + y₀)) + (g x₀ - g u) by abel]
    refine (norm_add_le _ _).trans_lt ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith [hp.2.2, haL, hμa]
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    rw [mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨(mem_closedBall.1 hu).trans (hab.le.trans (min_le_right _ _)),
      (mem_ball.1 hv).le.trans (min_le_right _ _)⟩

section StrictFDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A continuous linear map with a nonlinear right inverse `A'` is metrically regular at every
point, with modulus the bound of `A'`: the point `x + A' (y - A x)` solves `A x' = y`. -/
theorem ContinuousLinearMap.NonlinearRightInverse.metricallyRegularAt {A : E →L[ℝ] F}
    (A' : A.NonlinearRightInverse) (x₀ : E) :
    MetricallyRegularAt (fun x => ({A x} : Set F)) x₀ (A x₀) A'.nnNorm := by
  refine (metricallyRegularAt_def).2 ⟨rfl, Eventually.of_forall fun p ↦ ?_⟩
  have hmem : p.1 + A' (p.2 - A p.1) ∈ {x | p.2 ∈ ({A x} : Set F)} := by simp
  rw [infEDist_singleton]
  refine (infEDist_le_edist_of_mem hmem).trans ?_
  rw [edist_dist, edist_dist, dist_self_add_right, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul A'.nnNorm.coe_nonneg, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (A'.bound _)

/-- **Lyusternik–Graves theorem.** A map with surjective strict derivative `A` at `x₀`, given
through a nonlinear right inverse `A'`, is metrically regular at `x₀` with every modulus larger
than the bound of `A'`. -/
theorem metricallyRegularAt_of_hasStrictFDerivAt [CompleteSpace E] {f : E → F}
    {A : E →L[ℝ] F} {x₀ : E} (hf : HasStrictFDerivAt f A x₀) (A' : A.NonlinearRightInverse)
    {κ : ℝ≥0} (hκ : A'.nnNorm < κ) :
    MetricallyRegularAt (fun x => ({f x} : Set F)) x₀ (f x₀) κ := by
  set c : ℝ≥0 := A'.nnNorm
  -- A small Lipschitz constant `μ` for the remainder `f - A` keeps `c / (1 - c μ) < κ`.
  have hev : ∀ᶠ μ in 𝓝 (0 : ℝ), (c : ℝ) * μ < 1 ∧ (c : ℝ) / (1 - c * μ) < κ := by
    have h1 : ContinuousAt (fun μ : ℝ ↦ (c : ℝ) * μ) 0 := by fun_prop
    have h2 : ContinuousAt (fun μ : ℝ ↦ (c : ℝ) / (1 - c * μ)) 0 := by
      fun_prop (disch := simp)
    exact (h1.eventually (gt_mem_nhds (by simp))).and
      (h2.eventually (gt_mem_nhds (by simpa using NNReal.coe_lt_coe.2 hκ)))
  obtain ⟨μ, ⟨hcμ, hcμκ⟩, hμ⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  lift μ to ℝ≥0 using le_of_lt hμ
  have hcμ' : c * μ < 1 := by exact_mod_cast hcμ
  obtain ⟨s, hs, hfs⟩ := hf.approximates_deriv_on_nhds (Or.inr (show 0 < μ from hμ))
  have hcl : ∃ r > 0,
      IsClosed ({p : E × F | p.2 ∈ ({A p.1} : Set F)} ∩ closedBall (x₀, A x₀) r) :=
    ⟨1, one_pos, (isClosed_eq continuous_snd (A.continuous.comp continuous_fst)).inter
      isClosed_closedBall⟩
  have h := MetricallyRegularAt.add_lipschitzOnWith
    (ContinuousLinearMap.NonlinearRightInverse.metricallyRegularAt A' x₀)
    hcl hs hfs.lipschitzOnWith hcμ' (κ' := κ) (by rwa [← NNReal.coe_lt_coe, NNReal.coe_div,
      NNReal.coe_sub hcμ'.le, NNReal.coe_one, NNReal.coe_mul])
  convert h using 2
  · ext y
    simp [sub_eq_iff_eq_add]
  · simp

end StrictFDeriv

end TauCeti
