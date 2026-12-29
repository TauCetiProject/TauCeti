/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Connected.Arcwise

/-!
# Arcs in locally connected, completely metrizable spaces

A completely metrizable, locally connected space is locally path-connected. So in such a space the
connected open sets are path-connected, and any two of their distinct points are the ends of an arc,
that is, of an injective path. This is how arcs are found in Peano continua, and in dendrites in
particular.

Neither hypothesis can be dropped. The closure of the graph of `x ↦ sin (1 / x)`, `0 < x ≤ 1`, is
compact, metrizable and connected, but not path-connected. There are also connected, locally
connected subsets of the plane with more than one point that contain no arc.

For local path-connectedness the space need not be separated, so it is stated for completely
*pseudo*metrizable spaces. The statements about arcs do need the metric: distinct points of an
indiscrete space with two points are joined by a path, but not by an injective one.

## Main results

* `TauCeti.locallyPathConnectedSpace_of_isCompletelyPseudoMetrizableSpace`: a completely
  pseudometrizable, locally connected space is locally path-connected.
* `TauCeti.exists_injective_path_of_isCompletelyMetrizableSpace`: distinct points of a connected,
  locally connected, completely metrizable space are the ends of an arc.
* `TauCeti.exists_injective_path_range_eq_univ_of_forall_isClosed`: if in addition no proper closed
  connected subset contains both points, then the whole space is an arc between them.
* `IsOpen.exists_injective_path_of_isCompletelyMetrizableSpace`: distinct points of a
  connected open subset of a locally connected, completely metrizable space are the ends of an arc
  inside this subset.

## Implementation notes

The path between two points is a uniform limit of step functions. Each of them runs through a finite
chain of points in which neighbours lie in a common small connected open set, and the next one
replaces every link of the chain by a chain of smaller links inside the connected open set of that
link. Chains are described by the inductive predicate `ChainStep`, with binary concatenation as for
paths, so that no partition of the unit interval has to be written down.

## References

* K. Kuratowski, *Topology*, Volume II, Academic Press, 1968, §50, II, Theorems 1 and 6.
* J. G. Hocking and G. S. Young, *Topology*, Addison-Wesley, 1961, Theorems 3-15 to 3-17.
-/

public section

open Filter Function Set Topology TopologicalSpace

namespace TauCeti

variable {X : Type*}

section PseudoMetric

variable [PseudoMetricSpace X] {ε δ : ℝ} {x y : X} {f : ℝ → X}

/-- `ChainStep ε x y f`: the step function `f : ℝ → X` runs from `x` at `0` to `y` at `1` through a
finite chain of points in which any two neighbours lie in a common preconnected open set whose
points are at distance less than `ε` from one another. Such functions are built from single links
by concatenation at `1 / 2`, as for paths. -/
private inductive ChainStep (ε : ℝ) : X → X → (ℝ → X) → Prop
  | link {v : Set X} {x y : X} (hv : IsOpen v) (hvc : IsPreconnected v)
      (hvε : ∀ p ∈ v, ∀ q ∈ v, dist p q < ε) (hx : x ∈ v) (hy : y ∈ v) :
      ChainStep ε x y fun t ↦ if t ≤ 0 then x else y
  | trans {x y z : X} {f g : ℝ → X} (hf : ChainStep ε x y f) (hg : ChainStep ε y z g) :
      ChainStep ε x z fun t ↦ if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)

namespace ChainStep

private theorem apply_zero (h : ChainStep ε x y f) : f 0 = x := by
  induction h with
  | link => simp
  | trans _ _ hf _ => simpa using hf

private theorem apply_one (h : ChainStep ε x y f) : f 1 = y := by
  induction h with
  | link => simp
  | trans _ _ _ hg => norm_num [hg]

/-- The jumps of a chain step function are smaller than the size of its links. -/
private theorem eventually_dist_lt (h : ChainStep ε x y f) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, dist (f s) (f t) < ε := by
  induction h generalizing t with
  | link _ _ hvε hx hy =>
    refine .of_forall fun s ↦ hvε _ ?_ _ ?_ <;> dsimp only <;> split_ifs <;> assumption
  | @trans x y z f g hf hg ihf ihg =>
    have hl : Tendsto (fun s : ℝ ↦ 2 * s) (𝓝 t) (𝓝 (2 * t)) :=
      Continuous.tendsto (by fun_prop) t
    have hr : Tendsto (fun s : ℝ ↦ 2 * s - 1) (𝓝 t) (𝓝 (2 * t - 1)) :=
      Continuous.tendsto (by fun_prop) t
    rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · filter_upwards [hl.eventually (ihf _), gt_mem_nhds ht] with s hs hst
      simpa only [ite_eq_left hst.le, ite_eq_left ht.le] using hs
    · -- both halves take the value `y` at the common end
      filter_upwards [hl.eventually (ihf _), hr.eventually (ihg _)] with s hs hs'
      norm_num [hf.apply_one, hg.apply_zero] at hs hs' ⊢
      split_ifs <;> assumption
    · filter_upwards [hr.eventually (ihg _), lt_mem_nhds ht] with s hs hst
      simpa only [ite_eq_right hst.not_ge, ite_eq_right ht.not_ge] using hs

/-- Two points of a preconnected open set of a locally connected space are joined, inside the set,
by chains with arbitrarily small links. -/
private theorem exists_forall_mem [LocallyConnectedSpace X] {v : Set X} (hv : IsOpen v)
    (hvc : IsPreconnected v) (hδ : 0 < δ) (hx : x ∈ v) (hy : y ∈ v) :
    ∃ f, ChainStep δ x y f ∧ ∀ t, f t ∈ v := by
  refine hvc.induction₂' (fun x y ↦ ∃ f, ChainStep δ x y f ∧ ∀ t, f t ∈ v) (fun p hp ↦ ?_)
    ?_ hx hy
  · obtain ⟨w, hw, hwo, hpw, hwc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› p _
      (inter_mem (hv.mem_nhds hp) (Metric.ball_mem_nhds p (half_pos hδ)))
    have hwδ : ∀ a ∈ w, ∀ b ∈ w, dist a b < δ := fun a ha b hb ↦ by
      have := dist_triangle_right a b p
      have := Metric.mem_ball.1 (hw ha).2
      have := Metric.mem_ball.1 (hw hb).2
      linarith
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hwo.mem_nhds hpw)] with q hq
    exact ⟨⟨_, .link hwo hwc.isPreconnected hwδ hpw hq, fun t ↦ by
        split_ifs; exacts [hp, (hw hq).1]⟩,
      ⟨_, .link hwo hwc.isPreconnected hwδ hq hpw, fun t ↦ by
        split_ifs; exacts [(hw hq).1, hp]⟩⟩
  · rintro a b c - - - ⟨f, hf, hfv⟩ ⟨g, hg, hgv⟩
    exact ⟨_, hf.trans hg, fun t ↦ by split_ifs; exacts [hfv _, hgv _]⟩

/-- Each link of a chain can be replaced by a chain with smaller links inside it. -/
private theorem exists_refinement [LocallyConnectedSpace X] (h : ChainStep ε x y f) (hδ : 0 < δ) :
    ∃ g, ChainStep δ x y g ∧ ∀ t, dist (f t) (g t) < ε := by
  induction h with
  | link hv hvc hvε hx hy =>
    obtain ⟨g, hg, hgv⟩ := exists_forall_mem hv hvc hδ hx hy
    exact ⟨g, hg, fun t ↦ hvε _ (by dsimp only; split_ifs <;> assumption) _ (hgv t)⟩
  | trans _ _ ihf ihg =>
    obtain ⟨f', hf', hff'⟩ := ihf
    obtain ⟨g', hg', hgg'⟩ := ihg
    exact ⟨_, hf'.trans hg', fun t ↦ by dsimp only; split_ifs; exacts [hff' _, hgg' _]⟩

end ChainStep

/-- In a complete, locally connected space, two points of a small preconnected open set are joined
by a path that stays near them: a uniform limit of finer and finer chains of points. -/
private theorem exists_path_dist_le [CompleteSpace X] [LocallyConnectedSpace X] {v : Set X}
    (hv : IsOpen v) (hvc : IsPreconnected v) (hε : 0 < ε) (hvε : ∀ p ∈ v, ∀ q ∈ v, dist p q < ε)
    (hx : x ∈ v) (hy : y ∈ v) : ∃ γ : Path x y, ∀ t, dist (γ t) x ≤ 3 * ε := by
  -- chains with links of size `ε / 2 ^ n`, each refining the one before
  have hpos (n : ℕ) : 0 < ε / 2 ^ n := by positivity
  choose! next hnext hdist using fun (n : ℕ) (f : ℝ → X) (hf : ChainStep (ε / 2 ^ n) x y f) ↦
    hf.exists_refinement (hpos (n + 1))
  obtain ⟨f₀, hf₀, hf₀v⟩ := ChainStep.exists_forall_mem hv hvc hε hx hy
  let g (n : ℕ) : ℝ → X := Nat.rec f₀ next n
  -- the recursion step, which holds by definition of `g`
  have hg_succ (n : ℕ) : g (n + 1) = next n (g n) := rfl
  have hg (n : ℕ) : ChainStep (ε / 2 ^ n) x y (g n) := by
    induction n with
    | zero => simpa [g] using hf₀
    | succ n ih => rw [hg_succ]; exact hnext n _ ih
  have hgg (t : ℝ) (n : ℕ) : dist (g n t) (g (n + 1) t) ≤ 2 * ε / 2 / 2 ^ n := by
    simpa [hg_succ] using (hdist n _ (hg n) t).le
  -- their pointwise limit, with the prescribed values at the ends
  have hlim (t : ℝ) : ∃ p, Tendsto (g · t) atTop (𝓝 p) ∧ (t = 0 → p = x) ∧ (t = 1 → p = y) := by
    rcases eq_or_ne t 0 with rfl | h0
    · exact ⟨x, by simp [(hg _).apply_zero, tendsto_const_nhds], by simp⟩
    rcases eq_or_ne t 1 with rfl | h1
    · exact ⟨y, by simp [(hg _).apply_one, tendsto_const_nhds], by simp⟩
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hgg t))
    exact ⟨p, hp, by simp [h0, h1]⟩
  choose F hF hF0 hF1 using hlim
  have hgF (n : ℕ) (t : ℝ) : dist (g n t) (F t) ≤ 2 * ε / 2 ^ n :=
    dist_le_of_le_geometric_two_of_tendsto (hgg t) (hF t) n
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun t ↦ Metric.tendsto_nhds.2 fun η hη ↦ ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 5 * ε / 2 ^ n < η :=
      ((tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually (gt_mem_nhds hη)).exists
    filter_upwards [(hg n).eventually_dist_lt t] with s hs
    calc dist (F s) (F t) ≤ dist (g n s) (F s) + dist (g n s) (g n t) + dist (g n t) (F t) := by
          rw [dist_comm (g n s) (F s)]; exact dist_triangle4 _ _ _ _
      _ < 2 * ε / 2 ^ n + ε / 2 ^ n + 2 * ε / 2 ^ n := by linarith [hgF n s, hgF n t]
      _ = 5 * ε / 2 ^ n := by ring
      _ < η := hn
  have hF3 (t : ℝ) : dist (F t) x ≤ 3 * ε := by
    have h0 : dist (f₀ t) (F t) ≤ 2 * ε := by simpa [g] using hgF 0 t
    linarith [dist_triangle_left (F t) x (f₀ t), hvε _ (hf₀v t) _ hx]
  exact ⟨⟨⟨fun t ↦ F t, by fun_prop⟩, hF0 _ Set.Icc.coe_zero, hF1 _ Set.Icc.coe_one⟩, fun t ↦ hF3 t⟩

end PseudoMetric

variable [TopologicalSpace X]

variable (X) in
/-- **A completely pseudometrizable, locally connected space is locally path-connected.** In
particular this holds for every completely metrizable, locally connected space. -/
theorem locallyPathConnectedSpace_of_isCompletelyPseudoMetrizableSpace
    [IsCompletelyPseudoMetrizableSpace X] [LocallyConnectedSpace X] :
    LocallyPathConnectedSpace X := by
  let := upgradeIsCompletelyPseudoMetrizable X
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.2 fun x u hu hxu ↦ ?_
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.1 hu x hxu
  obtain ⟨v, hvr, hv, hxv, hvc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› x _
    (Metric.ball_mem_nhds x (show 0 < r / 8 by positivity))
  refine mem_of_superset (hv.mem_nhds hxv) fun y hy ↦ ?_
  obtain ⟨γ, hγ⟩ := exists_path_dist_le (ε := r / 4) hv hvc.isPreconnected (by positivity)
    (fun p hp q hq ↦ by
      linarith [dist_triangle_right p q x, Metric.mem_ball.1 (hvr hp), Metric.mem_ball.1 (hvr hq)])
    hxv hy
  exact ⟨γ, fun t ↦ hru (by rw [Metric.mem_ball]; linarith [hγ t])⟩

variable [IsCompletelyMetrizableSpace X] [LocallyConnectedSpace X] {x y : X}

/-- **Arcwise connectedness.** Two distinct points of a connected, locally connected, completely
metrizable space are the ends of an arc. -/
theorem exists_injective_path_of_isCompletelyMetrizableSpace [PreconnectedSpace X] (hxy : x ≠ y) :
    ∃ γ : Path x y, Injective γ := by
  have := locallyPathConnectedSpace_of_isCompletelyPseudoMetrizableSpace X
  have := pathConnectedSpace_iff_connectedSpace.2 (⟨⟨x⟩⟩ : ConnectedSpace X)
  exact PathConnectedSpace.exists_injective_path hxy

/-- A connected, locally connected, completely metrizable space that is irreducible between two
distinct points, in the sense that no proper closed preconnected subset contains both, is an arc
with these ends. -/
theorem exists_injective_path_range_eq_univ_of_forall_isClosed [PreconnectedSpace X] (hxy : x ≠ y)
    (h : ∀ k : Set X, IsClosed k → IsPreconnected k → x ∈ k → y ∈ k → k = univ) :
    ∃ γ : Path x y, Injective γ ∧ range γ = univ := by
  have := locallyPathConnectedSpace_of_isCompletelyPseudoMetrizableSpace X
  have := pathConnectedSpace_iff_connectedSpace.2 (⟨⟨x⟩⟩ : ConnectedSpace X)
  exact PathConnectedSpace.exists_injective_path_range_eq_univ hxy h

/-- In a preconnected open subset of a locally connected, completely metrizable space, two distinct
points are the ends of an arc. -/
theorem _root_.IsOpen.exists_injective_path_of_isCompletelyMetrizableSpace {u : Set X}
    (hu : IsOpen u) (huc : IsPreconnected u) (hx : x ∈ u) (hy : y ∈ u) (hxy : x ≠ y) :
    ∃ γ : Path x y, Injective γ ∧ range γ ⊆ u :=
  have := locallyPathConnectedSpace_of_isCompletelyPseudoMetrizableSpace X
  hu.exists_injective_path_of_isConnected ⟨⟨x, hx⟩, huc⟩ hx hy hxy

end TauCeti
