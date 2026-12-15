/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Sequences

/-!
# Lipschitz families of maps from a compact metric space

A uniformly Lipschitz family of maps from a compact metric space into a compact metric space has
compact closure in the space of bounded continuous functions and hence a uniformly convergent
subsequence. A uniform limit of maps that are `l n`-Lipschitz with `l n → L` is `L`-Lipschitz, and
if the maps of the sequence agree at two points then so does the limit.
-/

public section

open Set Metric Function Filter
open scoped NNReal Topology

namespace TauCeti

/-- A family of maps from a compact metric space into a compact metric space that is uniformly
`B`-Lipschitz has compact closure in the space of bounded continuous functions. -/
theorem isCompact_closure_range_equivBounded_of_lipschitz {X M : Type*} [MetricSpace X]
    [CompactSpace X] [MetricSpace M] [CompactSpace M] {B : ℝ≥0} {u : ℕ → C(X, M)}
    (hu : ∀ n, LipschitzOnWith B (u n) univ) :
    IsCompact (closure (range fun n => ContinuousMap.equivBoundedOfCompact X M (u n))) := by
  classical
  refine BoundedContinuousFunction.arzela_ascoli univ isCompact_univ
    (range fun n => ContinuousMap.equivBoundedOfCompact X M (u n)) ?_ ?_
  · intro f x _
    exact mem_univ _
  · refine Metric.equicontinuous_of_continuity_modulus (fun δ : ℝ => (B : ℝ) * δ) ?_
      (fun f : range fun n => ContinuousMap.equivBoundedOfCompact X M (u n) => (f : X → M)) ?_
    · simpa using (tendsto_const_nhds (x := (B : ℝ))).mul
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
    · intro x y f
      rcases f.property with ⟨n, hn⟩
      -- `equivBoundedOfCompact` coerces back to the original map definitionally.
      have hx : (f : X → M) x = u n x := by
        rw [← hn]
        rfl
      have hy : (f : X → M) y = u n y := by
        rw [← hn]
        rfl
      rw [hx, hy]
      exact (hu n).dist_le_mul x (mem_univ x) y (mem_univ y)

/-- A family of uniformly Lipschitz maps from a compact metric space into a compact metric space
has a uniformly convergent subsequence. -/
theorem exists_tendsto_subseq_of_lipschitz {X M : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace M] [CompactSpace M] {B : ℝ≥0} {u : ℕ → C(X, M)}
    (hu : ∀ n, LipschitzOnWith B (u n) univ) :
    ∃ (φ : ℕ → ℕ) (q : C(X, M)), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 q) := by
  classical
  have hA : IsCompact (closure (range fun n =>
      ContinuousMap.equivBoundedOfCompact X M (u n))) :=
    isCompact_closure_range_equivBounded_of_lipschitz hu
  obtain ⟨a, -, φ, hφ, hb⟩ :=
    hA.tendsto_subseq (x := fun n => ContinuousMap.equivBoundedOfCompact X M (u n))
      (fun n => subset_closure (mem_range_self n))
  let q : C(X, M) := a.toContinuousMap
  refine ⟨φ, q, hφ, ?_⟩
  -- `mkOfCompact` coerces back to the original map definitionally.
  have hb_to : ∀ n,
      (BoundedContinuousFunction.mkOfCompact (u n)).toContinuousMap = u n := fun _ => rfl
  have h := ((ContinuousMap.isometryEquivBoundedOfCompact X M).symm.continuous.tendsto a).comp hb
  simpa [q, Function.comp_def, hb_to] using h

/-- For a sequence of maps that are uniformly `l n`-Lipschitz, with `l n` tending to `L` and
bounded above by `L + 1`, a subsequence converges uniformly to a limit map and the Lipschitz
constants converge to `L`. -/
theorem exists_uniform_limit_of_lipschitz_sequence {X M : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace M] [CompactSpace M]
    {L : ℝ} (hL : 0 ≤ L) {l : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n) {q : ℕ → C(X, M)}
    (hl_tendsto : Tendsto l atTop (𝓝 L))
    (hl_bdd : ∀ n, l n ≤ L + 1)
    (hq_lip : ∀ n, LipschitzOnWith (NNReal.mk (l n) (hl n)) (q n) univ) :
    ∃ (φ : ℕ → ℕ) (qlim : C(X, M)), StrictMono φ ∧ Tendsto (q ∘ φ) atTop (𝓝 qlim) ∧
      Tendsto (fun k => l (φ k)) atTop (𝓝 L) := by
  let B : ℝ≥0 := NNReal.mk (L + 1) (by linarith)
  have hqB : ∀ n, LipschitzOnWith B (q n) univ := by
    intro n
    refine (hq_lip n).weaken ?_
    exact NNReal.coe_le_coe.mp (by simpa [B] using hl_bdd n)
  obtain ⟨φ, qlim, hφ, hconv⟩ := exists_tendsto_subseq_of_lipschitz (B := B) hqB
  exact ⟨φ, qlim, hφ, hconv, hl_tendsto.comp hφ.tendsto_atTop⟩

/-- A uniform limit of maps that are `l n`-Lipschitz with `l n → L` is `L`-Lipschitz. -/
theorem lipschitzOnWith_of_tendsto_uniformly {X M : Type*} [MetricSpace X] [MetricSpace M]
    {L : ℝ} (hL : 0 ≤ L) {l : ℕ → ℝ}
    (hl : ∀ n, 0 ≤ l n) {q : ℕ → C(X, M)} {qlim : C(X, M)} {φ : ℕ → ℕ}
    (hconv : Tendsto (q ∘ φ) atTop (𝓝 qlim))
    (hlφ : Tendsto (fun k => l (φ k)) atTop (𝓝 L))
    (hq_lip : ∀ n, LipschitzOnWith (NNReal.mk (l n) (hl n)) (q n) univ) :
    LipschitzOnWith (NNReal.mk L hL) qlim univ := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro s _ t _
  simp only [NNReal.coe_mk]
  have hleft : Tendsto (fun k => dist (q (φ k) s) (q (φ k) t)) atTop
      (𝓝 (dist (qlim s) (qlim t))) := by
    have hc : Continuous fun f : C(X, M) => dist (f s) (f t) :=
      (continuous_eval_const s).dist (continuous_eval_const t)
    exact (hc.tendsto qlim).comp hconv
  have hright : Tendsto (fun k => l (φ k) * dist s t) atTop (𝓝 (L * dist s t)) :=
    hlφ.mul tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun k => ?_)
  have hk : dist (q (φ k) s) (q (φ k) t) ≤ l (φ k) * dist s t := by
    have hle := (hq_lip (φ k)).dist_le_mul s (mem_univ s) t (mem_univ t)
    simpa only [NNReal.coe_mk] using hle
  exact hk

/-- If a sequence of maps that agree at two points converges uniformly, then the limit has the
same value at the two points. -/
theorem apply_eq_of_tendsto_of_forall_eq {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    {q : ℕ → C(X, M)} {qlim : C(X, M)} {φ : ℕ → ℕ} {a b : X}
    (hconv : Tendsto (q ∘ φ) atTop (𝓝 qlim)) (hq_eq : ∀ n, q n a = q n b) :
    qlim a = qlim b := by
  have hevala : Tendsto (fun k => q (φ k) a) atTop (𝓝 (qlim a)) :=
    ((continuous_eval_const a).tendsto qlim).comp hconv
  have hevalb : Tendsto (fun k => q (φ k) b) atTop (𝓝 (qlim b)) :=
    ((continuous_eval_const b).tendsto qlim).comp hconv
  have heq : (fun k => q (φ k) a) = (fun k => q (φ k) b) :=
    funext fun k => hq_eq (φ k)
  rw [heq] at hevala
  exact tendsto_nhds_unique hevala hevalb

end TauCeti
