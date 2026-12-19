/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CantorScheme
public import TauCeti.Topology.MetricSpace.FsigmaPartition
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Order.Disjointed
public import Mathlib.Data.Nat.Pairing

/-!
# Polish spaces as continuous bijective images of closed Baire subsets

Countable disjoint Fσ partitions of small diameter, with each child's closure
inside its parent, give a complete shrinking scheme. Its domain is closed, and
its induced map is a continuous bijection.

## References

* A. Tserunyan, *Introduction to Descriptive Set Theory*, Theorem 5.7.
-/

public section

open Set Function Filter Topology TopologicalSpace PiNat

namespace TauCeti

section Metric

variable {X : Type*} [MetricSpace X] [SeparableSpace X]

variable [Nonempty X]

/-- Recursively split each Fσ node into disjoint small Fσ children. -/
private noncomputable def fsScheme : List ℕ → {F : Set X // IsGδ Fᶜ}
  | [] => ⟨univ, by simp⟩
  | a :: l =>
    let h := exists_pairwise_disjoint_fσ_partition_of_dist_lt (fsScheme l).property
      (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) l.length)
    ⟨Classical.choose h a, (Classical.choose_spec h).1 a⟩

/-- The recursive scheme retains the complete partition specification at each node. -/
private theorem fsScheme_spec (l : List ℕ) :
    (∀ a, closure (fsScheme (X := X) (a :: l)).val ⊆ (fsScheme l).val) ∧
      Pairwise (fun a b ↦ Disjoint (fsScheme (X := X) (a :: l)).val
        (fsScheme (b :: l)).val) ∧
      (⋃ a, (fsScheme (X := X) (a :: l)).val) = (fsScheme l).val ∧
      ∀ a x y, x ∈ (fsScheme (X := X) (a :: l)).val →
        y ∈ (fsScheme (a :: l)).val → dist x y < (1 / 2 : ℝ) ^ l.length := by
  -- Unfold the cons equation of `fsScheme` explicitly: its `a`-th child at `l` is the `a`-th
  -- piece of the splitting step, so the specification is that choice's `Classical.choose_spec`.
  simp only [fsScheme]
  exact (Classical.choose_spec (exists_pairwise_disjoint_fσ_partition_of_dist_lt
    (fsScheme l).property (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) l.length))).2

/-- The geometric diameter bounds make the recursive scheme shrink along every branch. -/
private theorem fsScheme_vanishingDiam :
    CantorScheme.VanishingDiam (fun l ↦ (fsScheme (X := X) l).val) := by
  have hpow : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  intro x
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 hpow δ hδ
  refine ⟨N + 1, ?_⟩
  intro m hm
  cases m with
  | zero => omega
  | succ n =>
    have hbound : Metric.ediam (fsScheme (X := X) (res x (n + 1))).val ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      simpa only [res_succ, res_length] using Metric.ediam_le_of_forall_dist_le
        (fun u hu v hv ↦ ((fsScheme_spec (X := X) (res x n)).2.2.2
          (x n) u v hu hv).le)
    exact hbound.trans (hN n (by omega))

variable [CompleteSpace X]

omit [CompleteSpace X] in
/-- Every point chooses a branch of the countable partitions. -/
private theorem fsScheme_surjective :
    Surjective (CantorScheme.inducedMap (fun l ↦ (fsScheme (X := X) l).val)).2 := by
  classical
  intro z
  let q : ℕ → {l : List ℕ // z ∈ (fsScheme (X := X) l).val} := fun n ↦
    Nat.rec ⟨[], by simp [fsScheme]⟩ (fun _ q ↦
      let h : ∃ a, z ∈ (fsScheme (X := X) (a :: q.val)).val := by
        have hz := q.property
        rw [← (fsScheme_spec q.val).2.2.1] at hz
        exact mem_iUnion.1 hz
      ⟨Classical.choose h :: q.val, Classical.choose_spec h⟩) n
  let x : ℕ → ℕ := fun n ↦ (q (n + 1)).val.head!
  -- `q (n + 1)` reduces by the `Nat.rec` successor branch to a subtype whose value is a cons,
  -- and `List.head!` of that cons is its head, so the two sides are definitionally equal.
  have hq (n : ℕ) : (q (n + 1)).val = x n :: (q n).val := by rfl
  have hres (n : ℕ) : res x n = (q n).val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [res_succ, hq, ih]
  have hz (n : ℕ) : z ∈ (fsScheme (X := X) (res x n)).val := by
    rw [hres]
    exact (q n).property
  have hx : x ∈ (CantorScheme.inducedMap
      (fun l ↦ (fsScheme (X := X) l).val)).1 := ⟨z, mem_iInter.2 hz⟩
  refine ⟨⟨x, hx⟩, ?_⟩
  by_contra hne
  obtain ⟨n, hn⟩ := (fsScheme_vanishingDiam (X := X)).dist_lt _ (dist_pos.2 hne) x
  exact (lt_irrefl _) (hn _ (CantorScheme.map_mem ⟨x, hx⟩ n) z (hz n))

/-- The complete scheme yields a closed Baire domain with a continuous bijective map. -/
private theorem exists_closed_baire_bijection_metric :
    ∃ C : Set (ℕ → ℕ), IsClosed C ∧ ∃ f : C → X, Continuous f ∧ Bijective f := by
  let A : List ℕ → Set X := fun l ↦ (fsScheme l).val
  have hdiam : CantorScheme.VanishingDiam A := fsScheme_vanishingDiam
  have hanti : CantorScheme.ClosureAntitone A := fun l ↦ (fsScheme_spec l).1
  have hdis : CantorScheme.Disjoint A := fun l ↦ (fsScheme_spec l).2.1
  exact ⟨(CantorScheme.inducedMap A).1, hdiam.isClosed_domain hanti,
    (CantorScheme.inducedMap A).2, hdiam.map_continuous,
    hdis.map_injective, fsScheme_surjective⟩

end Metric

/-- Every Polish space is a continuous bijective image of a closed subset of Baire space. -/
theorem exists_continuous_bijective_of_isClosed_baire (X : Type*) [TopologicalSpace X]
    [PolishSpace X] :
    ∃ C : Set (ℕ → ℕ), IsClosed C ∧ ∃ f : C → X, Continuous f ∧ Bijective f := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    -- The empty subtype of Baire space is discrete, so every map out of it is continuous.
    exact ⟨∅, isClosed_empty, fun x ↦ isEmptyElim x, continuous_of_discreteTopology,
      fun x ↦ isEmptyElim x, fun y ↦ isEmptyElim y⟩
  | inr h =>
    let := upgradeIsCompletelyMetrizable X
    exact exists_closed_baire_bijection_metric

end TauCeti
