/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CantorScheme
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

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- Disjointifying sets that are both Gδ and Fσ preserves the Fσ property. -/
private theorem isGδ_compl_disjointed {B : ℕ → Set X}
    (hB : ∀ i, IsGδ (B i)) (hBc : ∀ i, IsGδ (B i)ᶜ) (i : ℕ) :
    IsGδ (disjointed B i)ᶜ := by
  classical
  have heq : (disjointed B i)ᶜ = (B i)ᶜ ∪ ⋃ j ∈ Finset.range i, B j := by
    ext x
    simp [disjointed_eq_inter_compl]
  rw [heq]
  exact (hBc i).union (IsGδ.biUnion (Finset.range i).finite_toSet fun j _ ↦ hB j)

/-- The complement of a Gδ set is a countable union of closed sets. -/
private theorem exists_closed_cover {F : Set X} (hF : IsGδ Fᶜ) :
    ∃ K : ℕ → Set X, (∀ i, IsClosed (K i)) ∧ ⋃ i, K i = F := by
  obtain ⟨U, hU, hFU⟩ := hF.eq_iInter_nat
  refine ⟨fun i ↦ (U i)ᶜ, fun i ↦ (hU i).isClosed_compl, ?_⟩
  rw [← compl_iInter, ← hFU, compl_compl]

end Topology

section Metric

variable {X : Type*} [MetricSpace X] [SeparableSpace X]

/-- A separable nonempty metric space has a countable cover by small open balls. -/
private theorem exists_ball_cover [Nonempty X] {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℕ → X, ⋃ i, Metric.ball (u i) (ε / 3) = univ := by
  obtain ⟨u, hu⟩ := exists_dense_seq X
  refine ⟨u, iUnion_eq_univ_iff.2 fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hu.exists_dist_lt x (by positivity : 0 < ε / 3)
  exact ⟨i, hi⟩

/-- An Fσ set has a disjoint small-diameter Fσ cover with closures inside that set. -/
private theorem exists_fs_partition [Nonempty X] {F : Set X} (hF : IsGδ Fᶜ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℕ → Set X, (∀ i, IsGδ (V i)ᶜ) ∧ (∀ i, closure (V i) ⊆ F) ∧
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ (⋃ i, V i) = F ∧
      ∀ i x y, x ∈ V i → y ∈ V i → dist x y < ε := by
  classical
  obtain ⟨K, hK, hKF⟩ := exists_closed_cover hF
  obtain ⟨u, hu⟩ := exists_ball_cover (X := X) hε
  let B : ℕ → Set X := fun i ↦ Metric.ball (u i) (ε / 3)
  let V : ℕ → Set X := fun i ↦ disjointed K (Nat.unpair i).1 ∩
    disjointed B (Nat.unpair i).2
  have hVK i : IsGδ (disjointed K i)ᶜ := isGδ_compl_disjointed
    (fun j ↦ (hK j).isGδ) (fun j ↦ (hK j).isOpen_compl.isGδ) i
  have hVB i : IsGδ (disjointed B i)ᶜ := isGδ_compl_disjointed
    (fun j ↦ Metric.isOpen_ball.isGδ)
    (fun j ↦ Metric.isOpen_ball.isClosed_compl.isGδ) i
  have hKsub i : K i ⊆ F := by
    rw [← hKF]
    exact subset_iUnion K i
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [V, compl_inter] using (hVK (Nat.unpair i).1).union
      (hVB (Nat.unpair i).2)
  · intro i
    exact (closure_minimal (inter_subset_left.trans
      (disjointed_subset K (Nat.unpair i).1)) (hK _)).trans (hKsub _)
  · intro i j hij
    by_cases h₁ : (Nat.unpair i).1 = (Nat.unpair j).1
    · have h₂ : (Nat.unpair i).2 ≠ (Nat.unpair j).2 := by
        intro h₂
        apply hij
        simpa using congrArg (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) (Prod.ext h₁ h₂)
      exact (disjoint_disjointed B h₂).mono inter_subset_right inter_subset_right
    · exact (disjoint_disjointed K h₁).mono inter_subset_left inter_subset_left
  · ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact hKsub _ (disjointed_subset K _ hi.1)
    · have hxK : x ∈ ⋃ k, disjointed K k := by rwa [iUnion_disjointed, hKF]
      have hxB : x ∈ ⋃ m, disjointed B m := by rw [iUnion_disjointed, hu]; trivial
      obtain ⟨k, hk⟩ := mem_iUnion.1 hxK
      obtain ⟨m, hm⟩ := mem_iUnion.1 hxB
      exact mem_iUnion.2 ⟨Nat.pair k m, by simpa [V] using And.intro hk hm⟩
  · intro i x y hx hy
    have hxB : dist x (u (Nat.unpair i).2) < ε / 3 :=
      Metric.mem_ball.1 (disjointed_subset B _ hx.2)
    have hyB : dist (u (Nat.unpair i).2) y < ε / 3 := by
      simpa only [dist_comm] using Metric.mem_ball.1 (disjointed_subset B _ hy.2)
    linarith [dist_triangle x (u (Nat.unpair i).2) y]

variable [Nonempty X]

/-- Recursively split each Fσ node into disjoint small Fσ children. -/
private noncomputable def fsScheme : List ℕ → {F : Set X // IsGδ Fᶜ}
  | [] => ⟨univ, by simp⟩
  | a :: l =>
    let h := exists_fs_partition (fsScheme l).property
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
  exact (Classical.choose_spec (exists_fs_partition (fsScheme l).property
    (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) l.length))).2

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
  exact ⟨(CantorScheme.inducedMap A).1, CantorScheme.isClosed_domain hdiam hanti,
    (CantorScheme.inducedMap A).2, hdiam.map_continuous,
    hdis.map_injective, fsScheme_surjective⟩

end Metric

/-- Every Polish space is a continuous bijective image of a closed subset of Baire space. -/
theorem exists_continuous_bijective_of_isClosed_baire (X : Type*) [TopologicalSpace X]
    [PolishSpace X] :
    ∃ C : Set (ℕ → ℕ), IsClosed C ∧ ∃ f : C → X, Continuous f ∧ Bijective f := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h =>
    let f : (∅ : Set (ℕ → ℕ)) → X := fun x ↦ False.elim x.property
    refine ⟨∅, isClosed_empty, f, continuous_iff_continuousAt.2
      (fun x ↦ False.elim x.property), ?_, ?_⟩
    · intro x
      exact False.elim x.property
    · intro y
      exact isEmptyElim y
  | inr h =>
    let := upgradeIsCompletelyMetrizable X
    exact exists_closed_baire_bijection_metric

end TauCeti
