/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Closed embeddings in Baire space

A topological space is a zero-dimensional Polish space if and only if it admits a
closed embedding in Baire space `ℕ → ℕ`. A complete compatible metric and countable
clopen partitions of arbitrarily small diameter give the embedding.

## Main results

* `TauCeti.exists_isClosedEmbedding_baire`: the closed embedding of a zero-dimensional
  Polish space in Baire space.
* `TauCeti.exists_isClosedEmbedding_baire_iff`: the characterisation by closed embeddings.

## References

* A. Tserunyan, *Introduction to Descriptive Set Theory*, Theorem 5.6.
-/

public section

open Set Filter Function Topology TopologicalSpace

namespace TauCeti

section Metric

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [ZeroDimensionalSpace X]

/-- A countable clopen cover can be enumerated, allowing empty sets in unused positions. -/
private theorem exists_clopen_cover_dist_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ → Set X, (∀ i, IsClopen (B i)) ∧ (∀ x, ∃ i, x ∈ B i) ∧
      ∀ i x y, x ∈ B i → y ∈ B i → dist x y < ε := by
  classical
  choose U hU using fun x : X ↦ exists_isClopen_mem_of_isOpen
    (Metric.isOpen_ball (x := x) (ε := ε / 2)) (Metric.mem_ball_self (half_pos hε))
  obtain ⟨t, ht, htU⟩ := TopologicalSpace.countable_cover_nhds
    (fun x ↦ (hU x).1.isOpen.mem_nhds (hU x).2.1)
  let : Countable t := ht.to_subtype
  let : Encodable t := Encodable.ofCountable t
  let B : ℕ → Set X := fun i ↦ (Encodable.decode (α := t) i).elim ∅ (fun x ↦ U x)
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i
    cases h : Encodable.decode (α := t) i with
    | none => simpa [B, h] using (isClopen_empty : IsClopen (∅ : Set X))
    | some x => simpa [B, h] using (hU x).1
  · intro x
    have hx : x ∈ ⋃ y ∈ t, U y := htU ▸ mem_univ x
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
    exact ⟨Encodable.encode (⟨y, hy⟩ : t), by simpa [B] using hxy⟩
  · intro i x y hx hy
    cases h : Encodable.decode (α := t) i with
    | none => simp [B, h] at hx
    | some z =>
      have hx' : dist x z < ε / 2 :=
        Metric.mem_ball.1 ((hU z).2.2 (by simpa [B, h] using hx))
      have hy' : dist (z : X) y < ε / 2 := by
        simpa [Metric.mem_ball, dist_comm] using
          (hU z).2.2 (by simpa [B, h] using hy)
      exact (dist_triangle x z y).trans_lt (by
        have := add_lt_add hx' hy'
        simpa using this)

/-- The first member of a countable clopen cover containing a point is a continuous code. -/
private theorem exists_continuous_nat_dist_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(X, ℕ), ∀ x y, f x = f y → dist x y < ε := by
  classical
  obtain ⟨B, hB, hcover, hdiam⟩ := exists_clopen_cover_dist_lt (X := X) hε
  let f : X → ℕ := fun x ↦ Nat.find (hcover x)
  have hfiber (i : ℕ) : {x | f x = i} = B i \ ⋃ j ∈ Finset.range i, B j := by
    ext x
    simp [f, Nat.find_eq_iff, not_exists]
  have hopen (i : ℕ) : IsOpen {x | f x = i} := by
    rw [hfiber]
    exact (hB i).isOpen.sdiff
      ((Finset.range i).finite_toSet.isClosed_biUnion fun j _ ↦ (hB j).isClosed)
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ by
    refine (continuousAt_const : ContinuousAt (fun _ : X ↦ f x) x).congr ?_
    filter_upwards [(hopen (f x)).mem_nhds rfl] with y hy
    exact hy.symm
  refine ⟨⟨f, hcont⟩, fun x y hxy ↦ ?_⟩
  change f x = f y at hxy
  exact hdiam (f x) x y (Nat.find_spec (hcover x))
    (by rw [hxy]; exact Nat.find_spec (hcover y))

omit [SecondCountableTopology X] [ZeroDimensionalSpace X] in
/-- Codes with arbitrarily small fibers give an embedding into Baire space. -/
private theorem isEmbedding_natCode {f : ℕ → C(X, ℕ)} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ n x y, f n x = f n y → dist x y < ε n) :
    IsEmbedding (fun x n ↦ f n x) := by
  let F : X → ℕ → ℕ := fun x n ↦ f n x
  have hcont : Continuous F := continuous_pi fun n ↦ (f n).continuous
  have hind : IsInducing F := isInducing_iff_nhds.2 fun x ↦ by
    refine le_antisymm hcont.continuousAt.le_comap ?_
    rw [Filter.le_def]
    intro U hU
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨n, hn⟩ := (hε.eventually (gt_mem_nhds hδ)).exists
    refine mem_comap.2 ⟨{z : ℕ → ℕ | z n = F x n}, ?_, ?_⟩
    · have ho : IsOpen {z : ℕ → ℕ | z n = F x n} :=
        (isOpen_discrete ({F x n} : Set ℕ)).preimage
          (continuous_apply n : Continuous (fun z : ℕ → ℕ ↦ z n))
      exact ho.mem_nhds rfl
    · intro y hy
      exact hδU (lt_trans (hf n y x hy) hn)
  refine ⟨hind, fun x y hxy ↦ ?_⟩
  by_contra hne
  have hd : 0 < dist x y := dist_pos.2 hne
  obtain ⟨n, hn⟩ := (hε.eventually (gt_mem_nhds hd)).exists
  exact (lt_irrefl (dist x y)) ((hf n x y (congrFun hxy n)).trans hn)

omit [SecondCountableTopology X] [ZeroDimensionalSpace X] in
/-- Completeness makes the image of a small-fiber code closed. -/
private theorem isClosed_range_natCode [CompleteSpace X]
    {f : ℕ → C(X, ℕ)} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ n x y, f n x = f n y → dist x y < ε n) :
    IsClosed (range (fun x n ↦ f n x)) := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro y hy
  have hchoose (n : ℕ) : ∃ x : X, (fun k ↦ f k x) ∈ PiNat.cylinder y (n + 1) := by
    obtain ⟨z, hz, x, rfl⟩ := mem_closure_iff.1 hy _
      (PiNat.isOpen_cylinder (fun _ ↦ ℕ) y (n + 1))
      (PiNat.self_mem_cylinder y (n + 1))
    exact ⟨x, hz⟩
  choose x hx using hchoose
  have hcx : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨n, hn⟩ := (hε.eventually (gt_mem_nhds hδ)).exists
    refine ⟨n, fun i hi j hj ↦ lt_trans (hf n (x i) (x j) ?_) hn⟩
    exact (hx i n (by omega)).trans (hx j n (by omega)).symm
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcx
  refine ⟨z, funext fun n ↦ ?_⟩
  apply (isClosed_eq (f n).continuous continuous_const).mem_of_tendsto hz
  filter_upwards [eventually_ge_atTop n] with i hi
  exact hx i n (by omega)

end Metric

/-- Baire space is zero-dimensional: its finite-coordinate cylinders are clopen. -/
private theorem zeroDimensionalSpace_baire : ZeroDimensionalSpace (ℕ → ℕ) := by
  apply ZeroDimensionalSpace.of_isTopologicalBasis (u :=
    {s | ∃ (x : ℕ → ℕ) (n : ℕ), s = PiNat.cylinder x n})
  · rintro s ⟨x, n, rfl⟩
    refine ⟨?_, PiNat.isOpen_cylinder (fun _ ↦ ℕ) x n⟩
    rw [PiNat.cylinder_eq_pi]
    exact isClosed_set_pi fun _ _ ↦ isClosed_singleton
  · exact PiNat.isTopologicalBasis_cylinders (fun _ ↦ ℕ)

variable (X : Type*) [TopologicalSpace X]

/-- Every zero-dimensional Polish space admits a closed embedding in Baire space. -/
theorem exists_isClosedEmbedding_baire [PolishSpace X] [ZeroDimensionalSpace X] :
    ∃ f : X → ℕ → ℕ, IsClosedEmbedding f := by
  let := upgradeIsCompletelyMetrizable X
  choose f hf using fun n : ℕ ↦ exists_continuous_nat_dist_lt (X := X)
    (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)
  have hε : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact ⟨fun x n ↦ f n x, ⟨isEmbedding_natCode hε hf, isClosed_range_natCode hε hf⟩⟩

/-- A space admits a closed embedding in Baire space exactly when it is Polish and
zero-dimensional, including the empty space. -/
theorem exists_isClosedEmbedding_baire_iff :
    (∃ f : X → ℕ → ℕ, IsClosedEmbedding f) ↔ ZeroDimensionalSpace X ∧ PolishSpace X := by
  refine ⟨?_, fun ⟨_, _⟩ ↦ exists_isClosedEmbedding_baire X⟩
  rintro ⟨f, hf⟩
  exact ⟨hf.isEmbedding.isInducing.hasSmallInductiveDimensionLT zeroDimensionalSpace_baire,
    hf.polishSpace⟩

end TauCeti
