/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Data.Nat.Nth
import Mathlib.Topology.InductiveDimension.Functions
import TauCeti.Topology.InductiveDimension.Pi
import TauCeti.Topology.Separation.DisjointCover

/-!
# Zero-dimensional Polish spaces are the closed subspaces of Baire space

A topological space admits a closed embedding into Baire space `ℕ → ℕ` if and only if it is a
zero-dimensional Polish space (`TauCeti.exists_isClosedEmbedding_baire_iff`). Up to homeomorphism,
the zero-dimensional Polish spaces are thus exactly the closed subsets of Baire space, and
statements about closed subsets of `ℕ → ℕ` transfer to every zero-dimensional Polish space along
such an embedding.

The embedding is assembled from countable clopen partitions of small mesh. In a second countable
pseudometric zero-dimensional space, the cover by balls of radius `ε / 2` is refined by a partition
into countably many clopen pieces
(`TopologicalSpace.IsOpenCover.exists_continuous_nat_subordinate`). Recording the index of the piece
containing a point is a continuous map to `ℕ` such that any two points in the same fibre are at
distance less than `ε` (`TauCeti.exists_continuous_nat_dist_lt`).
For a complete metric, the maps for `ε = 1 / (n + 1)` are the coordinates of a closed embedding into
`ℕ → ℕ` (`TauCeti.exists_isClosedEmbedding_nat_nat`): points with the same `n`-th coordinate are
`1 / (n + 1)`-close, so a sequence whose images converge is Cauchy. No refinement between the
partitions at different scales is needed.

A clopen set that is not compact can moreover be partitioned into infinitely many nonempty clopen
pieces of small mesh (`IsClopen.exists_nat_partition_of_not_isCompact`): refine an open cover of it
without finite subcover, and note that the pieces meeting it cannot be finitely many. This is the
splitting step of the characterization of Baire space among zero-dimensional Polish spaces.

## Main results

* `TauCeti.exists_continuous_nat_dist_lt`: a second countable zero-dimensional pseudometric space
  has, for each `ε > 0`, a continuous map to `ℕ` such that any two points in the same fibre are at
  distance less than `ε`.
* `IsClopen.exists_nat_partition_of_not_isCompact`: in a second countable zero-dimensional
  pseudometric space, a clopen set that is not compact is, for each `ε > 0`, a disjoint union of
  infinitely many nonempty clopen sets of mesh less than `ε`.
* `TauCeti.exists_isClosedEmbedding_nat_nat`: a zero-dimensional Polish space admits a closed
  embedding into `ℕ → ℕ`.
* `TauCeti.exists_isClosedEmbedding_baire_iff`: a space admits a closed embedding into `ℕ → ℕ` if
  and only if it is a zero-dimensional Polish space.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Theorem 7.8.
-/

public section

open Filter Function Set Topology TopologicalSpace

universe u

namespace TauCeti

/-- **Countable clopen partitions of small mesh.** In a second countable zero-dimensional
pseudometric space, for every `ε > 0` there is a continuous map `c` to `ℕ`, that is a partition into
countably many clopen sets `c ⁻¹' {i}`, such that any two points in the same fibre are at distance
less than `ε`. -/
theorem exists_continuous_nat_dist_lt {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [ZeroDimensionalSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ c : X → ℕ, Continuous c ∧ ∀ x y, c x = c y → dist x y < ε := by
  -- Refine the cover by balls of radius `ε / 2`.
  have hU := IsOpenCover.of_sets (fun x : X => Metric.isOpen_ball)
    (iUnion_eq_univ_iff.2 fun x => ⟨x, Metric.mem_ball_self (half_pos hε)⟩)
  obtain ⟨c, hc, hcU⟩ := hU.exists_continuous_nat_subordinate
  refine ⟨c, hc, fun x y h => ?_⟩
  obtain ⟨z, hz⟩ := hcU x
  calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
    _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.1 (hz rfl)) (Metric.mem_ball'.1 (hz h.symm))
    _ = ε := add_halves ε

/-- A clopen set `U` that is not compact, in a second countable zero-dimensional pseudometric space,
meets infinitely many fibres of some continuous map `c` to `ℕ` whose fibres through points of `U`
have mesh less than `ε`. -/
private theorem exists_continuous_nat_infinite_image {X : Type u} [PseudoMetricSpace X]
    [SecondCountableTopology X] [ZeroDimensionalSpace X] {U : Set X} (hU : IsClopen U)
    (hUc : ¬IsCompact U) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : X → ℕ, Continuous c ∧ (c '' U).Infinite ∧ ∀ x ∈ U, ∀ y, c y = c x → dist x y < ε := by
  classical
  -- An open cover `V` of `U` without finite subcover.
  obtain ⟨ι, V, hVo, hUV, hfin⟩ : ∃ (ι : Type u) (V : ι → Set X), (∀ i, IsOpen (V i)) ∧
      U ⊆ ⋃ i, V i ∧ ∀ t : Finset ι, ¬U ⊆ ⋃ i ∈ t, V i := by
    by_contra! h
    exact hUc (isCompact_of_finite_subcover fun V hVo hUV ↦ h _ V hVo hUV)
  -- Refine the cover of `X` by `Uᶜ` and the sets `V i ∩ ball x (ε / 2)` by a clopen partition.
  let W : Option (ι × X) → Set X := fun o ↦ o.elim Uᶜ fun q ↦ V q.1 ∩ Metric.ball q.2 (ε / 2)
  have hWo : ∀ o, IsOpen (W o) := fun o ↦ by
    cases o with
    | none => exact hU.isClosed.isOpen_compl
    | some q => exact (hVo q.1).inter Metric.isOpen_ball
  have hW : ⋃ o, W o = univ := iUnion_eq_univ_iff.2 fun x ↦ by
    by_cases hx : x ∈ U
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hUV hx)
      exact ⟨some (i, x), hi, Metric.mem_ball_self (half_pos hε)⟩
    · exact ⟨none, hx⟩
  obtain ⟨c, hc, hcW⟩ := (IsOpenCover.of_sets hWo hW).exists_continuous_nat_subordinate
  -- The fibre through a point of `U` lies in some `V i ∩ ball z (ε / 2)`.
  have hsmall : ∀ x ∈ U, ∃ i z, c ⁻¹' {c x} ⊆ V i ∩ Metric.ball z (ε / 2) := by
    intro x hx
    obtain ⟨o, ho⟩ := hcW x
    cases o with
    | none => exact absurd (ho (mem_preimage.2 rfl)) (not_not.2 hx)
    | some q => exact ⟨q.1, q.2, ho⟩
  obtain ⟨x₀, hx₀⟩ : U.Nonempty := by
    by_contra! h
    exact hUc (by rw [h]; exact isCompact_empty)
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty ι := (mem_iUnion.1 (hUV hx₀)).nonempty
  choose! r z hrz using hsmall
  refine ⟨c, hc, fun hS ↦ ?_, fun x hx y hy ↦ ?_⟩
  · -- Finitely many fibres meeting `U` would give a finite subcover of `V`.
    refine hfin ((hS.image fun k ↦ r (invFunOn c U k)).toFinset) fun x hx ↦ ?_
    have hk : c x ∈ c '' U := mem_image_of_mem c hx
    refine mem_iUnion₂.2 ⟨_, (Finite.mem_toFinset _).2 (mem_image_of_mem _ hk), ?_⟩
    exact (hrz _ (invFunOn_mem hk) (invFunOn_eq hk).symm).1
  · calc dist x y ≤ dist x (z x) + dist y (z x) := dist_triangle_right x y (z x)
      _ < ε / 2 + ε / 2 := add_lt_add (hrz x hx rfl).2 (hrz x hx hy).2
      _ = ε := add_halves ε

/-- **Infinite clopen partitions of small mesh.** In a second countable zero-dimensional
pseudometric space, a clopen set `U` that is not compact is, for every `ε > 0`, the union of
pairwise disjoint nonempty clopen sets `P 0, P 1, …`, any two points of each of which are at
distance less than `ε`. -/
theorem _root_.IsClopen.exists_nat_partition_of_not_isCompact {X : Type u} [PseudoMetricSpace X]
    [SecondCountableTopology X] [ZeroDimensionalSpace X] {U : Set X} (hU : IsClopen U)
    (hUc : ¬IsCompact U) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ → Set X, (∀ i, IsClopen (P i)) ∧ (∀ i, (P i).Nonempty) ∧
      Pairwise (Disjoint on P) ∧ ⋃ i, P i = U ∧ ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, dist x y < ε := by
  obtain ⟨c, hc, hS, hdist⟩ := exists_continuous_nat_infinite_image hU hUc hε
  -- The pieces are the nonempty traces on `U` of the fibres of `c`, listed in increasing order.
  refine ⟨fun k ↦ c ⁻¹' {Nat.nth (· ∈ c '' U) k} ∩ U,
    fun k ↦ ((isClopen_discrete _).preimage hc).inter hU, fun k ↦ ?_, fun k l hkl ↦ ?_, ?_,
    fun k x hx y hy ↦ hdist x hx.2 y (hy.1.trans hx.1.symm)⟩
  · obtain ⟨x, hx, hcx⟩ := Nat.nth_mem_of_infinite hS k
    exact ⟨x, hcx, hx⟩
  · exact disjoint_left.2 fun x hx hy ↦ hkl (Nat.nth_injective hS (hx.1.symm.trans hy.1))
  · ext x
    refine ⟨fun hx ↦ (mem_iUnion.1 hx).elim fun _ h ↦ h.2, fun hx ↦ ?_⟩
    obtain ⟨k, hk⟩ : c x ∈ range (Nat.nth (· ∈ c '' U)) := by
      rw [Nat.range_nth_of_infinite (p := (· ∈ c '' U)) hS]
      exact mem_image_of_mem c hx
    exact mem_iUnion.2 ⟨k, hk.symm, hx⟩

/-- **Zero-dimensional Polish spaces embed as closed subsets of Baire space.** Every
zero-dimensional Polish space admits a closed embedding into `ℕ → ℕ`. -/
theorem exists_isClosedEmbedding_nat_nat {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [ZeroDimensionalSpace X] :
    ∃ f : X → ℕ → ℕ, IsClosedEmbedding f := by
  let := upgradeIsCompletelyMetrizable X
  choose c hc hcdist using fun n : ℕ =>
    exists_continuous_nat_dist_lt (X := X) n.one_div_pos_of_nat
  have hcont : Continuous fun x n => c n x := continuous_pi hc
  -- Points with the same `n`-th coordinate are `1 / (n + 1)`-close, for every `n`.
  refine ⟨fun x n => c n x, ⟨isInducing_iff_nhds.2 fun x => ?_, fun x y h => ?_⟩, ?_⟩
  · refine le_antisymm (hcont.tendsto x).le_comap fun U hU => ?_
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨(fun p => p n) ⁻¹' {c n x}, (isOpen_discrete {c n x}).preimage (continuous_apply n)
      |>.mem_nhds rfl, fun y hy => hεU ?_⟩
    exact Metric.mem_ball.2 ((hcdist n y x hy).trans hn)
  · refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ((hcdist n x y (congr_fun h n)).trans hn).le
  · -- A sequence whose images converge is Cauchy; its limit is mapped to the limit of the images.
    refine IsSeqClosed.isClosed fun u y hu hy => ?_
    choose x hx using hu
    obtain rfl : u = fun k n => c n (x k) := funext fun k => (hx k).symm
    have hcoord : ∀ n, ∀ᶠ k in atTop, c n (x k) = y n := fun n => by
      simpa [nhds_discrete] using tendsto_pi_nhds.1 hy n
    have hcauchy : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hcoord n)
      exact ⟨N, fun k hk => (hcdist n _ _ ((hN k hk).trans (hN N le_rfl).symm)).trans hn⟩
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨z, tendsto_nhds_unique ((hcont.tendsto z).comp hz) ?_⟩
    simpa [Function.comp_def] using hy

/-- **Closed subspaces of Baire space.** A topological space admits a closed embedding into
Baire space `ℕ → ℕ` if and only if it is a zero-dimensional Polish space. -/
theorem exists_isClosedEmbedding_baire_iff (X : Type*) [TopologicalSpace X] :
    (∃ f : X → ℕ → ℕ, IsClosedEmbedding f) ↔ PolishSpace X ∧ ZeroDimensionalSpace X := by
  refine ⟨fun ⟨f, hf⟩ => ⟨hf.polishSpace, ?_⟩, fun ⟨_, _⟩ => exists_isClosedEmbedding_nat_nat⟩
  exact zeroDimensionalSpace_def.2
    (hf.isInducing.hasSmallInductiveDimensionLT (zeroDimensionalSpace_def.1 inferInstance))

end TauCeti
