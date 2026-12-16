/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.MetricSpace.Polish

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

## Main results

* `TauCeti.exists_continuous_nat_dist_lt`: a second countable zero-dimensional pseudometric space
  has, for each `ε > 0`, a continuous map to `ℕ` such that any two points in the same fibre are at
  distance less than `ε`.
* `TauCeti.exists_isClosedEmbedding_nat_nat`: a zero-dimensional Polish space admits a closed
  embedding into `ℕ → ℕ`.
* `TauCeti.exists_isClosedEmbedding_baire_iff`: a space admits a closed embedding into `ℕ → ℕ` if
  and only if it is a zero-dimensional Polish space.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Theorem 7.8.
-/

public section

open Filter Set Topology TopologicalSpace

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
