/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Topology.Clopen
import Mathlib.Topology.InductiveDimension.Functions
import TauCeti.Topology.InductiveDimension.Pi

/-!
# Zero-dimensional Polish spaces are the closed subspaces of Baire space

A topological space admits a closed embedding into Baire space `ℕ → ℕ` if and only if it is a
zero-dimensional Polish space (`TauCeti.exists_isClosedEmbedding_baire_iff`). Up to homeomorphism,
the zero-dimensional Polish spaces are thus exactly the closed subsets of Baire space, and
statements about closed subsets of `ℕ → ℕ` transfer to every zero-dimensional Polish space along
such an embedding.

The embedding is assembled from countable clopen partitions of small mesh. In a second countable
pseudometric zero-dimensional space, the clopen sets of diameter less than `ε` cover the space and
countably many of them suffice, and removing from each one the earlier ones gives a partition into
countably many clopen pieces. Recording the index of the piece containing a point is a continuous
map to `ℕ` whose fibres have diameter less than `ε` (`TauCeti.exists_continuous_nat_dist_lt`).
For a complete metric, the maps for `ε = 1 / (n + 1)` are the coordinates of a closed embedding into
`ℕ → ℕ` (`TauCeti.exists_isClosedEmbedding_nat_nat`): points with the same `n`-th coordinate are
`1 / (n + 1)`-close, so a sequence whose images converge is Cauchy. No refinement between the
partitions at different scales is needed.

## Main results

* `TauCeti.exists_continuous_nat_dist_lt`: a second countable zero-dimensional pseudometric space
  has, for each `ε > 0`, a continuous map to `ℕ` whose fibres have diameter less than `ε`.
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
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ => 0, continuous_const, fun x => isEmptyElim x⟩
  -- The clopen sets of diameter less than `ε` cover `X`; countably many `e 0, e 1, …` do.
  set S : Set (Set X) := {U | IsClopen U ∧ ∀ x ∈ U, ∀ y ∈ U, dist x y < ε}
  have hcover : ⋃₀ S = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨V, hV, hxV, hVball⟩ := exists_isClopen_mem_of_isOpen Metric.isOpen_ball
      (Metric.mem_ball_self (x := x) (half_pos hε))
    refine ⟨V, ⟨hV, fun y hy z hz => ?_⟩, hxV⟩
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ < ε / 2 + ε / 2 :=
        add_lt_add (Metric.mem_ball.1 (hVball hy)) (Metric.mem_ball'.1 (hVball hz))
      _ = ε := add_halves ε
  obtain ⟨T, hTc, hTS, hT⟩ := isOpen_sUnion_countable S fun U hU => hU.1.isOpen
  replace hT : ⋃₀ T = univ := hT.trans hcover
  obtain ⟨e, rfl⟩ := hTc.exists_eq_range <| by
    obtain ⟨x⟩ := hX
    obtain ⟨U, hU, -⟩ := mem_sUnion.1 (hT ▸ mem_univ x)
    exact ⟨U, hU⟩
  have he : ∀ i, e i ∈ S := fun i => hTS (mem_range_self i)
  have hmem : ∀ x, ∃ i, x ∈ e i := fun x => mem_iUnion.1 (by rw [← sUnion_range, hT]; trivial)
  -- The index of the first `e i` containing a point is the required map.
  refine ⟨fun x => Nat.find (hmem x), continuous_discrete_rng.2 fun i => ?_, fun x y h => ?_⟩
  · have : (fun x => Nat.find (hmem x)) ⁻¹' {i} = e i \ ⋃ j ∈ Iio i, e j := by
      ext x
      simp [Nat.find_eq_iff]
    rw [this]
    exact (he i).1.isOpen.sdiff ((finite_Iio i).isClosed_biUnion fun j _ => (he j).1.isClosed)
  · refine (he _).2 x (Nat.find_spec (hmem x)) y ?_
    rw [show Nat.find (hmem x) = Nat.find (hmem y) from h]
    exact Nat.find_spec (hmem y)

variable {X : Type*} [TopologicalSpace X]

/-- **Zero-dimensional Polish spaces embed as closed subsets of Baire space.** Every
zero-dimensional Polish space admits a closed embedding into `ℕ → ℕ`. -/
theorem exists_isClosedEmbedding_nat_nat [PolishSpace X] [ZeroDimensionalSpace X] :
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
theorem exists_isClosedEmbedding_baire_iff :
    (∃ f : X → ℕ → ℕ, IsClosedEmbedding f) ↔ PolishSpace X ∧ ZeroDimensionalSpace X := by
  refine ⟨fun ⟨f, hf⟩ => ⟨hf.polishSpace, ?_⟩, fun ⟨_, _⟩ => exists_isClosedEmbedding_nat_nat⟩
  exact zeroDimensionalSpace_def.2
    (hf.isInducing.hasSmallInductiveDimensionLT (zeroDimensionalSpace_def.1 inferInstance))

end TauCeti
