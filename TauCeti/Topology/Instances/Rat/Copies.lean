/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Perfect
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Topology.Frontier
import TauCeti.Topology.Instances.CantorSpace.Copies
import TauCeti.Topology.Instances.Rat.Characterization
import TauCeti.Topology.Perfect

/-!
# Copies of the rationals

Sierpiński's theorem (`TauCeti.nonempty_homeomorph_rat_iff`) identifies `ℚ` as the only nonempty
countable metrizable space without isolated points. This file applies it to recognize copies of
`ℚ` among products, subspaces and subsets of ordered spaces.

* A product of two nonempty countable metrizable spaces is homeomorphic to `ℚ` exactly when one
  factor has no isolated point (`TauCeti.nonempty_homeomorph_rat_prod_iff`); so `ℚ × ℚ` and
  `X × ℚ`, for every nonempty countable metrizable `X`, are copies of `ℚ`.
* A space embeds in `ℚ` if and only if it is countable and metrizable
  (`TauCeti.exists_isEmbedding_rat_iff`): a nonempty such space `X` sits in `X × ℚ` as the slice
  `X × {0}`.
* A subset of a metrizable space is homeomorphic to `ℚ` if and only if it is nonempty, countable
  and preperfect (`TauCeti.nonempty_homeomorph_rat_iff_of_metrizableSpace`). This covers
  `ℚ ∩ [0, 1]`, which is the closure in `ℚ` of an open interval.
* A countable dense subset of a densely ordered linear order without endpoints, for instance a
  countable dense subset of `ℝ` such as `ℚ ∪ {√2}`, is homeomorphic to `ℚ` through a strictly
  monotone homeomorphism (`Dense.exists_strictMono_homeomorph_rat`). The subset carries its order
  topology, and Cantor's back-and-forth theorem `Order.iso_of_countable_dense` provides the order
  isomorphism.
* The endpoints of the middle-thirds Cantor set, that is the endpoints of the closed intervals of
  its construction, form the countable union `⋃ n, frontier (preCantorSet n)` of finite sets
  (`TauCeti.finite_frontier_preCantorSet`, by the recursion
  `TauCeti.frontier_preCantorSet_succ_subset`). They lie in the Cantor set and are dense in it
  (`TauCeti.closure_iUnion_frontier_preCantorSet`), so they have no isolated point and form a copy
  of `ℚ` (`TauCeti.nonempty_homeomorph_rat_iUnion_frontier_preCantorSet`).

## References

* W. Sierpiński, *Sur une propriété topologique des ensembles dénombrables denses en soi*,
  Fund. Math. 1 (1920), 11–16.
* M. Francis, *Two topological uniqueness theorems for spaces of real numbers*,
  arXiv:1210.1008 (2012), Theorem 2.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

section Products

/-- **Binary products as copies of `ℚ`.** A product of two nonempty countable metrizable spaces is
homeomorphic to `ℚ` if and only if one of the factors has no isolated point. -/
theorem nonempty_homeomorph_rat_prod_iff [Nonempty X] [Countable X] [MetrizableSpace X]
    [Nonempty Y] [Countable Y] [MetrizableSpace Y] :
    Nonempty (X × Y ≃ₜ ℚ) ↔ PerfectSpace X ∨ PerfectSpace Y := by
  refine ⟨fun ⟨h⟩ ↦ perfectSpace_prod_iff.1 h.symm.perfectSpace, fun h ↦ ?_⟩
  have := perfectSpace_prod_iff.2 h
  exact nonempty_homeomorph_rat

end Products

section Embedding

/-- **Universality of `ℚ`.** A topological space embeds in `ℚ` if and only if it is countable and
metrizable. -/
theorem exists_isEmbedding_rat_iff (X : Type*) [TopologicalSpace X] :
    (∃ f : X → ℚ, IsEmbedding f) ↔ Countable X ∧ MetrizableSpace X := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨hf.injective.countable, hf.metrizableSpace⟩, fun ⟨_, _⟩ ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨isEmptyElim, (IsOpenEmbedding.of_isEmpty _).isEmbedding⟩
  · obtain ⟨e⟩ := nonempty_homeomorph_rat_prod_iff (X := X) (Y := ℚ).2 (Or.inr inferInstance)
    exact ⟨fun x ↦ e (x, 0), e.isEmbedding.comp (isEmbedding_prodMkLeft 0)⟩

end Embedding

section Subsets

/-- **Subsets of a metrizable space as copies of `ℚ`.** A subset of a metrizable space is
homeomorphic to `ℚ` if and only if it is nonempty, countable and preperfect. -/
theorem nonempty_homeomorph_rat_iff_of_metrizableSpace [MetrizableSpace X] (s : Set X) :
    Nonempty (s ≃ₜ ℚ) ↔ s.Nonempty ∧ s.Countable ∧ Preperfect s := by
  rw [nonempty_homeomorph_rat_iff, nonempty_coe_sort, countable_coe_iff,
    ← IsEmbedding.subtypeVal.preperfect_range, Subtype.range_coe]
  exact ⟨fun ⟨hne, hc, _, hs⟩ ↦ ⟨hne, hc, hs⟩, fun ⟨hne, hc, hs⟩ ↦ ⟨hne, hc, inferInstance, hs⟩⟩

end Subsets

end TauCeti

section Order

variable {X : Type*} [TopologicalSpace X] [LinearOrder X] [OrderTopology X] [DenselyOrdered X]
  [NoMinOrder X] [NoMaxOrder X] [Nonempty X]

/-- **Countable dense sets as ordered copies of `ℚ`.** A countable dense subset of a densely ordered
linear order without endpoints, with its order topology, is homeomorphic to `ℚ` through a strictly
monotone homeomorphism. For instance, every countable dense subset of `ℝ` is. -/
theorem Dense.exists_strictMono_homeomorph_rat {s : Set X} (hs : Dense s) (hc : s.Countable) :
    ∃ e : s ≃ₜ ℚ, StrictMono e := by
  have : Countable s := hc.to_subtype
  have : Nonempty s := hs.nonempty.to_subtype
  have : DenselyOrdered s := ⟨fun a b hab ↦ by
    obtain ⟨c, hcs, hc⟩ := hs.exists_between (Subtype.coe_lt_coe.2 hab)
    exact ⟨⟨c, hcs⟩, hc.1, hc.2⟩⟩
  have : NoMaxOrder s := ⟨fun a ↦ by
    obtain ⟨b, hbs, hb⟩ := hs.exists_gt (a : X)
    exact ⟨⟨b, hbs⟩, hb⟩⟩
  have : NoMinOrder s := ⟨fun a ↦ by
    obtain ⟨b, hbs, hb⟩ := hs.exists_lt (a : X)
    exact ⟨⟨b, hbs⟩, hb⟩⟩
  -- The subspace topology of a dense set is its order topology.
  have : OrderTopology s := induced_orderTopology _ Subtype.coe_lt_coe fun hxy ↦ by
    obtain ⟨c, hcs, hc⟩ := hs.exists_between hxy
    exact ⟨⟨c, hcs⟩, hc⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense s ℚ
  exact ⟨e.toHomeomorph, e.strictMono⟩

end Order

namespace TauCeti

section CantorSet

/-- Each stage of the middle-thirds construction is the union of two copies of the previous stage,
shrunk by the homeomorphisms `x ↦ x / 3` and `x ↦ (2 + x) / 3` of `ℝ`, so its frontier lies in the
images of the previous frontier. -/
theorem frontier_preCantorSet_succ_subset (n : ℕ) :
    frontier (preCantorSet (n + 1)) ⊆
      (· / 3) '' frontier (preCantorSet n) ∪
        (fun x ↦ (2 + x) / 3) '' frontier (preCantorSet n) := by
  let h₀ : ℝ ≃ₜ ℝ := Homeomorph.mulRight₀ 3⁻¹ (by norm_num)
  let h₂ : ℝ ≃ₜ ℝ := (Homeomorph.addLeft 2).trans h₀
  have e₀ : (· / 3 : ℝ → ℝ) = ⇑h₀ := funext fun x ↦ div_eq_mul_inv x 3
  have e₂ : (fun x : ℝ ↦ (2 + x) / 3) = ⇑h₂ := funext fun x ↦ div_eq_mul_inv (2 + x) 3
  rw [preCantorSet_succ, e₀, e₂, h₀.image_frontier, h₂.image_frontier]
  exact (frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right)

/-- Each stage of the middle-thirds construction has finitely many endpoints. -/
theorem finite_frontier_preCantorSet (n : ℕ) : (frontier (preCantorSet n)).Finite := by
  induction n with
  | zero => simp [frontier_Icc zero_le_one]
  | succ n ih =>
    exact ((ih.image _).union (ih.image _)).subset (frontier_preCantorSet_succ_subset n)

/-- The endpoints of each stage of the middle-thirds construction lie in the Cantor set. -/
theorem frontier_preCantorSet_subset_cantorSet (n : ℕ) :
    frontier (preCantorSet n) ⊆ cantorSet := by
  induction n with
  | zero =>
    have h1 : ∀ m, (1 : ℝ) ∈ preCantorSet m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => exact Or.inr ⟨1, ihm, by norm_num⟩
    rw [preCantorSet_zero, frontier_Icc zero_le_one, insert_subset_iff, singleton_subset_iff]
    exact ⟨zero_mem_cantorSet, mem_iInter.2 h1⟩
  | succ n ih =>
    refine (frontier_preCantorSet_succ_subset n).trans ?_
    rw [cantorSet_eq_union_halves]
    exact union_subset_union (image_mono ih) (image_mono ih)

/-- The endpoints of the intervals of the middle-thirds construction are dense in the Cantor set:
the closure of their union is the Cantor set. -/
theorem closure_iUnion_frontier_preCantorSet :
    closure (⋃ n, frontier (preCantorSet n)) = cantorSet := by
  refine (closure_minimal (iUnion_subset frontier_preCantorSet_subset_cantorSet)
    isClosed_cantorSet).antisymm fun x hx ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  -- The Cantor set has empty interior, so the ball around `x` leaves some stage; being connected,
  -- the ball then meets the frontier of that stage.
  obtain ⟨y, hyB, hyC⟩ := not_subset.1 fun h : Metric.ball x ε ⊆ cantorSet ↦ by
    simpa [interior_cantorSet] using interior_maximal h Metric.isOpen_ball (Metric.mem_ball_self hε)
  obtain ⟨n, hyn⟩ : ∃ n, y ∉ preCantorSet n := by simpa [cantorSet] using hyC
  obtain ⟨z, hzB, hzF⟩ := (Real.ball_eq_Ioo x ε ▸ isPreconnected_Ioo).inter_frontier_nonempty
    ⟨x, Metric.mem_ball_self hε, mem_iInter.1 hx n⟩ ⟨y, hyB, hyn⟩
  exact ⟨z, mem_iUnion.2 ⟨n, hzF⟩, by rw [dist_comm]; exact hzB⟩

/-- **The endpoints of the Cantor set as a copy of `ℚ`.** The endpoints of the intervals of the
middle-thirds construction, `⋃ n, frontier (preCantorSet n)`, form a space homeomorphic to `ℚ`. -/
theorem nonempty_homeomorph_rat_iUnion_frontier_preCantorSet :
    Nonempty ((⋃ n, frontier (preCantorSet n)) ≃ₜ ℚ) := by
  refine (nonempty_homeomorph_rat_iff_of_metrizableSpace _).2 ⟨⟨0, mem_iUnion.2 ⟨0, ?_⟩⟩,
    countable_iUnion fun n ↦ (finite_frontier_preCantorSet n).countable, ?_⟩
  · simp [frontier_Icc zero_le_one]
  · rw [preperfect_iff_perfect_closure, closure_iUnion_frontier_preCantorSet]
    exact perfect_cantorSet

end CantorSet

end TauCeti
