/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Perfect
import Mathlib.Topology.Algebra.GroupWithZero
import TauCeti.Topology.Frontier
import TauCeti.Topology.Instances.CantorSpace.Characterization
import TauCeti.Topology.Perfect

/-!
# Copies of Cantor space

Brouwer's theorem (`TauCeti.nonempty_homeomorph_cantor_iff`) identifies Cantor space `ℕ → Bool`
as the only nonempty compact metrizable totally disconnected space without isolated points. This
file applies it to recognize copies of Cantor space among products and subspaces.

* A countable product of nonempty compact Hausdorff second countable totally disconnected spaces
  is homeomorphic to Cantor space exactly when it has no isolated point, that is, when infinitely
  many factors are nontrivial or some factor has no isolated point
  (`TauCeti.nonempty_homeomorph_cantor_pi_iff`).
  So `ℕ → Fin 3` and `ℕ → ℕ → Bool` are copies of Cantor space. The same holds for a binary
  product, which is a copy of Cantor space exactly when one factor is
  (`TauCeti.nonempty_homeomorph_cantor_prod_iff`); so `(ℕ → Bool) × Bool` and
  `(ℕ → Bool) × (ℕ → Bool)` are copies of Cantor space.
* By the form of Brouwer's theorem for subsets of a metrizable space
  (`TauCeti.nonempty_homeomorph_cantor_iff_of_metrizableSpace`), in a metrizable totally
  disconnected space, for instance Cantor space itself, every nonempty compact perfect set
  (`Perfect.nonempty_homeomorph_cantor`) and, if the space has no isolated point, every nonempty
  compact open set (`IsOpen.nonempty_homeomorph_cantor`) is a copy of Cantor space. In particular
  every nonempty clopen subset of Cantor space is.
* The middle-thirds Cantor set is perfect and has empty interior (`TauCeti.perfect_cantorSet`,
  `TauCeti.interior_cantorSet`), as the characterization of the copies of Cantor space in the real
  line (`TauCeti.nonempty_homeomorph_cantor_iff_of_real`) reads off from Mathlib's homeomorphism
  `cantorSetHomeomorphNatToBool`. The endpoints of the closed intervals of its construction,
  `⋃ n, frontier (preCantorSet n)`, form a countable union of finite sets
  (`TauCeti.finite_frontier_preCantorSet`, by the recursion
  `TauCeti.frontier_preCantorSet_succ_subset`) that lies in the Cantor set and is dense in it
  (`TauCeti.closure_iUnion_frontier_preCantorSet`).

## References

* M. Francis, *Two topological uniqueness theorems for spaces of real numbers*,
  arXiv:1210.1008 (2012), Theorem 1 and Example 1.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Theorem 7.4.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

section Products

/-- **Countable products as copies of Cantor space.** A countable product of nonempty compact
Hausdorff second countable totally disconnected spaces is homeomorphic to Cantor space `ℕ → Bool`
if and only if infinitely many factors are nontrivial or some factor has no isolated point. -/
theorem nonempty_homeomorph_cantor_pi_iff {ι : Type*} [Countable ι] {π : ι → Type*}
    [∀ i, TopologicalSpace (π i)] [∀ i, Nonempty (π i)] [∀ i, CompactSpace (π i)]
    [∀ i, T2Space (π i)] [∀ i, SecondCountableTopology (π i)]
    [∀ i, TotallyDisconnectedSpace (π i)] :
    Nonempty ((∀ i, π i) ≃ₜ (ℕ → Bool)) ↔
      {i | Nontrivial (π i)}.Infinite ∨ ∃ i, PerfectSpace (π i) := by
  refine ⟨fun ⟨h⟩ ↦ perfectSpace_pi_iff.1 h.symm.perfectSpace, fun h ↦ ?_⟩
  have := perfectSpace_pi_iff.2 h
  exact nonempty_homeomorph_cantor

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Binary products as copies of Cantor space.** A product of two nonempty compact Hausdorff
second countable totally disconnected spaces is homeomorphic to Cantor space `ℕ → Bool` if and only
if one of the factors has no isolated point. -/
theorem nonempty_homeomorph_cantor_prod_iff [Nonempty X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [TotallyDisconnectedSpace X] [Nonempty Y] [CompactSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [TotallyDisconnectedSpace Y] :
    Nonempty (X × Y ≃ₜ (ℕ → Bool)) ↔ PerfectSpace X ∨ PerfectSpace Y := by
  refine ⟨fun ⟨h⟩ ↦ perfectSpace_prod_iff.1 h.symm.perfectSpace, fun h ↦ ?_⟩
  have := perfectSpace_prod_iff.2 h
  exact nonempty_homeomorph_cantor

end Products

section Subsets

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X]

/-- **Perfect sets as copies of Cantor space.** In a metrizable totally disconnected space, for
instance Cantor space `ℕ → Bool` itself, every nonempty compact perfect set is homeomorphic to
Cantor space. -/
theorem _root_.Perfect.nonempty_homeomorph_cantor [TotallyDisconnectedSpace X] {K : Set X}
    (hK : Perfect K) (hc : IsCompact K) (hne : K.Nonempty) : Nonempty (K ≃ₜ (ℕ → Bool)) :=
  (nonempty_homeomorph_cantor_iff_of_metrizableSpace K).2
    ⟨hne, hc, hK, isTotallyDisconnected_of_totallyDisconnectedSpace K⟩

/-- **Compact open sets as copies of Cantor space.** In a metrizable totally disconnected space
without isolated points, every nonempty compact open set is homeomorphic to Cantor space
`ℕ → Bool`. In particular every nonempty clopen subset of Cantor space is. -/
theorem _root_.IsOpen.nonempty_homeomorph_cantor [TotallyDisconnectedSpace X] [PerfectSpace X]
    {U : Set X} (hU : IsOpen U) (hc : IsCompact U) (hne : U.Nonempty) :
    Nonempty (U ≃ₜ (ℕ → Bool)) :=
  Perfect.nonempty_homeomorph_cantor ⟨hc.isClosed, hU.preperfect⟩ hc hne

end Subsets

section CantorSet

/-- The middle-thirds Cantor set is perfect. -/
theorem perfect_cantorSet : Perfect cantorSet :=
  ((nonempty_homeomorph_cantor_iff_of_real cantorSet).1 ⟨cantorSetHomeomorphNatToBool⟩).2.2.1

/-- The middle-thirds Cantor set has empty interior. -/
@[simp]
theorem interior_cantorSet : interior cantorSet = ∅ :=
  ((nonempty_homeomorph_cantor_iff_of_real cantorSet).1 ⟨cantorSetHomeomorphNatToBool⟩).2.2.2

/-- The right endpoint `1` of the unit interval lies in every stage of the middle-thirds
construction. -/
theorem one_mem_preCantorSet (n : ℕ) : (1 : ℝ) ∈ preCantorSet n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [preCantorSet_succ]
    exact Or.inr ⟨1, ih, by norm_num⟩

/-- The right endpoint `1` of the unit interval lies in the middle-thirds Cantor set. -/
theorem one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  simp [cantorSet, one_mem_preCantorSet]

/-- Each stage of the middle-thirds construction is the union of two copies of the previous stage,
shrunk by the homeomorphisms `x ↦ x / 3` and `x ↦ (2 + x) / 3` of `ℝ`, so its frontier lies in the
images of the previous frontier. -/
theorem frontier_preCantorSet_succ_subset (n : ℕ) :
    frontier (preCantorSet (n + 1)) ⊆
      (· / 3) '' frontier (preCantorSet n) ∪
        (fun x ↦ (2 + x) / 3) '' frontier (preCantorSet n) := by
  let h₀ : ℝ ≃ₜ ℝ := Homeomorph.mulRight₀ 3⁻¹ (by norm_num)
  let h₂ : ℝ ≃ₜ ℝ := (Homeomorph.addLeft 2).trans h₀
  have e₀ : (· / 3 : ℝ → ℝ) = ⇑h₀ := funext fun x ↦ by
    simp [h₀, Homeomorph.coe_mulRight₀, div_eq_mul_inv]
  have e₂ : (fun x : ℝ ↦ (2 + x) / 3) = ⇑h₂ := funext fun x ↦ by
    simp [h₀, h₂, Homeomorph.coe_mulRight₀, div_eq_mul_inv]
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
    rw [preCantorSet_zero, frontier_Icc zero_le_one, insert_subset_iff, singleton_subset_iff]
    exact ⟨zero_mem_cantorSet, one_mem_cantorSet⟩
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
  rw [cantorSet, mem_iInter] at hx
  -- The Cantor set has empty interior, so the ball around `x` leaves some stage; being connected,
  -- the ball then meets the frontier of that stage.
  obtain ⟨y, hyB, hyC⟩ := not_subset.1 fun h : Metric.ball x ε ⊆ cantorSet ↦ by
    simpa [interior_cantorSet] using interior_maximal h Metric.isOpen_ball (Metric.mem_ball_self hε)
  obtain ⟨n, hyn⟩ : ∃ n, y ∉ preCantorSet n := by simpa [cantorSet] using hyC
  obtain ⟨z, hzB, hzF⟩ := (Real.ball_eq_Ioo x ε ▸ isPreconnected_Ioo).inter_frontier_nonempty
    ⟨x, Metric.mem_ball_self hε, hx n⟩ ⟨y, hyB, hyn⟩
  exact ⟨z, mem_iUnion.2 ⟨n, hzF⟩, by rw [dist_comm]; exact hzB⟩

end CantorSet

end TauCeti
