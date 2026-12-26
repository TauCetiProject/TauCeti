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
import TauCeti.Topology.Frontier
import TauCeti.Topology.Instances.CantorSet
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
  `⋃ n, frontier (preCantorSet n)`, lie in the Cantor set
  (`TauCeti.frontier_preCantorSet_subset_cantorSet`) and are dense in it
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
