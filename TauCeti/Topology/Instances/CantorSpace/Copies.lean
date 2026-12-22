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
* A subset of a metrizable space is homeomorphic to Cantor space exactly when it is nonempty,
  compact, perfect and totally disconnected
  (`TauCeti.nonempty_homeomorph_cantor_iff_of_metrizableSpace`). In a metrizable totally
  disconnected space, for instance Cantor space itself, every nonempty compact perfect set
  (`Perfect.nonempty_homeomorph_cantor`) and, if the space has no isolated point, every nonempty
  compact open set (`IsOpen.nonempty_homeomorph_cantor`) is a copy of Cantor space. In particular
  every nonempty clopen subset of Cantor space is.
* The middle-thirds Cantor set is perfect and has empty interior (`TauCeti.perfect_cantorSet`,
  `TauCeti.interior_cantorSet`), as the characterization of the copies of Cantor space in the real
  line (`TauCeti.nonempty_homeomorph_cantor_iff_of_real`) reads off from Mathlib's homeomorphism
  `cantorSetHomeomorphNatToBool`.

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

/-- **Subsets of a metrizable space as copies of Cantor space.** A subset of a metrizable space is
homeomorphic to Cantor space `ℕ → Bool` if and only if it is nonempty, compact, perfect and totally
disconnected. -/
theorem nonempty_homeomorph_cantor_iff_of_metrizableSpace (K : Set X) :
    Nonempty (K ≃ₜ (ℕ → Bool)) ↔
      K.Nonempty ∧ IsCompact K ∧ Perfect K ∧ IsTotallyDisconnected K := by
  rw [nonempty_homeomorph_cantor_iff, nonempty_coe_sort, ← isCompact_iff_compactSpace,
    ← totallyDisconnectedSpace_subtype_iff, ← IsEmbedding.subtypeVal.preperfect_range,
    Subtype.range_coe]
  refine ⟨fun ⟨hne, hK, _, htd, hpre⟩ ↦ ⟨hne, hK, ⟨hK.isClosed, hpre⟩, htd⟩,
    fun ⟨hne, hK, hperf, htd⟩ ↦ ⟨hne, hK, inferInstance, htd, hperf.preperfect⟩⟩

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

end CantorSet

end TauCeti
