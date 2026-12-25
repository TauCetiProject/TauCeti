/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.InductiveDimension.Functions
import TauCeti.Topology.Constructions.Pi
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.InductiveDimension.Pi
import TauCeti.Topology.Instances.Irrational
import TauCeti.Topology.Instances.NatNat.Characterization

/-!
# Copies of Baire space

The Alexandrov–Urysohn theorem (`TauCeti.nonempty_homeomorph_baire_iff`) identifies Baire space
`ℕ → ℕ` as the only nonempty zero-dimensional Polish space in which every compact set has empty
interior. This file applies it to recognize copies of Baire space among products and open subsets.

* A product of two nonempty zero-dimensional Polish spaces is homeomorphic to Baire space exactly
  when in one of the factors every compact set has empty interior
  (`TauCeti.nonempty_homeomorph_baire_prod_iff`). So `(ℕ → ℕ) × (ℕ → ℕ)`, and `X × (ℕ → ℕ)` for
  every nonempty zero-dimensional Polish space `X`, for instance `ℕ`, are copies of Baire space.
* A countable product of nonempty zero-dimensional Polish spaces is homeomorphic to Baire space
  exactly when in some factor every compact set has empty interior, or infinitely many factors are
  noncompact (`TauCeti.nonempty_homeomorph_baire_pi_iff`). So `ℕ → ℕ → ℕ` is a copy of Baire
  space.
* In a zero-dimensional Polish space in which every compact set has empty interior, for instance
  Baire space itself, every nonempty open set is a copy of Baire space
  (`IsOpen.nonempty_homeomorph_baire`). In particular, the irrational numbers in a nonempty open
  set of reals, such as the interval `(0, 1)`, form a copy of Baire space
  (`IsOpen.nonempty_homeomorph_inter_irrational_baire`).

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Theorem 7.7.
* A. Tserunyan, *Introduction to descriptive set theory*, lecture notes, Theorem 5.4 and
  Corollary 5.5.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

section Products

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Binary products as copies of Baire space.** A product of two nonempty zero-dimensional Polish
spaces is homeomorphic to Baire space `ℕ → ℕ` if and only if in one of the factors every compact set
has empty interior. -/
theorem nonempty_homeomorph_baire_prod_iff [Nonempty X] [PolishSpace X] [ZeroDimensionalSpace X]
    [Nonempty Y] [PolishSpace Y] [ZeroDimensionalSpace Y] :
    Nonempty (X × Y ≃ₜ (ℕ → ℕ)) ↔
      (∀ K : Set X, IsCompact K → interior K = ∅) ∨ ∀ K : Set Y, IsCompact K → interior K = ∅ := by
  rw [nonempty_homeomorph_baire_iff, ← forall_isCompact_interior_eq_empty_prod_iff]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨inferInstance, inferInstance, inferInstance, h⟩⟩

variable {ι : Type*} {π : ι → Type*} [∀ i, TopologicalSpace (π i)]

/-- **Countable products as copies of Baire space.** A countable product of nonempty
zero-dimensional Polish spaces is homeomorphic to Baire space `ℕ → ℕ` if and only if in some factor
every compact set has empty interior, or infinitely many factors are noncompact. -/
theorem nonempty_homeomorph_baire_pi_iff [Countable ι] [∀ i, Nonempty (π i)]
    [∀ i, PolishSpace (π i)] [∀ i, ZeroDimensionalSpace (π i)] :
    Nonempty ((∀ i, π i) ≃ₜ (ℕ → ℕ)) ↔
      (∃ i, ∀ K : Set (π i), IsCompact K → interior K = ∅) ∨
        {i | NoncompactSpace (π i)}.Infinite := by
  rw [nonempty_homeomorph_baire_iff, ← forall_isCompact_interior_eq_empty_pi_iff]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨inferInstance, inferInstance, inferInstance, h⟩⟩

end Products

end TauCeti

section Subsets

open TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- **Open sets as copies of Baire space.** In a zero-dimensional Polish space in which every
compact set has empty interior, for instance Baire space `ℕ → ℕ` itself, every nonempty open set is
homeomorphic to Baire space. -/
theorem IsOpen.nonempty_homeomorph_baire [PolishSpace X] [ZeroDimensionalSpace X]
    (h : ∀ K : Set X, IsCompact K → interior K = ∅) {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) : Nonempty (U ≃ₜ (ℕ → ℕ)) := by
  have := hU.polishSpace
  have := hne.to_subtype
  -- The inclusion of `U` is an open map, so it sends interiors of subsets of `U` into interiors.
  refine TauCeti.nonempty_homeomorph_baire fun K hK ↦
    (image_eq_empty (f := ((↑) : U → X))).1 (subset_empty_iff.1 ?_)
  rw [← h _ (hK.image continuous_subtypeVal)]
  exact hU.isOpenMap_subtypeVal.image_interior_subset K

/-- **Irrational numbers in an open set as copies of Baire space.** The irrational numbers in a
nonempty open set of reals, for instance in the interval `(0, 1)`, form a space homeomorphic to
Baire space `ℕ → ℕ`. -/
theorem IsOpen.nonempty_homeomorph_inter_irrational_baire {U : Set ℝ} (hU : IsOpen U)
    (hne : U.Nonempty) : Nonempty (↥(U ∩ {x | Irrational x}) ≃ₜ (ℕ → ℕ)) := by
  obtain ⟨-, _, _, h⟩ := (nonempty_homeomorph_baire_iff _).1 nonempty_homeomorph_irrational_baire
  -- The irrational numbers in `U` form an open set of the irrational numbers.
  obtain ⟨x, hxU, hx⟩ := dense_irrational.inter_open_nonempty U hU hne
  obtain ⟨e⟩ := (hU.preimage continuous_subtypeVal).nonempty_homeomorph_baire h
    ⟨⟨x, hx⟩, hxU⟩
  let V : Set {x : ℝ // Irrational x} := Subtype.val ⁻¹' U
  have hemb : IsEmbedding fun y : V ↦ y.val.val :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hrange : range (fun y : V ↦ y.val.val) = U ∩ {x | Irrational x} := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ ⟨y.property, y.val.property⟩,
      fun ⟨hxU, hx⟩ ↦ ⟨⟨⟨x, hx⟩, hxU⟩, rfl⟩⟩
  exact ⟨(hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm.trans e⟩

end Subsets
