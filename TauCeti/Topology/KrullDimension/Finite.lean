/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Finiteness in Noetherian spaces of small Krull dimension

A Noetherian `T₀` space of Krull dimension at most zero is finite
(`TauCeti.finite_of_topologicalKrullDim_le_zero`). It has finitely many irreducible components,
and each of them is an irreducible `T₀` space of dimension zero, hence a single point.

Consequently, in a Noetherian `T₀` space of Krull dimension at most one, two distinct irreducible
components meet in finitely many points
(`TauCeti.finite_inter_of_mem_irreducibleComponents`): their intersection is a closed subset
strictly contained in an irreducible component, so its dimension is at most zero. For the
underlying space of a curve over a field, this says that distinct irreducible components meet in
finitely many points, which makes degrees of line bundles additive over the components.

## Main results

* `TauCeti.finite_of_topologicalKrullDim_le_zero`: a Noetherian `T₀` space of Krull dimension at
  most zero is finite.
* `TauCeti.finite_inter_of_mem_irreducibleComponents`: in a Noetherian `T₀` space of Krull
  dimension at most one, two distinct irreducible components meet in a finite set.
-/

public section

open Set TopologicalSpace

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [T0Space X]

/-- A Noetherian `T₀` space of Krull dimension at most zero is finite: each of its finitely many
irreducible components is an irreducible `T₀` space of dimension zero, hence a single point. -/
theorem finite_of_topologicalKrullDim_le_zero (h : topologicalKrullDim X ≤ 0) : Finite X := by
  have hC (C : Set X) (hC : C ∈ irreducibleComponents X) : C.Subsingleton := by
    have : IrreducibleSpace C := Subtype.irreducibleSpace hC.1
    have : Nonempty C := hC.1.nonempty.to_subtype
    have h0 : topologicalKrullDim C = 0 :=
      ((topologicalKrullDim_subspace_le X C).trans h).antisymm
        (topologicalKrullDim_nonneg_iff.mpr ‹_›)
    exact subsingleton_coe C |>.mp (topologicalKrullDim_eq_zero_iff_subsingleton.mp h0)
  rw [← finite_univ_iff, ← sUnion_irreducibleComponents]
  exact NoetherianSpace.finite_irreducibleComponents.sUnion fun C hC' ↦ (hC C hC').finite

/-- In a Noetherian `T₀` space of Krull dimension at most one, two distinct irreducible
components meet in finitely many points. -/
theorem finite_inter_of_mem_irreducibleComponents (hX : topologicalKrullDim X ≤ 1) {Z W : Set X}
    (hZ : Z ∈ irreducibleComponents X) (hW : W ∈ irreducibleComponents X) (hZW : Z ≠ W) :
    (Z ∩ W).Finite := by
  -- `Z ∩ W` is a closed subset strictly contained in the irreducible set `Z`: otherwise `Z ⊆ W`,
  -- and maximality of `Z` among irreducible sets gives `Z = W`.
  have hlt : Z ∩ W ⊂ Z := inter_subset_left.ssubset_of_ne fun h ↦
    hZW ((inter_eq_left.mp h).antisymm (hZ.2 hW.1 (inter_eq_left.mp h)))
  have hclosed : IsClosed (Z ∩ W) :=
    (isClosed_of_mem_irreducibleComponents Z hZ).inter (isClosed_of_mem_irreducibleComponents W hW)
  have hdim : topologicalKrullDim (Z ∩ W : Set X) + 1 ≤ 1 :=
    (hZ.1.topologicalKrullDim_add_one_le hclosed hlt).trans
      ((topologicalKrullDim_subspace_le X Z).trans hX)
  -- Rewrite `hdim` with `0 + ↑1` on the right, to cancel the `+ 1` on both sides.
  have hdim' :
      topologicalKrullDim (Z ∩ W : Set X) + ((1 : ℕ) : WithBot ℕ∞) ≤ 0 + ((1 : ℕ) : _) := by
    simpa only [Nat.cast_one, zero_add] using hdim
  exact finite_coe_iff.mp
    (finite_of_topologicalKrullDim_le_zero (ENat.WithBot.add_le_add_natCast_right_iff.mp hdim'))

end TauCeti
