/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Perfect
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.MetricSpace.CantorScheme

/-!
# Cardinality of compact perfect sets

A nonempty compact perfect set in a Hausdorff space with disjoint closed neighbourhoods has at
least continuum many points. Unlike the corresponding result for completely metrizable spaces,
this cardinal bound does not require a continuous injection from Cantor space.

The construction follows Mathlib's `Perfect.exists_nat_bool_injection`: repeatedly split a perfect
set into disjoint nonempty perfect subsets. Compactness makes every branch intersection nonempty,
and `CantorScheme.Disjoint.map_injective` separates the selected points on distinct branches.
This applies in particular to compact Hausdorff spaces, including products with uncountably many
coordinates, where metrizability need not hold.
-/

public section

open Set Cardinal CantorScheme

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A nonempty compact perfect set in a `T₂.₅` space has at least continuum many points.
In particular this applies to every nonempty perfect subset of a compact Hausdorff space. -/
theorem Perfect.continuum_le_mk_of_isCompact [T25Space X] {C : Set X} (hC : Perfect C)
    (hne : C.Nonempty) (hcompact : IsCompact C) : 𝔠 ≤ #C := by
  classical
  let P := {D : Set X // Perfect D ∧ D.Nonempty}
  choose C₀ C₁ h₀ h₁ hdisj using
    fun D : P => D.property.1.splitting D.property.2
  let D : List Bool → P := fun l => by
    induction l with
    | nil => exact ⟨C, hC, hne⟩
    | cons b _ ih =>
      cases b
      · exact ⟨C₀ ih, (h₀ ih).1, (h₀ ih).2.1⟩
      · exact ⟨C₁ ih, (h₁ ih).1, (h₁ ih).2.1⟩
  have hanti : CantorScheme.Antitone (fun l => (D l).val) := by
    intro l b
    cases b
    · exact (h₀ (D l)).2.2
    · exact (h₁ (D l)).2.2
  have hsep : CantorScheme.Disjoint (fun l => (D l).val) := by
    rintro l (a | a) (b | b) hab <;> try contradiction
    · exact hdisj (D l)
    · exact (hdisj (D l)).symm
  have hdom : ∀ x : ℕ → Bool, x ∈ (inducedMap (fun l => (D l).val)).1 := by
    intro x
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (D (PiNat.res x n)).val) (fun n => hanti _ _)
      (fun n => (D _).property.2) hcompact (fun n => (D _).property.1.isClosed)
  let f : (ℕ → Bool) → C := fun x =>
    ⟨(inducedMap (fun l => (D l).val)).2 ⟨x, hdom x⟩, map_mem ⟨x, hdom x⟩ 0⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have heq : (⟨x, hdom x⟩ : (inducedMap (fun l => (D l).val)).1) = ⟨y, hdom y⟩ :=
      hsep.map_injective (congrArg (fun c : C => (c : X)) hxy)
    exact congrArg Subtype.val heq
  simpa using lift_mk_le_lift_mk_of_injective hf
