/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.SeparatedMap
import TauCeti.Topology.Neighborhoods
import TauCeti.Topology.SeparatedMap

/-!
# Adjoining a generic point

Adjoin a point `none` that belongs to every nonempty open set.
On any subset containing this point, `genericPointTopology.isSeparatedMap_iff_injective`
characterizes separated maps to an arbitrary type by injectivity.
-/

public section

open Set Filter Topology

namespace TauCeti

/-- Adjoin a generic point to a space. The nonempty opens are the unions of the
generic point with an open subset of the original space. -/
@[instance_reducible]
def genericPointTopology (X : Type*) [TopologicalSpace X] : TopologicalSpace (Option X) :=
  TopologicalSpace.coinduced some ‹TopologicalSpace X› ⊔
    TopologicalSpace.mkOfNhds (fun _ => pure none)

variable {X : Type*} [TopologicalSpace X]

/-- An open set restricts to an open set on the original space and contains the generic
point whenever it is nonempty. -/
theorem isOpen_genericPointTopology_iff {U : Set (Option X)} :
    @IsOpen _ (genericPointTopology X) U ↔ IsOpen (some ⁻¹' U) ∧ (U.Nonempty → none ∈ U) := by
  unfold genericPointTopology
  rw [isOpen_sup, isOpen_coinduced, TopologicalSpace.isOpen_mkOfNhds_iff]
  simp only [Filter.mem_pure, Set.Nonempty, exists_imp]

attribute [local instance] genericPointTopology

/-- The inclusion of the original space is continuous. -/
theorem genericPointTopology.continuous_some : Continuous (some : X → Option X) :=
  continuous_def.mpr fun _ h => (isOpen_genericPointTopology_iff.mp h).1

/-- The subspace topology on the original space is unchanged. -/
theorem genericPointTopology.isEmbedding_some : IsEmbedding (some : X → Option X) := by
  refine ⟨⟨le_antisymm continuous_some.le_induced ?_⟩, Option.some_injective X⟩
  intro V h
  have hpre : some ⁻¹' insert none (some '' V) = V := by ext; simp
  refine isOpen_induced_iff.mpr ⟨insert none (some '' V), ?_, hpre⟩
  exact isOpen_genericPointTopology_iff.mpr ⟨hpre.symm ▸ h, fun _ => mem_insert _ _⟩

/-- The generic point is an open singleton. -/
theorem genericPointTopology.isOpen_singleton_none : IsOpen ({none} : Set (Option X)) :=
  isOpen_genericPointTopology_iff.mpr ⟨by
    have hpre : some ⁻¹' ({none} : Set (Option X)) = ∅ := by ext; simp
    rw [hpre]
    exact isOpen_empty, fun _ => rfl⟩

/-- The adjoined point specializes to every point. -/
@[simp]
theorem genericPointTopology.none_specializes (x : Option X) : none ⤳ x := by
  rw [specializes_iff_forall_open]
  exact fun _ h hx => (isOpen_genericPointTopology_iff.mp h).2 ⟨x, hx⟩

/-- A map out of the enlarged space is continuous if and only if its restriction is
continuous and the value at the generic point specializes to every original value. -/
theorem genericPointTopology.continuous_iff {Y : Type*} [TopologicalSpace Y]
    {f : Option X → Y} :
    Continuous f ↔ Continuous (f ∘ some) ∧ ∀ x, f none ⤳ f (some x) := by
  constructor
  · exact fun hf => ⟨hf.comp continuous_some, fun x => (none_specializes (some x)).map hf⟩
  · rintro ⟨hf, hs⟩
    refine continuous_def.mpr fun U hU => isOpen_genericPointTopology_iff.mpr
      ⟨continuous_def.mp hf U hU, ?_⟩
    rintro ⟨_ | x, hx⟩
    · exact hx
    · exact specializes_iff_forall_open.mp (hs x) U hU hx


/-- A map on a subset containing the generic point is separated exactly when it is injective. -/
theorem genericPointTopology.isSeparatedMap_iff_injective {Y : Type*} {U : Set (Option X)}
    (hη : none ∈ U) {f : U → Y} : IsSeparatedMap f ↔ Function.Injective f := by
  have hs (z : U) : (⟨none, hη⟩ : U) ⤳ z :=
    (subtype_specializes_iff _ _).mpr (none_specializes z.val)
  exact ⟨fun hf _ _ h => hf.eq_of_specializes (hs _) (hs _) h, fun hf => hf.isSeparatedMap⟩

end TauCeti
