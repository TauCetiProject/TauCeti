/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Inseparable
public import Mathlib.Data.Set.Prod
import TauCeti.Topology.Neighborhoods
import TauCeti.Topology.SeparatedMap

/-!
# Adjoining a generic point

Adjoin a point `none` that belongs to every nonempty open set. Collapsing the original
space to one point gives a map to a two-point set. Its relative diagonal fails to be
closed on any subset containing the generic point and two distinct original points.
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
  refine ⟨⟨TopologicalSpace.ext ?_⟩, fun _ _ h => Option.some.inj h⟩
  funext V
  apply propext
  rw [isOpen_induced_iff]
  constructor
  · intro h
    have hpre : some ⁻¹' insert none (some '' V) = V := by ext; simp
    refine ⟨insert none (some '' V), ?_, hpre⟩
    exact isOpen_genericPointTopology_iff.mpr ⟨hpre.symm ▸ h, fun _ => mem_insert _ _⟩
  · rintro ⟨U, hU, rfl⟩
    exact (isOpen_genericPointTopology_iff.mp hU).1

/-- The generic point is an open singleton. -/
theorem genericPointTopology.isOpen_singleton_none : IsOpen ({none} : Set (Option X)) :=
  isOpen_genericPointTopology_iff.mpr ⟨by
    have hpre : some ⁻¹' ({none} : Set (Option X)) = ∅ := by ext; simp
    rw [hpre]
    exact isOpen_empty, fun _ => rfl⟩

/-- The adjoined point specializes to every point. -/
@[simp]
theorem _root_.Option.none_specializes (x : Option X) : none ⤳ x := by
  rw [specializes_iff_forall_open]
  exact fun _ h hx => (isOpen_genericPointTopology_iff.mp h).2 ⟨x, hx⟩

/-- A map out of the enlarged space is continuous if and only if its restriction is
continuous and the value at the generic point specializes to every original value. -/
theorem genericPointTopology.continuous_iff {Y : Type*} [TopologicalSpace Y]
    {f : Option X → Y} :
    Continuous f ↔ Continuous (f ∘ some) ∧ ∀ x, f none ⤳ f (some x) := by
  constructor
  · exact fun hf => ⟨hf.comp continuous_some, fun x => (some x).none_specializes.map hf⟩
  · rintro ⟨hf, hs⟩
    refine continuous_def.mpr fun U hU => isOpen_genericPointTopology_iff.mpr
      ⟨continuous_def.mp hf U hU, ?_⟩
    rintro ⟨_ | x, hx⟩
    · exact hx
    · exact specializes_iff_forall_open.mp (hs x) U hU hx

/-- If a set contains the generic point and two distinct original points, the diagonal
over the two-point set is not closed. A pair of distinct original points is a specialization
of the diagonal pair of generic points. -/
theorem genericPointTopology.not_isClosed_pullbackDiagonal_of_nontrivial
    (U : Set (Option X)) (hη : none ∈ U) (h : (some ⁻¹' U).Nontrivial) :
    ¬ IsClosed (Function.pullbackDiagonal (fun x : U => x.val.map (fun _ => ()))) := by
  intro hclosed
  obtain ⟨a, ha, b, hb, hab⟩ := h
  let η : U := ⟨none, hη⟩
  let x : U := ⟨some a, ha⟩
  let y : U := ⟨some b, hb⟩
  have hs (z : U) : η ⤳ z :=
    (subtype_specializes_iff _ _).mpr (z.val.none_specializes)
  let g : U → Option Unit := fun z => z.val.map (fun _ => ())
  have sep : IsSeparatedMap g := isSeparatedMap_iff_isClosed_diagonal.mpr hclosed
  have hxy : x = y := sep.eq_of_specializes (hs x) (hs y) rfl
  exact hab (Option.some.inj (congrArg Subtype.val hxy))

end TauCeti
