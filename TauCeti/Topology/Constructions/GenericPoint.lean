/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Inseparable
public import Mathlib.Data.Set.Prod
import TauCeti.Topology.Neighborhoods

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
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro h ⟨x, hx⟩
    exact h x hx
  · exact fun h x hx => h ⟨x, hx⟩

attribute [local instance] genericPointTopology

/-- The inclusion of the original space is continuous. -/
theorem genericPointTopology.continuous_some : Continuous (some : X → Option X) :=
  continuous_def.mpr fun _ h => (isOpen_genericPointTopology_iff.mp h).1

/-- The adjoined point specializes to every point. -/
theorem genericPointTopology.none_specializes (x : Option X) : none ⤳ x := by
  rw [specializes_iff_forall_open]
  exact fun _ h hx => (isOpen_genericPointTopology_iff.mp h).2 ⟨x, hx⟩

/-- If a set contains the generic point and two distinct original points, the diagonal
over the two-point set is not closed. A pair of distinct original points is a specialization
of the diagonal pair of generic points. -/
theorem _root_.Set.not_isClosed_pullbackDiagonal_of_nontrivial
    (U : Set (Option X)) (hη : none ∈ U) (h : (some ⁻¹' U).Nontrivial) :
    ¬ IsClosed (Function.pullbackDiagonal (fun x : U => x.val.map (fun _ => ()))) := by
  intro hclosed
  obtain ⟨a, ha, b, hb, hab⟩ := h
  let η : U := ⟨none, hη⟩
  let x : U := ⟨some a, ha⟩
  let y : U := ⟨some b, hb⟩
  have hs (z : U) : η ⤳ z :=
    (subtype_specializes_iff _ _).mpr (genericPointTopology.none_specializes z.val)
  let g : U → Option Unit := fun z => z.val.map (fun _ => ())
  let p : g.Pullback g := ⟨(x, y), rfl⟩
  have hp : toPullbackDiag g η ⤳ p :=
    (subtype_specializes_iff _ _).mpr ((hs x).prod (hs y))
  have hxy : x = y := hp.mem_closed hclosed rfl
  exact hab (Option.some.inj (congrArg Subtype.val hxy))

end TauCeti
