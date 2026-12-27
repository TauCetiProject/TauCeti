/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.SeparatedMap

/-!
# Adjoining a generic point

In the topological model of the non-example in DiamondsAndVStacks D5.6, the closed points
form the one-point compactification of the naturals. The map to the two-point space sends
the generic point to the generic point and all closed points to the closed point.
In every neighbourhood of infinity, the relative diagonal fails to be closed.
-/

@[expose] public section

open Set Filter Topology
open scoped OnePoint

namespace TauCeti

/-- Adjoin a generic point to a space. The nonempty opens are the unions of the
generic point with an open subset of the original space. -/
@[instance_reducible]
def genericPointTopology (X : Type*) [TopologicalSpace X] : TopologicalSpace (Option X) where
  IsOpen U := IsOpen (some ⁻¹' U) ∧ (U.Nonempty → none ∈ U)
  isOpen_univ := ⟨isOpen_univ, fun _ => mem_univ _⟩
  isOpen_inter U V hU hV :=
    ⟨hU.1.inter hV.1, fun ⟨x, hx, hy⟩ => ⟨hU.2 ⟨x, hx⟩, hV.2 ⟨x, hy⟩⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU => (hS U hU).1
    · rintro ⟨x, hx⟩
      obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
      exact mem_sUnion.mpr ⟨U, hU, (hS U hU).2 ⟨x, hxU⟩⟩

/-- An open set restricts to an open set on the original space and contains the generic
point whenever it is nonempty. -/
theorem isOpen_genericPointTopology_iff {X : Type*} [TopologicalSpace X] {U : Set (Option X)} :
    @IsOpen _ (genericPointTopology X) U ↔ IsOpen (some ⁻¹' U) ∧ (U.Nonempty → none ∈ U) :=
  Iff.rfl

attribute [local instance] genericPointTopology

/-- The diagonal in the fibre product of a neighbourhood of infinity with itself over
the two-point space is not closed. A pair of distinct finite indices in the neighbourhood
is a specialization of the diagonal pair of generic points. -/
theorem not_isClosed_pullbackDiagonal_at_infty
    (U : Set (Option (OnePoint ℕ))) (hU : U ∈ 𝓝 (some ∞)) :
    ¬ IsClosed (Function.pullbackDiagonal (fun x : U => x.val.map (fun _ => ()))) := by
  intro hclosed
  obtain ⟨V, hVU, hV, hInf⟩ := mem_nhds_iff.mp hU
  have hc : Continuous (some : OnePoint ℕ → Option (OnePoint ℕ)) :=
    continuous_def.mpr fun _ h => (isOpen_genericPointTopology_iff.mp h).1
  have he : ∀ᶠ n : ℕ in atTop, some (n : OnePoint ℕ) ∈ V :=
    (OnePoint.continuous_iff_from_nat _).mp hc (hV.mem_nhds hInf)
  obtain ⟨n, hn⟩ := eventually_atTop.1 he
  let η : U := ⟨none, hVU ((isOpen_genericPointTopology_iff.mp hV).2 ⟨_, hInf⟩)⟩
  let x : U := ⟨some (n : OnePoint ℕ), hVU (hn n le_rfl)⟩
  let y : U := ⟨some ((n + 1 : ℕ) : OnePoint ℕ), hVU (hn _ (Nat.le_succ n))⟩
  have hs (z : U) : η ⤳ z := by
    rw [subtype_specializes_iff, specializes_iff_forall_open]
    exact fun _ h hz => (isOpen_genericPointTopology_iff.mp h).2 ⟨_, hz⟩
  let g : U → Option Unit := fun z => z.val.map (fun _ => ())
  let p : g.Pullback g := ⟨(x, y), rfl⟩
  have hp : toPullbackDiag g η ⤳ p :=
    (subtype_specializes_iff _ _).mpr ((hs x).prod (hs y))
  have hxy : x = y := hp.mem_closed hclosed rfl
  exact Nat.succ_ne_self n (OnePoint.coe_injective (Option.some.inj
    (congrArg Subtype.val hxy))).symm

end TauCeti
