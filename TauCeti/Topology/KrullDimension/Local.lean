/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KrullDimension.Basic
import Mathlib.Topology.LocalAtTarget

/-!
# Local Krull dimension of topological spaces

The local Krull dimension of a topological space at a point is the infimum of the Krull
dimensions of its open neighbourhoods. It is unchanged by passing through an open embedding,
and the dimension of the whole space is the supremum of its local dimensions.

This topological invariant is the local side of dimension theory for schemes. For a scheme
locally of finite type over a field, it is computed from the dimension of the local ring and
the transcendence degree of the residue field.

## Main declarations

* `TauCeti.topologicalKrullDimAt`: the local Krull dimension at a point.
* `TauCeti.iSup_topologicalKrullDimAt`: the global dimension is the supremum of the local
  dimensions.
* `Topology.IsOpenEmbedding.topologicalKrullDimAt_eq`: local dimension is invariant under open
  embeddings.
* `IsOpenMap.topologicalKrullDimAt_eq_add`: along a continuous open map which changes the dimension
  of small open subsets by a constant, the local dimension changes by the same constant.
* `TauCeti.topologicalKrullDimAt_of_isHomeomorph`: local dimension is invariant under
  homeomorphisms.

## References

* [Stacks Project, Tag 0055](https://stacks.math.columbia.edu/tag/0055)
-/

public section

open Order Set Topology TopologicalSpace

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The local Krull dimension of `X` at `x` is the infimum of the dimensions of the open
neighbourhoods of `x`. -/
noncomputable def topologicalKrullDimAt (X : Type*) [TopologicalSpace X] (x : X) : WithBot ℕ∞ :=
  ⨅ U : {U : Set X // IsOpen U ∧ x ∈ U}, topologicalKrullDim U.val

/-- The local Krull dimension written as the infimum over open neighbourhoods. -/
theorem topologicalKrullDimAt_eq_iInf (x : X) :
    topologicalKrullDimAt X x =
      ⨅ U : {U : Set X // IsOpen U ∧ x ∈ U}, topologicalKrullDim U.val :=
  (rfl)

/-- Local dimension is at most the dimension of any open neighbourhood. -/
theorem topologicalKrullDimAt_le_of_isOpen {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    topologicalKrullDimAt X x ≤ topologicalKrullDim U :=
  iInf_le _ (⟨U, hU, hx⟩ : {U : Set X // IsOpen U ∧ x ∈ U})

/-- Local dimension is at most global dimension. -/
theorem topologicalKrullDimAt_le (x : X) :
    topologicalKrullDimAt X x ≤ topologicalKrullDim X := by
  refine (topologicalKrullDimAt_le_of_isOpen isOpen_univ (mem_univ x)).trans_eq ?_
  exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq

/-- The local dimension at a point is nonnegative. -/
@[simp]
theorem topologicalKrullDimAt_nonneg (x : X) : 0 ≤ topologicalKrullDimAt X x := by
  refine le_iInf fun U ↦ ?_
  rw [topologicalKrullDim]
  exact krullDim_nonneg_iff.mpr
    ⟨⟨closure {⟨x, U.property.2⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩

/-- The Krull dimension of a space is the supremum of its local Krull dimensions. -/
theorem iSup_topologicalKrullDimAt (X : Type*) [TopologicalSpace X] :
    topologicalKrullDim X = ⨆ x : X, topologicalKrullDimAt X x := by
  refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le topologicalKrullDimAt_le)
  obtain ⟨x, hx⟩ := p.head.isIrreducible.nonempty
  refine le_iSup_of_le x (le_iInf fun U ↦ ?_)
  let f : U.val → X := Subtype.val
  let q : LTSeries {V : IrreducibleCloseds X | (f ⁻¹' V).Nonempty} :=
    ⟨p.length, fun j ↦ ⟨p j, ⟨⟨x, U.property.2⟩, p.monotone (Fin.zero_le j) hx⟩⟩,
      fun j ↦ p.step j⟩
  exact (q.map _ (IrreducibleCloseds.orderIsoOfIsOpenEmbedding f
    U.property.1.isOpenEmbedding_subtypeVal).symm.strictMono).length_le_krullDim

/-- An inducing map cannot decrease local dimension at the image point. -/
theorem _root_.Topology.IsInducing.topologicalKrullDimAt_le {f : X → Y}
    (hf : IsInducing f) (x : X) :
    topologicalKrullDimAt X x ≤ topologicalKrullDimAt Y (f x) := by
  rw [topologicalKrullDimAt_eq_iInf (f x)]
  refine le_iInf fun V ↦ (topologicalKrullDimAt_le_of_isOpen
    (V.property.1.preimage hf.continuous) (Set.mem_preimage.mpr V.property.2)).trans ?_
  exact (hf.restrictPreimage V.val).topologicalKrullDim_le

end TauCeti

namespace Topology.IsOpenEmbedding

open TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open embedding preserves local Krull dimension. -/
theorem topologicalKrullDimAt_eq {f : X → Y} (hf : IsOpenEmbedding f) (x : X) :
    topologicalKrullDimAt X x = topologicalKrullDimAt Y (f x) := by
  refine le_antisymm (hf.isEmbedding.isInducing.topologicalKrullDimAt_le x) ?_
  refine le_iInf fun U ↦ ?_
  let V : {V : Set Y // IsOpen V ∧ f x ∈ V} :=
    ⟨f '' U.val, hf.isOpenMap U.val U.property.1, mem_image_of_mem f U.property.2⟩
  refine (iInf_le _ V).trans_eq ?_
  exact (hf.isEmbedding.homeomorphImage U.val).symm.isHomeomorph.topologicalKrullDim_eq

end Topology.IsOpenEmbedding

open TauCeti in
/-- Let `f : X → Y` be a continuous open map, `V` an open neighbourhood of `x` and `d` a constant.
If `dim U = dim f(U) + d` for every open `U ⊆ V`, then the local dimension of `X` at `x` is that of
`Y` at `f x` plus `d`. -/
theorem IsOpenMap.topologicalKrullDimAt_eq_add {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenMap f) (hcont : Continuous f) {V : Set X} {x : X}
    (hV : IsOpen V) (hx : x ∈ V) {d : WithBot ℕ∞}
    (h : ∀ U ⊆ V, IsOpen U → topologicalKrullDim U = topologicalKrullDim (f '' U) + d) :
    topologicalKrullDimAt X x = topologicalKrullDimAt Y (f x) + d := by
  apply le_antisymm
  · -- Pull back to `V` a neighbourhood `W` of `f x` whose dimension is the local dimension.
    have : Nonempty {W : Set Y // IsOpen W ∧ f x ∈ W} := ⟨⟨univ, isOpen_univ, trivial⟩⟩
    obtain ⟨⟨W, hW, hxW⟩, hdim⟩ :=
      ciInf_mem fun W : {W : Set Y // IsOpen W ∧ f x ∈ W} ↦ topologicalKrullDim W.val
    rw [topologicalKrullDimAt_eq_iInf (X := Y), ← hdim]
    have hU : IsOpen (V ∩ f ⁻¹' W) := hV.inter (hW.preimage hcont)
    refine (topologicalKrullDimAt_le_of_isOpen hU ⟨hx, hxW⟩).trans ?_
    refine (h _ inter_subset_left hU).trans_le (add_le_add_left ?_ _)
    exact (IsEmbedding.inclusion
      (image_subset_iff.mpr inter_subset_right)).isInducing.topologicalKrullDim_le
  · rw [topologicalKrullDimAt_eq_iInf (X := X)]
    refine le_iInf fun ⟨U, hU, hxU⟩ ↦ ?_
    have hVU : IsOpen (V ∩ U) := hV.inter hU
    refine (add_le_add_left (topologicalKrullDimAt_le_of_isOpen (hf _ hVU)
      ⟨x, ⟨hx, hxU⟩, rfl⟩) _).trans ((h _ inter_subset_left hVU).symm.trans_le ?_)
    exact (IsEmbedding.inclusion (inter_subset_right : V ∩ U ⊆ U)).isInducing.topologicalKrullDim_le

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism preserves local Krull dimension. -/
theorem topologicalKrullDimAt_of_isHomeomorph (f : X → Y) (hf : IsHomeomorph f) (x : X) :
    topologicalKrullDimAt X x = topologicalKrullDimAt Y (f x) :=
  hf.isOpenEmbedding.topologicalKrullDimAt_eq x

/-- An isolated point has local Krull dimension zero. -/
@[simp]
theorem topologicalKrullDimAt_eq_zero_of_isOpen_singleton {x : X} (hx : IsOpen ({x} : Set X)) :
    topologicalKrullDimAt X x = 0 := by
  apply le_antisymm
  · exact (topologicalKrullDimAt_le_of_isOpen hx (mem_singleton x)).trans
      (topologicalKrullDim_zero_of_discreteTopology ↑({x} : Set X))
  · exact topologicalKrullDimAt_nonneg x

end TauCeti
