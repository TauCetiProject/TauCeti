/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KrullDimension.Local

/-!
# Local Krull dimension along open maps

Let `f : X → Y` be a continuous open map and `x` a point of `X`. If the dimension of every small
open subset `U` of `X` is that of its image plus a constant `d`, then the local dimension of `X` at
`x` is that of `Y` at `f x` plus `d`.

## Main declarations

* `IsOpenMap.topologicalKrullDimAt_eq_add`: the comparison of local dimensions.
-/

public section

open Set Topology TauCeti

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
