/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Homotopy.LocallyContractible

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull

/-!
# Convex sets in real topological vector spaces are strongly locally contractible

Every real topological vector space has a basis of balanced neighbourhoods of zero
(`nhds_basis_balanced`). Translating such a neighbourhood to a point `x` of a convex set `s` and
intersecting with `s` yields a set star-convex about `x` and hence contractible
(`StarConvex.contractibleSpace`), giving a basis of contractible neighbourhoods at every point of
`s` (`Convex.stronglyLocallyContractibleSpace`). Local convexity is not needed.

In particular, every real topological vector space itself is strongly locally contractible
(`TauCeti.RealTopologicalVectorSpace.stronglyLocallyContractibleSpace`). Together with
`IsOpen.stronglyLocallyContractibleSpace`, this makes every open subset of a real topological
vector space strongly locally contractible, and hence locally path-connected.
-/

public section

open Topology

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- Every convex subset of a real topological vector space is strongly locally contractible. -/
theorem Convex.stronglyLocallyContractibleSpace {s : Set E} (hs : Convex ℝ s) :
    StronglyLocallyContractibleSpace s := by
  let : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  let : ContinuousNeg E := ContinuousNeg.of_continuousConstSMul ℝ E
  let : IsTopologicalAddGroup E := ⟨⟩
  refine .of_bases (p := fun _ u ↦ u ∈ 𝓝 (0 : E) ∧ Balanced ℝ u)
    (s := fun x u ↦ ((↑) : s → E) ⁻¹' ((x.val + ·) '' u)) (fun x ↦ ?_) fun x u hu ↦ ?_
  · exact Topology.IsInducing.subtypeVal.basis_nhds <|
      map_add_left_nhds_zero x.val ▸ (nhds_basis_balanced ℝ E).map (x.val + ·)
  · have hstar : StarConvex ℝ x.val (((↑) : s → E) '' (((↑) : s → E) ⁻¹' ((x.val + ·) '' u))) := by
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
      exact (add_zero x.val ▸ hu.2.starConvex.add_left x.val).inter (hs.starConvex x.property)
    exact (Topology.IsEmbedding.subtypeVal.homeomorphImage _).contractibleSpace_iff.mpr
      (hstar.contractibleSpace ⟨x.val, x, ⟨0, mem_of_mem_nhds hu.1, add_zero _⟩, rfl⟩)

/-- Every real topological vector space is strongly locally contractible. -/
instance (priority := 100) TauCeti.RealTopologicalVectorSpace.stronglyLocallyContractibleSpace :
    StronglyLocallyContractibleSpace E :=
  have := (convex_univ (𝕜 := ℝ) (E := E)).stronglyLocallyContractibleSpace
  (Homeomorph.Set.univ E).symm.isOpenEmbedding.stronglyLocallyContractibleSpace
