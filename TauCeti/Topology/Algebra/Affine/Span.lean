/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.AffineSubspace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Closure, interior and affine span

In a Hausdorff topological vector space over a complete nontrivially normed field, a
finite-dimensional subspace is closed (`Submodule.isClosed_of_finiteDimensional`), and an affine
subspace is closed exactly when its direction is (`AffineSubspace.isClosed_direction_iff`). Hence
the closure of a set with finite-dimensional vector span lies in its affine span
(`TauCeti.closure_subset_affineSpan`), so taking the closure preserves the affine span
(`TauCeti.affineSpan_closure`). In a finite-dimensional space this holds for every set.

A set with nonempty interior has full affine span
(`TauCeti.affineSpan_eq_top_of_interior_nonempty`), because small multiples of every vector stay in
the set when based at an interior point. This needs neither completeness, nor separation, nor
finite dimension. It extends Mathlib's `IsOpen.affineSpan_eq_top`, which is stated for open sets in
real normed spaces. In a real normed space, Mathlib's `affineSpan_eq_top_of_nonempty_interior` needs
only that the convex hull of the set has nonempty interior.

Hence a proper affine subspace has empty interior and dense complement. Over the real numbers, an
affine subspace of codimension at least two has path-connected complement. The subspace need not be
closed.

## Main results

* `TauCeti.closure_subset_affineSpan`: `closure s ⊆ affineSpan 𝕜 s` when `vectorSpan 𝕜 s` is
  finite-dimensional.
* `TauCeti.affineSpan_closure`: `affineSpan 𝕜 (closure s) = affineSpan 𝕜 s` when `vectorSpan 𝕜 s`
  is finite-dimensional.
* `TauCeti.affineSpan_eq_top_of_interior_nonempty`: `affineSpan 𝕜 s = ⊤` when `s` has nonempty
  interior.
* `TauCeti.finrank_vectorSpan_of_interior_nonempty`: a set with nonempty interior has the dimension
  of the whole space.
* `AffineSubspace.interior_eq_empty_of_ne_top`, `AffineSubspace.dense_compl_of_ne_top`: a proper
  affine subspace has empty interior and dense complement.
* `AffineSubspace.isPathConnected_compl_of_one_lt_codim`: the complement of a real affine subspace
  of codimension at least two is path-connected.
-/

public section

open Filter Module Topology

namespace TauCeti

section Closure

variable {𝕜 V P : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V] [ContinuousSMul 𝕜 V] [T2Space V]
  [TopologicalSpace P] [AddTorsor V P] [IsTopologicalAddTorsor P]

/-- The closure of a set with finite-dimensional vector span lies in its affine span, which is
closed. In a finite-dimensional space this holds for every set. -/
theorem closure_subset_affineSpan (s : Set P) [FiniteDimensional 𝕜 (vectorSpan 𝕜 s)] :
    closure s ⊆ (affineSpan 𝕜 s : Set P) :=
  closure_minimal (subset_affineSpan 𝕜 s) <| (affineSpan 𝕜 s).isClosed_direction_iff.1 <| by
    rw [direction_affineSpan]
    exact (vectorSpan 𝕜 s).isClosed_of_finiteDimensional

/-- Taking the closure of a set with finite-dimensional vector span preserves its affine span. -/
@[simp] theorem affineSpan_closure (s : Set P) [FiniteDimensional 𝕜 (vectorSpan 𝕜 s)] :
    affineSpan 𝕜 (closure s) = affineSpan 𝕜 s :=
  (affineSpan_le.2 (closure_subset_affineSpan s)).antisymm (affineSpan_mono 𝕜 subset_closure)

end Closure

section Interior

variable (𝕜 : Type*) {V P : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup V]
  [TopologicalSpace V] [Module 𝕜 V] [ContinuousSMul 𝕜 V]
  [TopologicalSpace P] [AddTorsor V P] [IsTopologicalAddTorsor P] {s : Set P}

/-- The affine span of a set with nonempty interior is the whole space. -/
theorem affineSpan_eq_top_of_interior_nonempty (hs : (interior s).Nonempty) :
    affineSpan 𝕜 s = ⊤ := by
  obtain ⟨x, hx⟩ := hs
  refine top_unique fun y _ ↦ ?_
  -- A point `z = x + t • (y - x)` with `t ≠ 0` small lies in `s`, and `y` is on the line `x z`.
  have hc : Continuous fun t : 𝕜 ↦ t • (y -ᵥ x) +ᵥ x := by fun_prop
  have hmem : ∀ᶠ t in 𝓝[≠] (0 : 𝕜), t • (y -ᵥ x) +ᵥ x ∈ s :=
    (hc.tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds
      |>.eventually (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨t, hts, ht⟩ := (hmem.and eventually_mem_nhdsWithin).exists
  have hy := AffineMap.lineMap_mem (Q := affineSpan 𝕜 s) t⁻¹
    (subset_affineSpan 𝕜 s (interior_subset hx)) (subset_affineSpan 𝕜 s hts)
  rwa [AffineMap.lineMap_apply, vadd_vsub, inv_smul_smul₀ ht, vsub_vadd] at hy

/-- A set with nonempty interior has the dimension of the whole space. -/
theorem finrank_vectorSpan_of_interior_nonempty (hs : (interior s).Nonempty) :
    finrank 𝕜 (vectorSpan 𝕜 s) = finrank 𝕜 V := by
  rw [← direction_affineSpan, affineSpan_eq_top_of_interior_nonempty 𝕜 hs,
    AffineSubspace.direction_top, finrank_top]

end Interior

end TauCeti

namespace AffineSubspace

section Interior

variable {𝕜 V P : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup V] [TopologicalSpace V]
  [Module 𝕜 V] [ContinuousSMul 𝕜 V] [TopologicalSpace P] [AddTorsor V P]
  [IsTopologicalAddTorsor P]

/-- A proper affine subspace of a topological affine space has empty interior, even without a
finite-dimensionality assumption. -/
theorem interior_eq_empty_of_ne_top (S : AffineSubspace 𝕜 P) (hS : S ≠ ⊤) :
    interior (S : Set P) = ∅ := by
  by_contra! h
  exact hS (S.affineSpan_coe.symm.trans (TauCeti.affineSpan_eq_top_of_interior_nonempty 𝕜 h))

/-- The complement of a proper affine subspace of a topological affine space is dense. The subspace
need not be closed. -/
theorem dense_compl_of_ne_top (S : AffineSubspace 𝕜 P) (hS : S ≠ ⊤) : Dense (S : Set P)ᶜ :=
  interior_eq_empty_iff_dense_compl.1 (S.interior_eq_empty_of_ne_top hS)

end Interior

section Complement

/-- The complement of an affine subspace through `p` is the image under `v ↦ v +ᵥ p` of the
complement of its direction. -/
theorem image_vaddConst_compl_direction {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [TopologicalSpace V] [TopologicalSpace P] [AddTorsor V P] [IsTopologicalAddTorsor P]
    {S : AffineSubspace k P} {p : P} (hp : p ∈ S) :
    Homeomorph.vaddConst p '' (S.direction : Set V)ᶜ = (S : Set P)ᶜ := by
  ext x
  rw [Homeomorph.image_eq_preimage_symm, Set.mem_preimage, Homeomorph.vaddConst_symm_apply,
    Set.mem_compl_iff, Set.mem_compl_iff, SetLike.mem_coe, SetLike.mem_coe,
    ← S.vadd_mem_iff_mem_direction _ hp, vsub_vadd]

/-- The complement of an affine subspace of codimension at least two of a real topological affine
space is path-connected. The subspace need not be closed. -/
theorem isPathConnected_compl_of_one_lt_codim {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [TopologicalSpace P]
    [AddTorsor V P] [IsTopologicalAddTorsor P] (S : AffineSubspace ℝ P)
    (hcodim : 1 < Module.rank ℝ (V ⧸ S.direction)) : IsPathConnected (S : Set P)ᶜ := by
  obtain rfl | ⟨p, hp⟩ := S.eq_bot_or_nonempty
  · have : PathConnectedSpace V := IsTopologicalAddGroup.pathConnectedSpace
    let e := Homeomorph.vaddConst (Classical.arbitrary P)
    have : PathConnectedSpace P := e.surjective.pathConnectedSpace e.continuous
    simpa using isPathConnected_univ
  · rw [← image_vaddConst_compl_direction hp]
    exact (_root_.isPathConnected_compl_of_one_lt_codim hcodim).image
      (Homeomorph.vaddConst p).continuous

end Complement

end AffineSubspace
