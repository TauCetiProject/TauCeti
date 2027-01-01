/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Topology.CWComplex.Classical.OpenCells.Basic

/-!
# Invariance of dimension for skeleta

A nonempty open subset of an `n`-manifold has no continuous injection into a CW complex of dimension
less than `n`. For a complex `C` relative to a base `D` the statement is that a continuous injection
of an open subset of an `n`-manifold into `skeletonLT C m`, the union of `D` and the cells of
dimension less than `m`, takes values in `D` as soon as `m ≤ n`
(`TauCeti.mapsTo_base_of_injOn_of_mapsTo_skeletonLT`).

If the image met an open cell of top dimension, that cell would be open in the skeleton, and reading
the map through its characteristic map would inject a nonempty open subset of the manifold into a
Euclidean space of smaller dimension.
-/

public section

open Module Set Topology Topology.RelCWComplex

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **Invariance of dimension for skeleta.** Let `M` be a manifold modelled on `E`, and let `φ` be a
continuous injection of an open subset of `M` into the union of the base and the cells of dimension
less than `m`. If `m` is at most the dimension of `E`, then `φ` takes values in the base. -/
theorem mapsTo_base_of_injOn_of_mapsTo_skeletonLT {φ : M → X} {W : Set M} (hW : IsOpen W)
    (hφ : ContinuousOn φ W) (hφi : InjOn φ W) {m : ℕ} (hm : m ≤ finrank ℝ E)
    (hφW : MapsTo φ W (skeletonLT C (m : ℕ∞))) : MapsTo φ W D := by
  induction m with
  | zero => simpa [skeletonLT_zero_eq_base] using hφW
  | succ m ih =>
    refine ih (by lia) fun x hx ↦ mem_skeletonLT_of_forall_notMem_openCell m (hφW hx)
      fun e hxe ↦ ?_
    -- Read `φ` near `x` through a chart of `M` and the characteristic map of the `m`-cell `e`.
    let ψ := chartAt E x
    have hU := isOpen_inter_preimage_openCell m hW hφ hφW e
    have hle := (ψ.isOpen_inter_preimage_symm hU).finrank_le_of_continuousOn_of_injOn
      (f := ((map m e).symm ∘ φ) ∘ ψ.symm)
      ⟨ψ x, mem_chart_target _ x, by simpa [ψ] using ⟨hx, hxe⟩⟩
      ((continuousOn_map_symm_comp m hφ e).comp (ψ.continuousOn_symm.mono inter_subset_left)
        fun _ hy ↦ hy.2)
      ((injOn_map_symm_comp m hφi e).comp (ψ.symm.injOn.mono inter_subset_left) fun _ hy ↦ hy.2)
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    lia

end TauCeti
