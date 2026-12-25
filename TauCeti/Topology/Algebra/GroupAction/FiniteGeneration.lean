/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Macbeath.Basic
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Finite generation of groups acting properly discontinuously and cocompactly

A group `Γ` acting properly discontinuously by homeomorphisms on a connected, weakly locally compact
space `E` with compact orbit space is finitely generated
(`ProperlyDiscontinuousSMul.groupFG_of_compactSpace`): some compact set `K` has an interior whose
translates cover `E`, and the elements `γ` for which `γ K` meets `K`, of which there are finitely
many, generate `Γ` (`TauCeti.closure_macbeathGenerators_eq_top`). The action need not be free.

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapter I.8, Theorem 8.10 (generators of a group acting with an open set of representatives).
-/

public section

open Set
open scoped Pointwise

/-- **A group acting properly discontinuously and cocompactly is finitely generated**, if the space
it acts on is connected and weakly locally compact. -/
theorem ProperlyDiscontinuousSMul.groupFG_of_compactSpace (Γ E : Type*) [Group Γ]
    [TopologicalSpace E] [MulAction Γ E] [ContinuousConstSMul Γ E] [ProperlyDiscontinuousSMul Γ E]
    [WeaklyLocallyCompactSpace E] [ConnectedSpace E]
    [CompactSpace (MulAction.orbitRel.Quotient Γ E)] : Group.FG Γ := by
  obtain ⟨L, hL, hLcov⟩ :=
    (TauCeti.MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact (G := Γ) (X := E)).1 ‹_›
  obtain ⟨K, hK, hLK⟩ := exists_compact_superset hL
  refine Group.fg_iff.2 ⟨TauCeti.macbeathGenerators Γ (interior K),
    TauCeti.closure_macbeathGenerators_eq_top isOpen_interior (eq_univ_of_forall fun e ↦ ?_),
    (finite_disjoint_inter_image (Γ := Γ) hK hK).subset fun γ hγ ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := hLcov e
    exact mem_iUnion.2 ⟨γ⁻¹, mem_inv_smul_set_iff.2 (hLK hγ)⟩
  · rw [TauCeti.mem_macbeathGenerators, inter_comm] at hγ
    exact hγ.mono (inter_subset_inter (image_mono interior_subset) interior_subset)
