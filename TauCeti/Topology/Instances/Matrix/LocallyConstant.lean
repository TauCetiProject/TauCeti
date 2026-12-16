/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.Algebra.Support.Extend
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.LocallyConstant.Basic

/-!
# Extension by zero from a compact open matrix slice

For finite row and column index types, extending a locally constant function by zero from the
matrices over a coefficient space, along an entrywise open embedding with closed range, gives a
locally constant function (`Topology.IsOpenEmbedding.isLocallyConstant_extend_matrix_map`). For
finite index types, a locally constant coefficient reduction gives locally constant, compactly
supported matrix data after extending by zero from the compact open slice of matrices over a
compact open coefficient subspace of an `R1Space`, which is closed there.
-/

public section

namespace Topology.IsOpenEmbedding

open Matrix Set

/-- For finite row and column index types, extension by zero along the entrywise map of an open
embedding with closed range preserves local constancy: the matrices over the coefficient space
form an open slice with closed range. -/
theorem isLocallyConstant_extend_matrix_map {m n R K E : Type*} [Finite m] [Finite n] [Zero E]
    [TopologicalSpace R] [TopologicalSpace K] {i : R → K} (hi : IsOpenEmbedding i)
    (hcl : IsClosed (range i)) {g : Matrix m n R → E} (hg : IsLocallyConstant g) :
    IsLocallyConstant (Function.extend (fun x : Matrix m n R ↦ x.map i) g 0) :=
  hg.extend_zero hi.matrix_map (IsClosedEmbedding.matrix_map ⟨hi.isEmbedding, hcl⟩).isClosed_range

end Topology.IsOpenEmbedding

namespace TauCeti

open Matrix Set Topology

/-- For finite row and column index types, pull a function on matrices back along an entrywise
locally constant map, then extend by zero along an open embedding of a compact coefficient space
into an `R1Space`. The result is locally constant and compactly supported. -/
theorem isLocallyConstant_hasCompactSupport_extend_matrix_map
    {m n R K S E : Type*} [Finite m] [Finite n] [Zero E]
    [TopologicalSpace R] [CompactSpace R] [TopologicalSpace K] [R1Space K]
    (i : R → K) (hi : IsOpenEmbedding i) (q : R → S)
    (hq : IsLocallyConstant q) (F : Matrix m n S → E) :
    let Φ := Function.extend (fun x : Matrix m n R ↦ x.map i) (fun x ↦ F (x.map q)) 0
    IsLocallyConstant Φ ∧ HasCompactSupport Φ := by
  intro Φ
  have hF : IsLocallyConstant fun x : Matrix m n R ↦ F (x.map q) := by
    let : TopologicalSpace S := ⊥
    have : DiscreteTopology S := ⟨rfl⟩
    exact ((IsLocallyConstant.iff_continuous (fun x : Matrix m n R ↦ x.map q)).2
      (continuous_id.matrix_map hq.continuous)).comp F
  -- A compact open set in an `R1Space` is closed.
  have hcl : IsClosed (range i) := isClosed_of_closure_subset
    ((isCompact_range hi.continuous).closure_subset_of_isOpen hi.isOpen_range Subset.rfl)
  exact ⟨hi.isLocallyConstant_extend_matrix_map hcl hF,
    (continuous_id.matrix_map hi.continuous).hasCompactSupport_extend_zero_of_compactSpace _⟩

end TauCeti
