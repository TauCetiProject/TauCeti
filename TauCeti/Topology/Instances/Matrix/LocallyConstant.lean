/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Support
import TauCeti.Topology.LocallyConstant.Basic

/-!
# Extension by zero from a compact open matrix slice

Extending a function by zero from the matrices over a compact coefficient space gives a compactly
supported function (`TauCeti.hasCompactSupport_extend_matrix_map`). A locally constant
coefficient reduction gives locally constant matrix data after extending by zero from the
compact open slice of matrices over the coefficient subspace.
-/

public section

namespace TauCeti

open Matrix Set Topology

/-- Extension by zero from the matrices over a compact coefficient space has compact support. -/
theorem hasCompactSupport_extend_matrix_map {m n R K E : Type*} [Zero E] [TopologicalSpace R]
    [CompactSpace R] [TopologicalSpace K] [R1Space K] {i : R → K} (hi : Continuous i)
    (g : Matrix m n R → E) :
    HasCompactSupport (Function.extend (fun x : Matrix m n R ↦ x.map i) g 0) := by
  let : CompactSpace (Matrix m n R) := inferInstanceAs (CompactSpace (m → n → R))
  let : R1Space (Matrix m n K) := inferInstanceAs (R1Space (m → n → K))
  refine .of_support_subset_isCompact (isCompact_range (continuous_id.matrix_map hi))
    fun x hx ↦ ?_
  by_contra hn
  exact hx (Function.extend_apply' _ _ _ hn)

/-- Pull a function on matrices back along an entrywise locally constant map, then extend by
zero along a compact open coefficient embedding. The result is locally constant and compactly
supported. -/
theorem isLocallyConstant_hasCompactSupport_extend_matrix_map
    {m n R K S E : Type*} [Finite m] [Finite n] [Zero E]
    [TopologicalSpace R] [CompactSpace R] [TopologicalSpace K] [T2Space K]
    (i : R → K) (hi : IsOpenEmbedding i) (q : R → S)
    (hq : IsLocallyConstant q) (F : Matrix m n S → E) :
    let Φ := Function.extend (fun x : Matrix m n R ↦ x.map i) (fun x ↦ F (x.map q)) 0
    IsLocallyConstant Φ ∧ HasCompactSupport Φ := by
  intro Φ
  let : CompactSpace (Matrix m n R) := inferInstanceAs (CompactSpace (m → n → R))
  have he : IsOpenEmbedding fun x : Matrix m n R ↦ x.map i := hi.matrix_map
  have hF : IsLocallyConstant fun x : Matrix m n R ↦ F (x.map q) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun y ↦ ?_
    let U : Set (Matrix m n R) := ⋂ a, ⋂ b, {z | q (z a b) = q (y a b)}
    have hU : IsOpen U := isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦
      (hq.isOpen_fiber _).preimage
        ((continuous_id : Continuous (id : Matrix m n R → _)).matrix_elem a b)
    filter_upwards [hU.mem_nhds (by simp [U])] with w hw
    have hw' : w.map q = y.map q := Matrix.ext fun a b ↦ mem_iInter.mp (mem_iInter.mp hw a) b
    rw [hw']
  exact ⟨hF.extend_zero he (isCompact_range he.continuous).isClosed,
    hasCompactSupport_extend_matrix_map hi.continuous _⟩

end TauCeti
