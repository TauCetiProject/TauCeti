/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Support

/-!
# Extension by zero from a compact open matrix slice

A locally constant coefficient reduction gives locally constant matrix data after extending
by zero from the compact open slice of matrices over the coefficient subspace.
-/

public section

namespace TauCeti

open Matrix Set Topology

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
  classical
  intro Φ
  let e (x : Matrix m n R) := x.map i
  have he : IsOpenEmbedding e := hi.matrix_map
  let : CompactSpace (Matrix m n R) := inferInstanceAs (CompactSpace (m → n → R))
  have hK : IsCompact (range e) := isCompact_range he.continuous
  have hval (x : Matrix m n R) : Φ (e x) = F (x.map q) :=
    he.injective.extend_apply _ _ _
  have hzero {x : Matrix m n K} (hx : x ∉ range e) : Φ x = 0 :=
    Function.extend_apply' _ _ _ hx
  refine ⟨(IsLocallyConstant.iff_eventually_eq Φ).mpr fun x ↦ ?_,
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
      by_contra hn
      exact hx (hzero hn)⟩
  by_cases hx : x ∈ range e
  · obtain ⟨y, rfl⟩ := hx
    let U : Set (Matrix m n R) := ⋂ a, ⋂ b, {z | q (z a b) = q (y a b)}
    have hU : IsOpen U := isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦
      (hq.isOpen_fiber _).preimage
        ((continuous_id : Continuous (id : Matrix m n R → _)).matrix_elem a b)
    have hy : e y ∈ e '' U := ⟨y, by simp [U], rfl⟩
    filter_upwards [(he.isOpenMap _ hU).mem_nhds hy] with z hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hw' : w.map q = y.map q := Matrix.ext fun a b ↦ mem_iInter.mp (mem_iInter.mp hw a) b
    rw [hval, hval, hw']
  · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [hzero hy, hzero hx]

end TauCeti
