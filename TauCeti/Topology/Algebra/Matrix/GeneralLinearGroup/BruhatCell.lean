/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.CornerRank
public import TauCeti.LinearAlgebra.Matrix.Rank.Continuous
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The topology of the Bruhat cells of `GLₙ`

Let `F` be a topological field and let `B` be the group of upper triangular matrices in `GLₙ(F)`.
For a permutation `w`, the Bruhat cell `B w B` is the set of the `g` with
`Matrix.GeneralLinearGroup.bruhatPerm g = w`. This file proves that it is locally closed.

The cell of `g` is determined by the ranks of the corners of `g`, and each of these ranks is a lower
semicontinuous function of `g`. So the cell is the intersection of the open set on which each rank
is at least its value on `w` and of the closed set on which the sum of all ranks is at most its
value on `w`.

## Main results

* `Matrix.GeneralLinearGroup.isLocallyClosed_setOf_bruhatPerm_eq`: the Bruhat cells of `GLₙ(F)` are
  locally closed.
-/

public section

open Matrix TauCeti Set

namespace Matrix.GeneralLinearGroup

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T1Space F] {n : ℕ}

/-- **The Bruhat cells of `GLₙ` are locally closed**, over a topological field whose points are
closed. -/
theorem isLocallyClosed_setOf_bruhatPerm_eq (w : Equiv.Perm (Fin n)) :
    IsLocallyClosed {g : GL (Fin n) F | bruhatPerm g = w} := by
  let r (g : GL (Fin n) F) (i : Fin (n + 1) × Fin (n + 1)) : ℕ :=
    (g : Matrix (Fin n) (Fin n) F).cornerRank i.1 i.2
  have hr (i) : LowerSemicontinuous fun g ↦ r g i :=
    (lowerSemicontinuous_cornerRank (i.1 : ℕ) i.2).comp Units.continuous_val
  have hcell (g h : GL (Fin n) F) (hgh : r g = r h) : bruhatPerm g = bruhatPerm h :=
    bruhatPerm_eq_of_cornerRank_eq fun i j ↦ congrFun hgh (i, j)
  have hcell' (g h : GL (Fin n) F) (hgh : bruhatPerm g = bruhatPerm h) : r g = r h := by
    obtain ⟨b, hb, c, hc, hg⟩ := DoubleCoset.mem_doubleCoset.1 (mem_doubleCoset_bruhatPerm g)
    obtain ⟨b', hb', c', hc', hh⟩ := DoubleCoset.mem_doubleCoset.1 (mem_doubleCoset_bruhatPerm h)
    funext i
    simp only [r]
    rw [hg, hh, cornerRank_mul_mul hb hc, cornerRank_mul_mul hb' hc', hgh]
  have key : {g : GL (Fin n) F | bruhatPerm g = w} =
      {g | ∀ i, r (permutationGL w) i ≤ r g i} ∩ {g | ∑ i, r g i ≤ ∑ i, r (permutationGL w) i} := by
    ext g
    refine ⟨fun hg ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
    · have := hcell' g (permutationGL w) (by rw [bruhatPerm_permutationGL]; exact hg)
      exact ⟨fun i ↦ (congrFun this i).ge, (congrArg (fun f ↦ ∑ i, f i) this).le⟩
    · refine (hcell g (permutationGL w) (funext fun i ↦ ?_)).trans (bruhatPerm_permutationGL w)
      exact ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ h₁ i).1
        (le_antisymm (Finset.sum_le_sum fun i _ ↦ h₁ i) h₂) i (Finset.mem_univ i)).symm
  rw [key]
  refine IsLocallyClosed.inter (IsOpen.isLocallyClosed ?_) (IsClosed.isLocallyClosed ?_)
  · simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    rcases r (permutationGL w) i with _ | m
    · simp
    · simpa only [Nat.succ_le_iff] using! (hr i).isOpen_preimage m
  · exact (lowerSemicontinuous_sum fun i _ ↦ hr i).isClosed_preimage _

end Matrix.GeneralLinearGroup
