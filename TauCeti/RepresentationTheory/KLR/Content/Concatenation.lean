/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.Basic
public import TauCeti.RepresentationTheory.KLR.Content.Basic

/-!
# Content projections placed on a block

A block map places the quiver Hecke algebra on `n` strands on `n` consecutive strands of a larger
one. This file records how the image of a content projection `e(ν)` interacts with the sequence
idempotents of the larger algebra: `e(l)` survives multiplication by it exactly when `l` has
content `ν` on the block.
-/

public section

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k}

/-- A block content idempotent, cut down by a sequence idempotent of the larger algebra, survives
exactly when the larger sequence has the given content on the block. -/
@[simp]
theorem e_mul_blockMap_contentIdempotent {a n m : ℕ} (h : a + n ≤ m) (l : Fin m → I)
    (ν : I →₀ ℕ) :
    e l * blockMap P a n m h (contentIdempotent ν) =
      if content (fun r : Fin n ↦ l ⟨a + r, by omega⟩) = ν then e l else 0 := by
  rw [contentIdempotent_def, map_sum, Finset.mul_sum]
  simp only [e_mul_blockMap_e]
  rw [Finset.sum_ite_eq]
  simp

end QuiverHeckeAlgebra

end TauCeti.KLR
