/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot

/-!
# Images of the adjoined root
-/

public section

open Polynomial

namespace AdjoinRoot

variable {E K : Type*} [CommRing E] [CommRing K] [IsDomain K] {P : E[X]}

/-- The image of the root of `P` under a ring homomorphism `φ : E[X]/(P) → K` is a root of the
image of `P` under the restriction of `φ` to `E`, for any integral domain `K`, provided that
image polynomial is nonzero. -/
theorem apply_root_mem_roots_map (φ : AdjoinRoot P →+* K) (hP : P.map (φ.comp (of P)) ≠ 0) :
    φ (root P) ∈ (P.map (φ.comp (of P))).roots := by
  rw [mem_roots hP, IsRoot, eval_map,
    ← hom_eval₂, eval₂_root, map_zero]

end AdjoinRoot
