/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Complex conjugates of the adjoined root

If a complex embedding of `E[X]/(P)` sends the root to a number of rational squared norm `ν`,
the conjugate of that image is `ν` divided by it (`AdjoinRoot.conj_apply_root`).
-/

public section

open Polynomial
open scoped ComplexConjugate

namespace AdjoinRoot

variable {E : Type*} [Field E] {P : E[X]}

/-- If the image of the adjoined root under `φ` has squared norm `ν`, its conjugate is `ν`
divided by that image. No irreducibility assumption is required. -/
theorem conj_apply_root {ν : ℚ} (φ : AdjoinRoot P →+* ℂ)
    (h : star (φ (root P)) * φ (root P) = ν) :
    conj (φ (root P)) = ν / φ (root P) := by
  rcases eq_or_ne (φ (root P)) 0 with h0 | h0
  · rw [h0, map_zero, div_zero]
  · rw [eq_div_iff h0, ← h, Complex.star_def]

end AdjoinRoot
