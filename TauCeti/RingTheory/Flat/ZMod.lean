/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.Basic

import Mathlib.RingTheory.Flat.TorsionFree

/-!
# `ℤ ⧸ n` is not a flat `ℤ`-module

Flat modules over a domain are torsion-free (`Module.Flat.isSMulRegular_of_nonZeroDivisors`), and
multiplication by `n` kills `1 ≠ 0` in `ZMod n`. Hence `ZMod n` is not flat over `ℤ` for `n > 1`
(`TauCeti.not_flat_int_zmod`).
-/

public section

namespace TauCeti

/-- `ℤ ⧸ n` is not flat over `ℤ` for `n > 1`: multiplication by `n` kills `1 ≠ 0`. -/
theorem not_flat_int_zmod {n : ℕ} (hn : 1 < n) : ¬ Module.Flat ℤ (ZMod n) := fun _ ↦ by
  have : Fact (1 < n) := ⟨hn⟩
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := ZMod n)
    (mem_nonZeroDivisors_of_ne_zero (by omega : (n : ℤ) ≠ 0))
  refine (one_ne_zero : (1 : ZMod n) ≠ 0) (h ?_)
  simp

end TauCeti
