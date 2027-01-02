/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Regularity of finite-index alephs
-/

public section

universe v

namespace Cardinal

/-- Every cardinal `ℵ_ m` is regular (as `m : ℕ`). -/
lemma isRegular_aleph_nat (m : ℕ) : Cardinal.IsRegular (ℵ_ m : Cardinal.{v}) := by
  cases m with
  | zero => simpa using isRegular_aleph0.{v}
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one]
    exact isRegular_aleph_add_one (k : Ordinal.{v})

end Cardinal
