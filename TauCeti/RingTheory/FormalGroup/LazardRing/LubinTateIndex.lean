/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Defs
public import Mathlib.Order.Monotone.Basic

/-!
# Generator indices for Lubin–Tate deformations

In a Lubin–Tate deformation of a formal group law of height `h` in characteristic `p`, the
parameter `t_{i+1}` moves the Lazard generator of index `p ^ (i + 1) - 1`, which governs total
degree `p ^ (i + 1)`. This file isolates `TauCeti.lubinTateIndex` and its monotonicity and coercion
lemmas so that both the generic Lubin–Tate formal group law and the canonical Lubin–Tate
2-cocycles can share the indexing without cross-importing each other.

## Main definitions

* `TauCeti.lubinTateIndex hp i`: the positive integer `p ^ (i + 1) - 1` for `1 < p`.

## Main results

* `TauCeti.coe_lubinTateIndex`: underlying natural number `p ^ (i + 1) - 1`.
* `TauCeti.coe_lubinTateIndex_add_one`: `(lubinTateIndex hp i : ℕ) + 1 = p ^ (i + 1)`.
* `TauCeti.lubinTateIndex_strictMono`, `TauCeti.lubinTateIndex_lt_lubinTateIndex_iff`,
  `TauCeti.lubinTateIndex_injective`: strict monotonicity and injectivity of `lubinTateIndex hp`.
-/

public section

namespace TauCeti

variable {p : ℕ}

/-- The index `p ^ (i + 1) - 1` of the Lazard generator moved by the Lubin–Tate parameter
`t_{i+1}`. The generator of this index governs the part of degree `p ^ (i + 1)` of a formal group
law. -/
def lubinTateIndex (hp : 1 < p) (i : ℕ) : ℕ+ :=
  ⟨p ^ (i + 1) - 1, Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero i) hp)⟩

theorem coe_lubinTateIndex (hp : 1 < p) (i : ℕ) : (lubinTateIndex hp i : ℕ) = p ^ (i + 1) - 1 :=
  (rfl)

/-- The degree governed by the generator `lubinTateIndex hp i` is `p ^ (i + 1)`. -/
theorem coe_lubinTateIndex_add_one (hp : 1 < p) (i : ℕ) :
    (lubinTateIndex hp i : ℕ) + 1 = p ^ (i + 1) := by
  rw [coe_lubinTateIndex, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]

theorem lubinTateIndex_strictMono (hp : 1 < p) : StrictMono (lubinTateIndex hp) := fun i j hij ↦ by
  rw [← PNat.coe_lt_coe, ← Nat.add_lt_add_iff_right (k := 1), coe_lubinTateIndex_add_one,
    coe_lubinTateIndex_add_one]
  exact Nat.pow_lt_pow_right hp (by omega)

@[simp]
theorem lubinTateIndex_lt_lubinTateIndex_iff (hp : 1 < p) {i j : ℕ} :
    lubinTateIndex hp i < lubinTateIndex hp j ↔ i < j :=
  (lubinTateIndex_strictMono hp).lt_iff_lt

theorem lubinTateIndex_injective (hp : 1 < p) : Function.Injective (lubinTateIndex hp) :=
  (lubinTateIndex_strictMono hp).injective

end TauCeti
