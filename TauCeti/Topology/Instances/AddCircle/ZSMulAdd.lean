/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AddCircle

/-!
# The maps `x ↦ k • x + c` of a circle

On the circle `AddCircle p`, the map `x ↦ k • x + c` with `k : ℤ` is multiplication by `k` followed
by the rotation by `c` (`AddCircle.zsmulAdd k c`). This file computes its fiber over `c`, which is
the set of points killed by `k`.

## Main definitions

* `AddCircle.zsmulAdd`: the continuous map `x ↦ k • x + c`.

## Main results

* `AddCircle.zsmulAdd_eq_iff`: its fiber over `c` consists of the points `x` with `k • x = 0`.
* `AddCircle.ncard_preimage_zsmulAdd_singleton`: for a nonzero period in a division ring of
  characteristic zero, this fiber has `ncard` equal to `|k|`.
* `AddCircle.zsmulAdd_two_eq_iff`: for `k = 2` it is `{0, p / 2}`.
-/

public section

namespace AddCircle

section Group

variable {𝕜 : Type*} [AddCommGroup 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜] {p : 𝕜}

/-- The map `x ↦ k • x + c` of the circle, multiplication by the integer `k` followed by the
rotation by `c`. -/
def zsmulAdd (k : ℤ) (c : AddCircle p) : C(AddCircle p, AddCircle p) :=
  ⟨fun x ↦ k • x + c, (continuous_zsmul k).add continuous_const⟩

@[simp]
theorem zsmulAdd_apply (k : ℤ) (c x : AddCircle p) : zsmulAdd k c x = k • x + c :=
  (rfl)

/-- The underlying function of `zsmulAdd k c` is `x ↦ k • x + c`. -/
theorem coe_zsmulAdd (k : ℤ) (c : AddCircle p) : ⇑(zsmulAdd k c) = fun x ↦ k • x + c :=
  (rfl)

/-- The fiber of `x ↦ k • x + c` over `c` consists of the points killed by `k`. -/
theorem zsmulAdd_eq_iff {k : ℤ} {c x : AddCircle p} : zsmulAdd k c x = c ↔ k • x = 0 := by
  rw [zsmulAdd_apply, add_eq_right]

end Group

section DivisionRing

variable {𝕜 : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜] {p : 𝕜}

/-- For a nonzero period, the fiber of `x ↦ k • x + c` over `c` has `|k|` points. For `k = 0`
both sides are `0`, as the fiber is then the whole circle, which is infinite. -/
theorem ncard_preimage_zsmulAdd_singleton [CharZero 𝕜] [NeZero p] (k : ℤ)
    (c : AddCircle p) : (zsmulAdd k c ⁻¹' {c}).ncard = k.natAbs := by
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)).trans
    (natCard_torsionBy p (n := k.natAbs))
  rw [Set.mem_preimage, Set.mem_singleton_iff, zsmulAdd_eq_iff, AddSubgroup.torsionBy.nsmul_iff,
    natAbs_nsmul_eq_zero]

/-- The fiber of `x ↦ 2 • x + c` over `c` is `{0, p / 2}`, whenever `2` is nonzero in `𝕜`. -/
theorem zsmulAdd_two_eq_iff (h2 : (2 : 𝕜) ≠ 0) {c x : AddCircle p} :
    zsmulAdd 2 c x = c ↔ x = 0 ∨ x = ((p / 2 : 𝕜) : AddCircle p) := by
  rw [zsmulAdd_eq_iff]
  refine ⟨eq_zero_or_eq_coe_period_div_two p h2, ?_⟩
  rintro (rfl | rfl)
  · exact smul_zero _
  · rw [← coe_zsmul, zsmul_eq_mul, Int.cast_ofNat, ← Nat.cast_ofNat, Nat.cast_comm,
      Nat.cast_ofNat, div_mul_cancel₀ p h2, coe_period]

end DivisionRing

end AddCircle
