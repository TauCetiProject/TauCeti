/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LocallyFinite
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup

/-!
# Principal unit groups of nilpotent ideals are locally finite

Let `J` be a nilpotent left ideal of a ring `R`, not necessarily commutative, in which some nonzero
natural number `m` is nilpotent. The group of units congruent to `1` modulo `J` is filtered by the
groups of the powers of `J`, and the successive quotients embed into the additive groups
`Jⁿ / Jⁿ⁺¹`, which are killed by a power of `m`. Since extensions of locally finite groups are
locally finite, the group is locally finite.

## Main results

* `Ideal.isLocallyFinite_principalUnitGroup`: the principal unit group of a nilpotent ideal is
  locally finite when some nonzero natural number is nilpotent in the ring.
-/

public section

open TauCeti

/-- Let `J` be a nilpotent left ideal of a ring `R` in which some nonzero natural number `m` is
nilpotent, for instance a ring of positive characteristic. Then the group of units congruent to
`1` modulo `J` is locally finite. -/
theorem Ideal.isLocallyFinite_principalUnitGroup {R : Type*} [Ring R] {J : Ideal R}
    (hJ : IsNilpotent J) {m : ℕ} (hm : m ≠ 0) (hmR : IsNilpotent (m : R)) :
    Group.IsLocallyFinite J.principalUnitGroup := by
  obtain ⟨N, hN⟩ := hJ
  obtain ⟨r, hr⟩ := hmR
  -- Descending induction along the filtration by the groups of the powers of `J`.
  suffices h : ∀ j n, N ≤ n + 1 + j → Group.IsLocallyFinite (J ^ (n + 1)).principalUnitGroup by
    have := h N 0 (by omega)
    rwa [zero_add, Submodule.pow_one] at this
  intro j
  induction j with
  | zero =>
    intro n hn
    rw [le_bot_iff.1 ((Ideal.pow_le_pow_right hn).trans hN.le), Ideal.principalUnitGroup_bot]
    infer_instance
  | succ j ih =>
    intro n hn
    have hle : J ^ (n + 1) * J ^ (n + 1) ≤ J ^ (n + 2) := by
      rw [← Submodule.pow_add _ n.succ_ne_zero]
      exact Ideal.pow_le_pow_right (by omega)
    -- The successive quotient embeds into an additive group killed by `m ^ r`.
    have : Group.IsLocallyFinite (Multiplicative (↥(J ^ (n + 1)) ⧸
        Submodule.comap (J ^ (n + 1)).subtype (J ^ (n + 2)))) := by
      refine Group.isLocallyFinite_multiplicative_iff.2 fun x ↦
        isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m ^ r, pow_pos (Nat.pos_of_ne_zero hm) r, ?_⟩
      rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, hr, zero_smul]
    have := ih (n + 1) (by omega)
    have : Group.IsLocallyFinite (Ideal.principalUnitGroupToQuotient _ _ hle).ker := by
      rw [Ideal.ker_principalUnitGroupToQuotient]
      infer_instance
    exact .of_ker (Ideal.principalUnitGroupToQuotient _ _ hle)
