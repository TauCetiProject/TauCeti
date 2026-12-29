/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod
import Mathlib.Algebra.CharZero.Infinite

/-!
# Power classes of the profinite integers

The multiples of a positive integer `n` in the profinite integers are precisely the kernel of
reduction modulo `n`. Thus a procyclic factor isomorphic to `ℤ̂` contributes a factor of `n` to
the number of `n`-th power classes of a commutative group.
-/

public section

namespace TauCeti.zHat

universe u

/-- Reduction of a profinite integer modulo `n` vanishes exactly on multiples of `n`. -/
theorem toZMod_eq_zero_iff_dvd (n : ℕ+) (x : Additive zHat.{u}) :
    toZMod n x = 0 ↔ (n.val : Additive zHat.{u}) ∣ x := by
  constructor
  · -- The implication is closed since the kernel is open and the multiples form a compact set.
    have hc : IsClosed {y : Additive zHat.{u} | (n.val : Additive zHat.{u}) ∣ y} := by
      simp only [dvd_def, eq_comm (b := _ * _)]
      exact (continuous_const.mul continuous_id).isClosedMap.isClosed_range
    refine denseRange_intCast.induction_on x
      (isClosed_imp ((isOpen_discrete {0}).preimage (continuous_toZMod n)) hc) ?_
    intro k hk
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
    exact_mod_cast map_dvd (Int.castRingHom (Additive zHat.{u})) hk
  · rintro ⟨y, rfl⟩
    simp

/-- The multiples of a positive integer `n` in `ℤ̂` form the reduction kernel modulo `n`. -/
theorem range_nsmul_eq_modSubgroup (n : ℕ+) :
    (nsmulAddMonoidHom (α := Additive zHat.{u}) n).range =
      (modSubgroup n).toSubgroup.toAddSubgroup := by
  ext x
  rw [Additive.mem_toAddSubgroup]
  refine Iff.trans ?_ (mem_modSubgroup n x.toMul).symm
  rw [ofMul_toMul, toZMod_eq_zero_iff_dvd, AddMonoidHom.mem_range, dvd_def]
  exact exists_congr fun y ↦ by simp [nsmul_eq_mul, eq_comm]

/-- The multiples of `n` have index `n` in the profinite integers. When `n = 0`, the index is
infinite and is recorded as zero. -/
@[simp]
theorem index_range_nsmul (n : ℕ) :
    (nsmulAddMonoidHom (α := Additive zHat.{u}) n).range.index = n := by
  by_cases hn : n = 0
  · subst n
    have h : nsmulAddMonoidHom (α := Additive zHat.{u}) 0 = 0 :=
      AddMonoidHom.ext fun x ↦ by simp
    rw [h, AddMonoidHom.range_zero, AddSubgroup.index_bot, Nat.card_eq_zero_of_infinite]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, m.val = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  rw [range_nsmul_eq_modSubgroup m, Subgroup.index_toAddSubgroup, modSubgroup_index]

end TauCeti.zHat
