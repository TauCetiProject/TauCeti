/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Truncated.Basic
import TauCeti.RingTheory.WittVector.Units

/-!
# Units and products in the truncation filtration

Over a ring of characteristic `p`, restriction to any positive length reflects units.
Two truncated Witt vectors multiply to zero if the total number of their initial zero
coordinates is at least the length. In particular each restriction from length `m + 1`
to length `m > 0` has square-zero kernel, as needed to lift bases one coordinate at a time.
-/

public section

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] {m n : ℕ}

/-- Restriction to positive length reflects units, since it retains the zeroth coordinate. -/
instance isLocalHom_truncate [NeZero m] (h : m ≤ n) :
    IsLocalHom (truncate (p := p) (R := R) h) where
  map_nonunit x hx := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
    rw [truncate_wittVector_truncate] at hx
    apply IsUnit.map (WittVector.truncate n)
    rw [WittVector.isUnit_iff_isUnit_coeff_zero, ← constantCoeff_wittVector_truncate (n := m)]
    exact hx.map _

/-- Products vanish when the orders in the Verschiebung filtration add up to at least
the truncation length. This holds without perfectness of the coefficient ring. -/
theorem mul_eq_zero_of_truncate_eq_zero {k : ℕ} {x y : TruncatedWittVector p n R}
    {hm : m ≤ n} {hk : k ≤ n} (hx : truncate hm x = 0) (hy : truncate hk y = 0)
    (h : n ≤ m + k) : x * y = 0 := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n R y
  rw [truncate_wittVector_truncate, ← RingHom.mem_ker, WittVector.mem_ker_truncate] at hx hy
  rw [← map_mul, ← RingHom.mem_ker, WittVector.mem_ker_truncate,
    WittVector.eq_iterate_verschiebung hx, WittVector.eq_iterate_verschiebung hy,
    WittVector.iterate_verschiebung_mul]
  exact fun _ hi ↦ WittVector.iterate_verschiebung_coeff_eq_zero _ (hi.trans_le h)

end TruncatedWittVector
