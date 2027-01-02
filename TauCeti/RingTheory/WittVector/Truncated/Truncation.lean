/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import TauCeti.Algebra.CharP.Lemmas
public import TauCeti.RingTheory.WittVector.Truncated.Basic
import TauCeti.RingTheory.WittVector.Units

/-!
# Units and products in the truncation filtration

Over a ring of characteristic `p`, restriction to any positive length reflects units.
Two truncated Witt vectors multiply to zero if the total number of their initial zero
coordinates is at least the length. In particular each restriction from length `m + 1`
to length `m > 0` has square-zero kernel, as needed to lift bases one coordinate at a time.
Over a perfect ring, an element killed by `p ^ k` for `k` below the length is divisible by `p`.

## References

* `TruncatedWittVector.natCast_dvd_of_pow_mul_eq_zero` is adapted from the W2 drafts in
  `dadaurs/TauCeti`, file
  `AlgebraicGeometry/Descent/Perfection/VStack/WittVector/PadicLift.lean` of
  `drafts/W2/final/TauCeti`
  at commit `1818de12c886526fc8e7164b51a314b9d85dab2b`.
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

/-- Let `A` be a perfect ring with `p = 0`. For `k < m`, every element of `W_m(A)` killed by `p ^ k`
is divisible by `p`. -/
theorem TruncatedWittVector.natCast_dvd_of_pow_mul_eq_zero {p m k : ℕ} [Fact p.Prime]
    {A : Type*} [CommRing A] [PerfectRing A p] (hA : (p : A) = 0) (hk : k < m)
    {a : TruncatedWittVector p m A} (h : (p : TruncatedWittVector p m A) ^ k * a = 0) :
    (p : TruncatedWittVector p m A) ∣ a := by
  rcases TauCeti.subsingleton_or_charP_of_natCast_eq_zero Fact.out hA with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p m A a
  have h1 : (p : WittVector p A) ^ k * a ∈
      RingHom.ker (WittVector.truncate (p := p) (R := A) m) := by
    rw [RingHom.mem_ker, map_mul, map_pow, map_natCast, h]
  rw [WittVector.ker_truncate, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h2 : a = p * (p ^ n * c) :=
    (WittVector.isRegular_natCast (p := p) (R := A)).left.pow k
      (by linear_combination hc)
  exact ⟨WittVector.truncate _ ((p : WittVector p A) ^ n * c),
    by rw [h2, map_mul, map_natCast]⟩
