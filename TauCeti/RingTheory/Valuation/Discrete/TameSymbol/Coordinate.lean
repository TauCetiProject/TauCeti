/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Units
import Mathlib.Algebra.Ring.Int.Parity

/-!
# The coordinate expression of the tame symbol

For integers `r`, `s` and elements `u`, `v` of a commutative group with a sign `-1`, for instance
the unit group of a commutative ring, the **tame coordinate** is

`τ(r, s; u, v) = (-1) ^ (r s) · u ^ s · v ^ (-r)`.

It is the value of the tame symbol of a discretely valued field on `{t ^ r u, t ^ s v}`, for `t` of
order one and units `u`, `v` of the valuation ring, when `u` and `v` are read in the residue field.
The laws of the tame symbol that do not involve addition are identities of this expression: it is
multiplicative in each of the pairs `(r, u)` and `(s, v)`, it is inverted when the pairs are
exchanged, its value on two equal pairs is `(-1) ^ r`, and it does not change when the element `t`
is replaced by `c t`, which replaces `u` by `c ^ (-r) u` and `v` by `c ^ (-s) v`.

## Main definitions

* `TauCeti.tameCoordinate r s u v`: the element `(-1) ^ (r s) · u ^ s · v ^ (-r)`.

## Main results

* `TauCeti.tameCoordinate_add_mul_left`, `TauCeti.tameCoordinate_add_mul_right`: multiplicativity
  in each pair.
* `TauCeti.tameCoordinate_swap`: exchanging the pairs inverts the value.
* `TauCeti.tameCoordinate_self`: the value on two equal pairs is `(-1) ^ r`.
* `TauCeti.tameCoordinate_zpow_mul_zpow_mul`: independence of the element of order one.
* `TauCeti.map_tameCoordinate`: naturality for homomorphisms of rings.

## References

* C. Weibel, *The K-book*, Lemma III.6.3, whose tame symbol is `τ(s, r; v, u)`.
-/

public section

namespace TauCeti

variable {G : Type*} [CommGroup G] [HasDistribNeg G]

/-- The **tame coordinate** `τ(r, s; u, v) = (-1) ^ (r s) · u ^ s · v ^ (-r)`: the value of the tame
symbol on `{t ^ r u, t ^ s v}`, for `t` of order one, in terms of the orders `r`, `s` and the unit
parts `u`, `v`. -/
def tameCoordinate (r s : ℤ) (u v : G) : G :=
  (-1) ^ (r * s) * u ^ s * v ^ (-r)

/-- The tame coordinate is `(-1) ^ (r s) · u ^ s · v ^ (-r)`. -/
theorem tameCoordinate_def (r s : ℤ) (u v : G) :
    tameCoordinate r s u v = (-1) ^ (r * s) * u ^ s * v ^ (-r) :=
  (rfl)

/-- The tame coordinate is multiplicative in its first pair. -/
theorem tameCoordinate_add_mul_left (r r' s : ℤ) (u u' v : G) :
    tameCoordinate (r + r') s (u * u') v = tameCoordinate r s u v * tameCoordinate r' s u' v := by
  simp only [tameCoordinate_def, add_mul, neg_add, zpow_add, mul_zpow]
  ac_rfl

/-- The tame coordinate is multiplicative in its second pair. -/
theorem tameCoordinate_add_mul_right (r s s' : ℤ) (u v v' : G) :
    tameCoordinate r (s + s') u (v * v') = tameCoordinate r s u v * tameCoordinate r s' u v' := by
  simp only [tameCoordinate_def, mul_add, zpow_add, mul_zpow]
  simp only [mul_comm, mul_assoc, mul_left_comm]

/-- Exchanging the two pairs inverts the tame coordinate. -/
theorem tameCoordinate_swap (r s : ℤ) (u v : G) :
    tameCoordinate s r v u = (tameCoordinate r s u v)⁻¹ := by
  rw [tameCoordinate_def, tameCoordinate_def, mul_inv, mul_inv, ← inv_zpow, inv_neg_one,
    ← zpow_neg, ← zpow_neg, neg_neg, mul_comm s r]
  ac_rfl

/-- The tame coordinate of two equal pairs is the sign `(-1) ^ r`. -/
@[simp]
theorem tameCoordinate_self (r : ℤ) (u : G) : tameCoordinate r r u u = (-1) ^ r := by
  rw [tameCoordinate_def, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  rcases Int.even_or_odd r with h | h
  · rw [h.neg_one_zpow, (h.mul_left _).neg_one_zpow]
  · rw [h.neg_one_zpow, (h.mul h).neg_one_zpow]

/-- If the first exponent is zero, the tame coordinate is a power of the first element. -/
@[simp]
theorem tameCoordinate_zero_left (s : ℤ) (u v : G) : tameCoordinate 0 s u v = u ^ s := by
  simp [tameCoordinate_def]

/-- If the second exponent is zero, the tame coordinate is a power of the second element. -/
@[simp]
theorem tameCoordinate_zero_right (r : ℤ) (u v : G) : tameCoordinate r 0 u v = v ^ (-r) := by
  simp [tameCoordinate_def]

/-- **Independence of the element of order one.** The tame coordinate does not change when `u` and
`v` are multiplied by `c ^ r` and `c ^ s`. -/
@[simp]
theorem tameCoordinate_zpow_mul_zpow_mul (r s : ℤ) (c u v : G) :
    tameCoordinate r s (c ^ r * u) (c ^ s * v) = tameCoordinate r s u v := by
  have h : (c ^ r) ^ s * (c ^ s) ^ (-r) = 1 := by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_neg, mul_comm s r, add_neg_cancel, zpow_zero]
  calc tameCoordinate r s (c ^ r * u) (c ^ s * v)
      = (c ^ r) ^ s * (c ^ s) ^ (-r) * tameCoordinate r s u v := by
        simp only [tameCoordinate_def, mul_zpow]
        simp only [mul_comm, mul_assoc, mul_left_comm]
    _ = tameCoordinate r s u v := by rw [h, one_mul]

/-- The tame coordinate of units is natural for homomorphisms of commutative rings. -/
theorem map_tameCoordinate {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (r s : ℤ) (u v : Rˣ) :
    Units.map (f : R →* S) (tameCoordinate r s u v) =
      tameCoordinate r s (Units.map (f : R →* S) u) (Units.map (f : R →* S) v) := by
  have h : Units.map (f : R →* S) (-1) = -1 := Units.ext (by simp)
  simp only [tameCoordinate_def, map_mul, map_zpow, h]

end TauCeti
