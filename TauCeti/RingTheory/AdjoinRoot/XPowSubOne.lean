/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.RingTheory.AdjoinRoot.Basic

import TauCeti.Algebra.Ring.GeomSum

/-!
# Transfer maps between the rings `R[q] / (q ^ m - 1)`

Let `R` be a commutative ring and `d ∣ m`. Besides the quotient map
`R[q] / (q ^ m - 1) → R[q] / (q ^ d - 1)`, there is an additive map in the opposite direction, the
*transfer*, given by multiplication by the `q`-integer
`[m/d]_{q ^ d} = 1 + q ^ d + ⋯ + q ^ (m - d)`. It is well defined because
`(q ^ d - 1) [m/d]_{q ^ d} = q ^ m - 1`. In terms of group rings of cyclic groups,
`R[q] / (q ^ m - 1) = R[ℤ/m]`, and the transfer sends an element of `ℤ/d` to the sum of its
preimages in `ℤ/m`.

The quotient maps and the transfers satisfy the relations between the Frobenius and Verschiebung
maps of `q`-Witt vectors.

## Main definitions

* `AdjoinRoot.xPowSubOneTransfer h`: the transfer `R[q] / (q ^ d - 1) → R[q] / (q ^ m - 1)`, for
  `h : d ∣ m`.

## Main results

* `AdjoinRoot.xPowSubOneTransfer_algHomOfDvd_mul`: the projection formula.
* `AdjoinRoot.algHomOfDvd_xPowSubOneTransfer`: the transfer followed by the quotient map is
  multiplication by `m / d`.
* `AdjoinRoot.algHomOfDvd_xPowSubOneTransfer_gcd`: the interchange formula for the transfer from
  `R[q] / (q ^ d - 1)` and the quotient map to `R[q] / (q ^ k - 1)`, for divisors `d` and `k`
  of `m`.
-/

public section

noncomputable section

open Polynomial TauCeti TauCeti.QCrys

namespace AdjoinRoot

variable {R S : Type*} [CommRing R] [CommRing S] {d e k m : ℕ}

/-- The transfer `R[q] / (q ^ d - 1) → R[q] / (q ^ m - 1)` for `d ∣ m`: the additive map sending the
class of `p` to the class of `[m/d]_{q ^ d} p`. -/
def xPowSubOneTransfer (h : d ∣ m) :
    AdjoinRoot (X ^ d - 1 : R[X]) →+ AdjoinRoot (X ^ m - 1 : R[X]) :=
  (mk (X ^ d - 1 : R[X])).toAddMonoidHom.liftOfSurjective mk_surjective
    ⟨(mk (X ^ m - 1 : R[X])).toAddMonoidHom.comp
      (AddMonoidHom.mulLeft (qInteger (X ^ d) (m / d))), fun p hp ↦ by
        obtain ⟨c, rfl⟩ := mk_eq_zero.1 (AddMonoidHom.mem_ker.1 hp)
        refine mk_eq_zero.2 ⟨c, ?_⟩
        rw [AddMonoidHom.coe_mulLeft, ← mul_assoc, qInteger_mul_sub_one, ← pow_mul,
          Nat.mul_div_cancel' h]⟩

@[simp]
theorem xPowSubOneTransfer_mk (h : d ∣ m) (p : R[X]) :
    xPowSubOneTransfer h (mk _ p) =
      qInteger (root (X ^ m - 1 : R[X]) ^ d) (m / d) * mk _ p := by
  -- `mk _ p` is by definition the value at `p` of the additive map underlying `mk _`.
  refine (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ p).trans ?_
  simp

/-- **The projection formula** for the transfer: it is linear over `R[q] / (q ^ m - 1)`. -/
theorem xPowSubOneTransfer_algHomOfDvd_mul (h : d ∣ m) (x : AdjoinRoot (X ^ m - 1 : R[X]))
    (y : AdjoinRoot (X ^ d - 1 : R[X])) :
    xPowSubOneTransfer h (algHomOfDvd R _ _ (dvd_pow_sub_one_of_dvd h) x * y) =
      x * xPowSubOneTransfer h y := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨p', rfl⟩ := mk_surjective y
  rw [algHomOfDvd_mk, ← map_mul, xPowSubOneTransfer_mk, xPowSubOneTransfer_mk, map_mul,
    mul_left_comm]

/-- The quotient map followed by the transfer is multiplication by `[m/d]_{q ^ d}`. -/
@[simp]
theorem xPowSubOneTransfer_algHomOfDvd (h : d ∣ m) (x : AdjoinRoot (X ^ m - 1 : R[X])) :
    xPowSubOneTransfer h (algHomOfDvd R _ _ (dvd_pow_sub_one_of_dvd h) x) =
      qInteger (root (X ^ m - 1 : R[X]) ^ d) (m / d) * x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [algHomOfDvd_mk, xPowSubOneTransfer_mk]

@[simp]
theorem xPowSubOneTransfer_of (h : d ∣ m) (r : R) :
    xPowSubOneTransfer h (of _ r) = qInteger (root (X ^ m - 1 : R[X]) ^ d) (m / d) * of _ r := by
  rw [← mk_C, ← mk_C, xPowSubOneTransfer_mk]

@[simp]
theorem xPowSubOneTransfer_one (h : d ∣ m) :
    xPowSubOneTransfer h (1 : AdjoinRoot (X ^ d - 1 : R[X])) =
      qInteger (root (X ^ m - 1 : R[X]) ^ d) (m / d) := by
  simpa using xPowSubOneTransfer_of h (1 : R)

/-- The transfer commutes with multiplication by constants. -/
theorem xPowSubOneTransfer_of_mul (h : d ∣ m) (r : R) (x : AdjoinRoot (X ^ d - 1 : R[X])) :
    xPowSubOneTransfer h (of _ r * x) = of _ r * xPowSubOneTransfer h x := by
  simpa [algHomOfDvd] using
    xPowSubOneTransfer_algHomOfDvd_mul h (of _ r) x

/-- The transfer commutes with multiplication by `q`. -/
@[simp]
theorem xPowSubOneTransfer_root_mul (h : d ∣ m) (x : AdjoinRoot (X ^ d - 1 : R[X])) :
    xPowSubOneTransfer h (root _ * x) = root _ * xPowSubOneTransfer h x := by
  simpa using
    xPowSubOneTransfer_algHomOfDvd_mul h (root _) x

/-- The transfer along `m ∣ m` is the identity. -/
@[simp]
theorem xPowSubOneTransfer_self (hm : m ≠ 0) (x : AdjoinRoot (X ^ m - 1 : R[X])) :
    xPowSubOneTransfer dvd_rfl x = x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [xPowSubOneTransfer_mk, Nat.div_self (Nat.pos_of_ne_zero hm), qInteger_eq_sum,
    Finset.sum_range_one, pow_zero, one_mul]

/-- Transfers compose: for `e ∣ d ∣ m`, the transfer from `R[q] / (q ^ e - 1)` to
`R[q] / (q ^ m - 1)` factors through `R[q] / (q ^ d - 1)`. -/
@[simp]
theorem xPowSubOneTransfer_xPowSubOneTransfer (he : e ∣ d) (hd : d ∣ m)
    (x : AdjoinRoot (X ^ e - 1 : R[X])) :
    xPowSubOneTransfer hd (xPowSubOneTransfer he x) = xPowSubOneTransfer (he.trans hd) x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  have hq : qInteger (root (X ^ d - 1 : R[X]) ^ e) (d / e) =
      mk _ (qInteger (X ^ e) (d / e)) := by simp
  rw [xPowSubOneTransfer_mk, hq, ← map_mul, xPowSubOneTransfer_mk, xPowSubOneTransfer_mk, map_mul,
    ← mul_assoc, map_qInteger, map_pow, mk_X]
  simp only [qInteger_eq_sum]
  rw [mul_comm (∑ i ∈ _, _), ← Nat.div_mul_div hd he, mul_comm (m / d), geom_sum_range_mul,
    ← pow_mul _ e, Nat.mul_div_cancel' he]

/-- **Interchange of transfers and quotient maps.** Let `d` and `k` be divisors of `m` with
greatest common divisor `g`. The transfer from `R[q] / (q ^ d - 1)` to `R[q] / (q ^ m - 1)` followed
by the quotient map to `R[q] / (q ^ k - 1)` is `m / lcm(d, k)` times the quotient map to
`R[q] / (q ^ g - 1)` followed by the transfer to `R[q] / (q ^ k - 1)`. -/
theorem algHomOfDvd_xPowSubOneTransfer_gcd (hd : d ∣ m) (hk : k ∣ m)
    (x : AdjoinRoot (X ^ d - 1 : R[X])) :
    algHomOfDvd R _ _ (dvd_pow_sub_one_of_dvd hk) (xPowSubOneTransfer hd x) =
      ((m / d.lcm k : ℕ) : AdjoinRoot (X ^ k - 1 : R[X])) *
        xPowSubOneTransfer (Nat.gcd_dvd_right d k)
          (algHomOfDvd R _ _ (dvd_pow_sub_one_of_dvd (Nat.gcd_dvd_left d k)) x) := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain rfl | hm := eq_or_ne m 0
  · rw [xPowSubOneTransfer_mk, Nat.zero_div, Nat.zero_div, qInteger_zero, zero_mul, map_zero,
      Nat.cast_zero, zero_mul]
  have h := qInteger_pow_mul_eq_of_pow_gcd_sub_one_mul_eq_zero (q := root (X ^ k - 1 : R[X]))
    (y := mk _ p) hd (Nat.pos_of_dvd_of_pos hk (Nat.pos_of_ne_zero hm))
    (by rw [Nat.gcd_eq_right hk, root_X_pow_sub_one_pow, sub_self, zero_mul])
  rw [Nat.gcd_eq_right hk, Nat.lcm_eq_left hk] at h
  rw [xPowSubOneTransfer_mk, algHomOfDvd_mk, xPowSubOneTransfer_mk, map_mul, map_qInteger, map_pow,
    algHomOfDvd_root, algHomOfDvd_mk, h]

/-- The transfer followed by the quotient map is multiplication by `m / d`. -/
@[simp]
theorem algHomOfDvd_xPowSubOneTransfer (h : d ∣ m) (x : AdjoinRoot (X ^ d - 1 : R[X])) :
    algHomOfDvd R _ _ (dvd_pow_sub_one_of_dvd h) (xPowSubOneTransfer h x) =
      ((m / d : ℕ) : AdjoinRoot (X ^ d - 1 : R[X])) * x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [xPowSubOneTransfer_mk, map_mul, map_qInteger, map_pow, algHomOfDvd_root, algHomOfDvd_mk,
    root_X_pow_sub_one_pow, qInteger_one_left]

/-- Transfers commute with coefficient homomorphisms. -/
@[simp]
theorem xPowSubOneTransfer_map (h : d ∣ m) (f : R →+* S)
    (x : AdjoinRoot (X ^ d - 1 : R[X])) :
    xPowSubOneTransfer h (map f _ (X ^ d - 1 : S[X]) (by simp) x) =
      map f _ _ (by simp) (xPowSubOneTransfer h x) := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [map_mk, xPowSubOneTransfer_mk, xPowSubOneTransfer_mk, map_mul, map_qInteger, map_pow,
    map_root, map_mk]

end AdjoinRoot
