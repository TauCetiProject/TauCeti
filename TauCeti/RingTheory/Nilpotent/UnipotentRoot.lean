/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib.Dynamics.Newton
import TauCeti.Algebra.Algebra.NatCast

/-!
# Roots of unipotent elements

For a natural number `r` invertible in any ring, Newton's method in singly generated
subalgebras over the centre gives a unique unipotent `r`-th root
(`IsUnit.existsUnique_isNilpotent_sub_one_and_pow_eq`).

## Integral powers in rational algebras

Let `A` be an associative, possibly noncommutative, rational algebra. A unit `u` of `A` is
*unipotent* if `u - 1` is nilpotent. The finite exponential and logarithm are mutually inverse
bijections between nilpotent and unipotent elements, and `log (u ^ n) = n • log u`
(`Units.log_zpow`). Taking an `m`-th root of a unipotent unit therefore amounts to dividing its
logarithm by `m`, which gives unipotent units canonical roots of every nonzero integral order.

For a unipotent unit `u` and a nonzero integer `m`, this file proves:

* `Units.nilpotentExpUnit_inv_smul_log_zpow`: the unipotent unit `exp (m⁻¹ • log u)` is an
  `m`-th root of `u`;
* `Units.eq_exp_inv_smul_log_of_zpow_eq`: every unipotent `m`-th root of a unit `u` is
  `exp (m⁻¹ • log u)`; here only the root, not `u`, is assumed unipotent;
* `Units.existsUnique_isNilpotent_sub_one_and_zpow_eq`: `u` has exactly one unipotent `m`-th
  root.

Uniqueness holds among unipotent units only: in `ℚ` the unit `-1` is a second square root
of `1`. For `m = 0` it fails as soon as `A` has a unipotent unit other than `1`, since every
unit has zeroth power `1`.

Compare `TauCeti.RingTheory.Nilpotent.Sqrt`, which constructs a square root of `1 + x` for
nilpotent `x` as a polynomial in `x` over any commutative ring in which `2` is a unit, without
uniqueness, and `TauCeti.RingTheory.Nilpotent.BinomialPow`, which defines powers `u ^ t` with
exponents `t` in a binomial ring. Here the algebra is rational, the order `m` is any nonzero
integer, and the root is unique among unipotent units.
-/

public section

namespace Units

open IsNilpotent TauCeti

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- For a nonzero integer `m`, the unipotent unit `exp (m⁻¹ • log u)` is an `m`-th root of the
unipotent unit `u`. -/
theorem nilpotentExpUnit_inv_smul_log_zpow (u : Aˣ) (hu : IsNilpotent ((u : A) - 1)) {m : ℤ}
    (hm : m ≠ 0) : nilpotentExpUnit ((isNilpotent_log hu).smul ((m : ℚ)⁻¹)) ^ m = u := by
  set w := nilpotentExpUnit ((isNilpotent_log hu).smul ((m : ℚ)⁻¹))
  have hw : IsNilpotent ((w : A) - 1) := by
    simpa [w] using isNilpotent_exp_sub_one ((isNilpotent_log hu).smul ((m : ℚ)⁻¹))
  apply Units.ext
  rw [← exp_zsmul_log w hw m, coe_nilpotentExpUnit,
    log_exp ((isNilpotent_log hu).smul ((m : ℚ)⁻¹)), ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
    mul_inv_cancel₀ (Int.cast_ne_zero.mpr hm), one_smul, exp_log hu]

/-- A unipotent `m`-th root of a unit `u`, for a nonzero integer `m`, is `exp (m⁻¹ • log u)`. -/
theorem eq_exp_inv_smul_log_of_zpow_eq {u w : Aˣ} (hw : IsNilpotent ((w : A) - 1)) {m : ℤ}
    (hm : m ≠ 0) (h : w ^ m = u) : (w : A) = exp ((m : ℚ)⁻¹ • log (u : A)) := by
  rw [← h, log_zpow w hw m, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Int.cast_ne_zero.mpr hm), one_smul, exp_log hw]

/-- **Unipotent roots.** For a nonzero integer `m`, a unipotent unit has exactly one unipotent
`m`-th root. -/
theorem existsUnique_isNilpotent_sub_one_and_zpow_eq (u : Aˣ) (hu : IsNilpotent ((u : A) - 1))
    {m : ℤ} (hm : m ≠ 0) : ∃! w : Aˣ, IsNilpotent ((w : A) - 1) ∧ w ^ m = u := by
  refine ⟨nilpotentExpUnit ((isNilpotent_log hu).smul ((m : ℚ)⁻¹)),
    ⟨by simpa using isNilpotent_exp_sub_one ((isNilpotent_log hu).smul ((m : ℚ)⁻¹)),
      nilpotentExpUnit_inv_smul_log_zpow u hu hm⟩, fun w ⟨hw, h⟩ ↦ Units.ext ?_⟩
  rw [eq_exp_inv_smul_log_of_zpow_eq hw hm h, coe_nilpotentExpUnit]

/-- A unit commuting with a nonzero integral power of a unipotent unit also commutes with
that unipotent unit. -/
theorem commute_of_commute_zpow_of_isNilpotent_sub_one {u v : Aˣ}
    (hu : IsNilpotent ((u : A) - 1)) {m : ℤ} (hm : m ≠ 0)
    (hc : Commute v (u ^ m)) : Commute v u := by
  let w := v * u * v⁻¹
  have hw : IsNilpotent ((w : A) - 1) := by
    have he : (w : A) - 1 = (v : A) * ((u : A) - 1) * (v⁻¹ : Aˣ) := by
      simp [w, mul_sub, sub_mul, mul_assoc]
    obtain ⟨n, hn⟩ := hu
    exact ⟨n, by rw [he, v.conj_pow, hn, mul_zero, zero_mul]⟩
  have hp : w ^ m = u ^ m := by
    calc
      w ^ m = v * u ^ m * v⁻¹ := (map_zpow (MulAut.conj v) u m).symm
      _ = u ^ m := by rw [hc.eq]; simp [mul_assoc]
  have heq : w = u := Units.ext
    ((eq_exp_inv_smul_log_of_zpow_eq hw hm hp).trans
      (eq_exp_inv_smul_log_of_zpow_eq hu hm rfl).symm)
  exact (commute_iff_eq _ _).mpr (by simpa [w, mul_assoc] using congrArg (· * v) heq)

end Units

open scoped IsMulCommutative
open Polynomial

namespace IsUnit

variable {r : ℕ}

/-- For invertible `r`, a unipotent element has a unique unipotent `r`-th root. -/
private theorem existsUnique_root_of_comm {S : Type*} [CommRing S] (hr : IsUnit (r : S)) {u : S}
    (hu : IsNilpotent (u - 1)) : ∃! v : S, IsNilpotent (v - 1) ∧ v ^ r = u := by
  have h := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero (R := S) (S := S)
    (P := X ^ r - C u) (x := 1) (by simpa [← isNilpotent_neg_iff (x := u - 1)] using hu)
    (by simpa [derivative_X_pow] using hr)
  simpa [← isNilpotent_neg_iff (x := _ - (1 : S)), sub_eq_zero] using h

/-- A unipotent element has a unique unipotent `r`-th root when `r` is a unit.
The ring need not be commutative. -/
theorem existsUnique_isNilpotent_sub_one_and_pow_eq {E : Type*} [Ring E] (hr : IsUnit (r : E))
    {u : E} (hu : IsNilpotent (u - 1)) : ∃! v : E, IsNilpotent (v - 1) ∧ v ^ r = u := by
  let K := Subring.center E
  have hc : IsUnit (r : K) := by
    have hm : (hr.unit : E) ∈ Set.center E := by
      rw [hr.unit_spec]
      exact Set.natCast_mem_center E r
    exact ⟨K.toSubmonoid.unitsEquivUnitsType ⟨hr.unit, hm, Set.units_inv_mem_center hm⟩,
      Subtype.ext hr.unit_spec⟩
  -- In the commutative algebra that `w` generates, each such element `u` has a unique root.
  have key (w : E) (u : Algebra.adjoin K {w}) (hu : IsNilpotent ((u : E) - 1)) :
      ∃! v : Algebra.adjoin K {w}, IsNilpotent ((v : E) - 1) ∧ v ^ r = u := by
    have hval (v : Algebra.adjoin K {w}) : IsNilpotent ((v : E) - 1) ↔ IsNilpotent (v - 1) :=
      IsNilpotent.map_iff (f := (Algebra.adjoin K {w}).val) Subtype.val_injective (r := v - 1)
    have hr' : IsUnit (r : Algebra.adjoin K {w}) := hc.natCast_of_algebra
    simp only [hval] at hu ⊢
    exact existsUnique_root_of_comm (S := Algebra.adjoin K {w}) hr' hu
  obtain ⟨v, ⟨hv, hvu⟩, -⟩ := key u ⟨u, Algebra.self_mem_adjoin_singleton K u⟩ hu
  replace hvu : (v : E) ^ r = u := congrArg Subtype.val hvu
  refine ⟨v, ⟨hv, hvu⟩, fun w ⟨hw, hwu⟩ ↦ ?_⟩
  -- Both `w` and `v` are in the algebra that `w` generates.
  let w' : Algebra.adjoin K {w} := ⟨w, Algebra.self_mem_adjoin_singleton K w⟩
  have hle : Algebra.adjoin K {u} ≤ Algebra.adjoin K {w} :=
    Algebra.adjoin_singleton_le (hwu ▸ pow_mem w'.property r)
  have h := (key w (w' ^ r) (by simpa [w', hwu] using hu)).unique (y₁ := w')
    (y₂ := ⟨v, hle v.property⟩) ⟨hw, rfl⟩ ⟨hv, Subtype.ext (hvu.trans hwu.symm)⟩
  exact congrArg Subtype.val h

end IsUnit
