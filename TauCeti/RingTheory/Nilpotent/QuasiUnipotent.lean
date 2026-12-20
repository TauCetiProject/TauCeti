/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.RingTheory.Nilpotent.Log
import TauCeti.RingTheory.Nilpotent.GeomSum

/-!
# The monodromy operator of a quasi-unipotent unit

Let `A` be a ring that is an algebra over the rational numbers, for example the endomorphism
ring of a module over a `ℚ`-algebra. A unit `u` of `A` is quasi-unipotent if a power `u ^ m`
with `m ≠ 0` is unipotent. Its monodromy operator is the nilpotent element `N = m⁻¹ • log (u ^
m)`. It does not depend on `m`. The unit `u * exp (-N)` has finite order and commutes with `N`.
So `u` is the product of a unit of finite order and the exponential of a nilpotent element that
commute, and this decomposition is unique.

Now let `F` be a unit with the tame relation `F * u * F⁻¹ = u ^ q`. Then `F * N * F⁻¹ = q • N`,
and the part of finite order satisfies the tame relation also. The bijection with Weil–Deligne data
that follows is in `TauCeti/RepresentationTheory/WeilDeligne/Tame.lean`.

Over a field of characteristic zero, the part of finite order of an invertible matrix is its
semisimple part. The construction here needs no field and no Jordan decomposition.

## Main declarations

* `Units.IsQuasiUnipotent`: a nonzero power is unipotent.
* `Units.monodromy` and `Units.monodromy_eq`: the monodromy operator, for each exponent.
* `Units.finitePart`: the part of finite order.
* `Units.monodromy_mul_exp` and `Units.finitePart_mul_exp`: the decomposition is unique.
* `Units.conj_monodromy_of_conj_eq_pow`: the scaling of the monodromy operator.
* `Units.conj_finitePart_of_conj_eq_pow` and `Units.conj_mul_exp_of_conj_eq_pow`: the tame relation
  for the part of finite order and for a product.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in
  *Modular functions of one variable II*, Lecture Notes in Math. 349 (1973), §8.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.4 and Proposition VIII.2.5.
-/

public section

open IsNilpotent TauCeti

namespace Units

variable {A : Type*} [Ring A]

/-- A unit is quasi-unipotent if a nonzero power is unipotent. -/
def IsQuasiUnipotent (u : Aˣ) : Prop :=
  ∃ m : ℕ, m ≠ 0 ∧ IsNilpotent (((u ^ m : Aˣ) : A) - 1)

/-- The characterization of the quasi-unipotent units. -/
theorem isQuasiUnipotent_iff {u : Aˣ} :
    IsQuasiUnipotent u ↔ ∃ m : ℕ, m ≠ 0 ∧ IsNilpotent (((u ^ m : Aˣ) : A) - 1) := by
  rw [IsQuasiUnipotent]

/-- A conjugate of a unit is quasi-unipotent if and only if the unit is quasi-unipotent. -/
@[simp]
theorem isQuasiUnipotent_conj_iff {u : Aˣ} (v : Aˣ) :
    IsQuasiUnipotent (v * u * v⁻¹) ↔ IsQuasiUnipotent u := by
  simp only [isQuasiUnipotent_iff, _root_.conj_pow, Units.val_mul,
    isNilpotent_conj_sub_one_iff]

/-- A nonzero power of a unit is quasi-unipotent if and only if the unit is quasi-unipotent. -/
theorem isQuasiUnipotent_pow_iff {u : Aˣ} {q : ℕ} (hq : q ≠ 0) :
    IsQuasiUnipotent (u ^ q) ↔ IsQuasiUnipotent u := by
  simp only [isQuasiUnipotent_iff]
  refine ⟨fun ⟨m, hm, h⟩ ↦ ⟨q * m, mul_ne_zero hq hm, by rwa [pow_mul]⟩,
    fun ⟨m, hm, h⟩ ↦ ⟨m, hm, ?_⟩⟩
  rw [pow_right_comm]
  simpa only [Units.val_pow_eq_pow_val] using h.isNilpotent_pow_sub_one q

variable [Algebra ℚ A]

open Classical in
/-- **The monodromy operator of a quasi-unipotent unit**: `m⁻¹ • log (u ^ m)` for an exponent `m ≠
0` such that `u ^ m` is unipotent. It is zero if `u` is not quasi-unipotent. -/
noncomputable def monodromy (u : Aˣ) : A :=
  if h : IsQuasiUnipotent u then (h.choose : ℚ)⁻¹ • log ((u ^ h.choose : Aˣ) : A) else 0

/-- The monodromy operator of a unit that is not quasi-unipotent is zero by definition. -/
@[simp]
theorem monodromy_eq_zero {u : Aˣ} (hu : ¬ IsQuasiUnipotent u) : monodromy u = 0 := by
  rw [monodromy, dite_eq_right hu]

private theorem log_pow {u : Aˣ} (h : IsNilpotent ((u : A) - 1)) (k : ℕ) :
    log ((u ^ k : Aˣ) : A) = (k : ℚ) • log (u : A) := by
  rw [← zpow_natCast, log_zpow _ h, natCast_zsmul, Nat.cast_smul_eq_nsmul]

private theorem inv_smul_log_pow_mul {u : Aˣ} {m k : ℕ} (hk : k ≠ 0)
    (h : IsNilpotent (((u ^ m : Aˣ) : A) - 1)) :
    ((m * k : ℕ) : ℚ)⁻¹ • log ((u ^ (m * k) : Aˣ) : A) =
      (m : ℚ)⁻¹ • log ((u ^ m : Aˣ) : A) := by
  rw [pow_mul, log_pow h, Nat.cast_mul, _root_.mul_inv, mul_smul,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hk)]

/-- **The monodromy operator does not depend on the exponent.** -/
theorem monodromy_eq {u : Aˣ} {m : ℕ} (hm : m ≠ 0) (h : IsNilpotent (((u ^ m : Aˣ) : A) - 1)) :
    monodromy u = (m : ℚ)⁻¹ • log ((u ^ m : Aˣ) : A) := by
  have hu : IsQuasiUnipotent u := ⟨m, hm, h⟩
  rw [monodromy, dite_eq_left hu, ← inv_smul_log_pow_mul hm hu.choose_spec.2,
    ← inv_smul_log_pow_mul hu.choose_spec.1 h, mul_comm]

/-- The monodromy operator is nilpotent. -/
theorem isNilpotent_monodromy (u : Aˣ) : IsNilpotent (monodromy u) := by
  rw [monodromy]
  split_ifs with h
  · exact (isNilpotent_log h.choose_spec.2).smul _
  · exact IsNilpotent.zero

private theorem monodromy_pow_of_isQuasiUnipotent {u : Aˣ} (hu : IsQuasiUnipotent u) (q : ℕ) :
    monodromy (u ^ q) = q • monodromy u := by
  obtain ⟨m, hm, h⟩ := hu
  have h' : IsNilpotent ((((u ^ q) ^ m : Aˣ) : A) - 1) := by
    rw [pow_right_comm]
    simpa only [Units.val_pow_eq_pow_val] using h.isNilpotent_pow_sub_one q
  rw [monodromy_eq hm h', monodromy_eq hm h, pow_right_comm, log_pow h, Nat.cast_smul_eq_nsmul,
    smul_comm]

/-- The monodromy operator of a power. -/
theorem monodromy_pow (u : Aˣ) (q : ℕ) : monodromy (u ^ q) = q • monodromy u := by
  by_cases hu : IsQuasiUnipotent u
  · exact monodromy_pow_of_isQuasiUnipotent hu q
  rcases eq_or_ne q 0 with rfl | hq
  · have h1 : IsQuasiUnipotent (1 : Aˣ) := isQuasiUnipotent_iff.mpr ⟨1, one_ne_zero, by simp⟩
    simpa using monodromy_pow_of_isQuasiUnipotent h1 0
  · rw [monodromy_eq_zero hu, monodromy_eq_zero (mt (isQuasiUnipotent_pow_iff hq).mp hu),
      smul_zero]

/-- The monodromy operator of a conjugate. -/
theorem monodromy_conj (u v : Aˣ) :
    monodromy (v * u * v⁻¹) = v * monodromy u * (v⁻¹ : Aˣ) := by
  by_cases hu : IsQuasiUnipotent u
  · obtain ⟨m, hm, h⟩ := hu
    have h' : IsNilpotent ((((v * u * v⁻¹) ^ m : Aˣ) : A) - 1) := by
      rwa [_root_.conj_pow, Units.val_mul, Units.val_mul, isNilpotent_conj_sub_one_iff]
    rw [monodromy_eq hm h', monodromy_eq hm h, _root_.conj_pow, Units.val_mul, Units.val_mul,
      log_conj, mul_smul_comm, smul_mul_assoc]
  · rw [monodromy_eq_zero hu, monodromy_eq_zero (mt (isQuasiUnipotent_conj_iff v).mp hu), mul_zero,
      zero_mul]

/-- **The tame relation scales the monodromy operator.** -/
theorem conj_monodromy_of_conj_eq_pow {u F : Aˣ} {q : ℕ} (h : F * u * F⁻¹ = u ^ q) :
    F * monodromy u * (F⁻¹ : Aˣ) = q • monodromy u := by
  rw [← monodromy_conj, h, monodromy_pow]

/-- **The part of finite order of a quasi-unipotent unit**: the product of `u` and the inverse of
the exponential of its monodromy operator. -/
noncomputable def finitePart (u : Aˣ) : Aˣ :=
  u * (nilpotentExpUnit (isNilpotent_monodromy u))⁻¹

/-- The definition of the part of finite order. -/
theorem finitePart_def (u : Aˣ) :
    finitePart u = u * (nilpotentExpUnit (isNilpotent_monodromy u))⁻¹ := by
  rw [finitePart]

/-- The decomposition of a unit. -/
@[simp]
theorem finitePart_mul_exp_monodromy (u : Aˣ) :
    finitePart u * nilpotentExpUnit (isNilpotent_monodromy u) = u := by
  rw [finitePart, _root_.inv_mul_cancel_right]

/-- A unit commutes with its monodromy operator. -/
theorem commute_monodromy (u : Aˣ) : Commute (u : A) (monodromy u) := by
  have h := monodromy_conj u u
  rw [_root_.mul_inv_cancel_right, Units.eq_mul_inv_iff_mul_eq] at h
  exact h.symm

/-- The part of finite order commutes with the monodromy operator. -/
theorem commute_finitePart_monodromy (u : Aˣ) :
    Commute (finitePart u : A) (monodromy u) := by
  have h : Commute (nilpotentExpUnit (isNilpotent_monodromy u) : A) (monodromy u) := by
    rw [coe_nilpotentExpUnit]
    obtain ⟨c, hc, he⟩ := exists_commute_mul_eq_exp_sub_one (isNilpotent_monodromy u)
    rw [← sub_add_cancel (exp (monodromy u)) 1, ← he]
    exact ((Commute.refl _).mul_left hc.symm).add_left (Commute.one_left _)
  exact (commute_monodromy u).mul_left h.units_inv_left

/-- The part of finite order has finite order. -/
theorem isOfFinOrder_finitePart {u : Aˣ} (hu : IsQuasiUnipotent u) :
    IsOfFinOrder (finitePart u) := by
  have hc := commute_nilpotentExpUnit (isNilpotent_monodromy u) (commute_monodromy u)
  obtain ⟨m, hm, h⟩ := hu
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, Nat.pos_of_ne_zero hm, ?_⟩
  rw [finitePart, hc.inv_right.mul_pow, inv_pow, _root_.mul_inv_eq_one]
  refine Units.ext ?_
  rw [nilpotentExpUnit_pow, coe_nilpotentExpUnit, monodromy_eq hm h, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm), exp_log h]

section Unique

variable {v : Aˣ} {x : A} (hv : IsOfFinOrder v) (hx : IsNilpotent x) (hc : Commute (v : A) x)

include hv hc

omit hv in
private theorem mul_nilpotentExpUnit_pow_orderOf :
    (v * nilpotentExpUnit hx) ^ orderOf v = nilpotentExpUnit hx ^ orderOf v := by
  rw [(commute_nilpotentExpUnit hx hc).mul_pow, pow_orderOf_eq_one, one_mul]

omit hv in
private theorem isNilpotent_mul_nilpotentExpUnit_pow_orderOf :
    IsNilpotent ((((v * nilpotentExpUnit hx) ^ orderOf v : Aˣ) : A) - 1) := by
  rw [mul_nilpotentExpUnit_pow_orderOf hx hc, nilpotentExpUnit_pow, coe_nilpotentExpUnit]
  exact isNilpotent_exp_sub_one (hx.smul _)

/-- The product of a unit of finite order and the exponential of a nilpotent element that commute is
quasi-unipotent. -/
theorem isQuasiUnipotent_mul_exp : IsQuasiUnipotent (v * nilpotentExpUnit hx) :=
  ⟨orderOf v, hv.orderOf_pos.ne', isNilpotent_mul_nilpotentExpUnit_pow_orderOf hx hc⟩

/-- **Uniqueness of the monodromy operator.** -/
@[simp]
theorem monodromy_mul_exp : monodromy (v * nilpotentExpUnit hx) = x := by
  rw [monodromy_eq hv.orderOf_pos.ne' (isNilpotent_mul_nilpotentExpUnit_pow_orderOf hx hc),
    mul_nilpotentExpUnit_pow_orderOf hx hc, nilpotentExpUnit_pow, coe_nilpotentExpUnit,
    log_exp (hx.smul _), ← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hv.orderOf_pos.ne')]

/-- **Uniqueness of the part of finite order.** -/
@[simp]
theorem finitePart_mul_exp : finitePart (v * nilpotentExpUnit hx) = v := by
  rw [finitePart]
  simp only [monodromy_mul_exp hv hx hc, _root_.mul_inv_cancel_right]

end Unique

private theorem conj_nilpotentExpUnit_eq_pow {F : Aˣ} {x : A} (hx : IsNilpotent x) {q : ℕ}
    (h : F * x * (F⁻¹ : Aˣ) = q • x) : F * nilpotentExpUnit hx * F⁻¹ = nilpotentExpUnit hx ^ q := by
  rw [nilpotentExpUnit_pow, conj_nilpotentExpUnit F hx (hx.smul q) h]

/-- The part of finite order satisfies the tame relation. -/
theorem conj_finitePart_of_conj_eq_pow {u F : Aˣ} {q : ℕ} (h : F * u * F⁻¹ = u ^ q) :
    F * finitePart u * F⁻¹ = finitePart u ^ q := by
  have hN := isNilpotent_monodromy u
  have hc := commute_nilpotentExpUnit hN (commute_monodromy u)
  rw [finitePart, hc.inv_right.mul_pow, inv_pow, ← h,
    ← conj_nilpotentExpUnit_eq_pow hN (conj_monodromy_of_conj_eq_pow h)]
  group

/-- If `v` satisfies the tame relation and `F * x * F⁻¹ = q • x`, where the nilpotent element `x`
commutes with `v`, then `v * exp x` satisfies the tame relation. -/
theorem conj_mul_exp_of_conj_eq_pow {v F : Aˣ} {x : A} (hx : IsNilpotent x)
    (hc : Commute (v : A) x) {q : ℕ} (h : F * v * F⁻¹ = v ^ q)
    (hF : F * x * (F⁻¹ : Aˣ) = q • x) :
    F * (v * nilpotentExpUnit hx) * F⁻¹ = (v * nilpotentExpUnit hx) ^ q := by
  rw [(commute_nilpotentExpUnit hx hc).mul_pow, ← conj_nilpotentExpUnit_eq_pow hx hF, ← h]
  group

end Units
