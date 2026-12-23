/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.RingTheory.Nilpotent.Log
import TauCeti.Algebra.Ring.Action.ConjAct
import TauCeti.Algebra.Module.Rat
import TauCeti.RingTheory.Nilpotent.GeomSum
import TauCeti.RingTheory.Nilpotent.Units

/-!
# The monodromy operator of a quasi-unipotent unit

Let `A` be a ring that is an algebra over the rational numbers, for example the endomorphism
ring of a module over a `ℚ`-algebra. A unit `u` of `A` is quasi-unipotent if a power `u ^ m`
with `m ≠ 0` is unipotent. Its monodromy operator is the nilpotent element `N = m⁻¹ • log (u ^
m)`. It does not depend on `m`. The unit `u * exp (-N)` has finite order and commutes with `N`.
So `u` is the product of a unit of finite order and the exponential of a nilpotent element that
commute, and this decomposition is unique.

Over a field of characteristic zero, the part of finite order of a quasi-unipotent invertible matrix
is its semisimple part. The construction here needs no field and no Jordan decomposition. If `u` is
not quasi-unipotent, then `N = 0` by definition and `Units.finOrderPart u = u`, which need not be
semisimple.

## Main declarations

* `Units.IsQuasiUnipotent`: a nonzero power is unipotent.
* `Units.isQuasiUnipotent_zpow_iff`, `Units.isQuasiUnipotent_nilpotentExpUnit` and
  `Units.isQuasiUnipotent_finOrderPart_iff`: quasi-unipotence of integer powers,
  nilpotent exponentials and the finite-order part.
* `Units.monodromy` and `Units.monodromy_eq_inv_smul_log_pow`: the exponent formula.
* `Units.monodromy_eq_log` and `Units.monodromy_eq_zero_of_isOfFinOrder`: the monodromy operator of
  a unipotent unit and of a unit of finite order.
* `Units.finOrderPart`: the part of finite order.
* `Units.finOrderPart_eq_one` and `Units.finOrderPart_eq_self_of_isOfFinOrder`: the finite-order
  part of a unipotent unit and of a unit of finite order.
* `Units.finOrderPart_of_not_isQuasiUnipotent`: the fallback for a unit that is not quasi-unipotent.
* `Units.monodromy_finOrderPart` and `Units.finOrderPart_finOrderPart`: the finite-order part
  has zero monodromy and is its own finite-order part.
* `Units.monodromy_mul_nilpotentExpUnit` and `Units.finOrderPart_mul_nilpotentExpUnit`:
  the decomposition is unique.
* `Units.monodromy_inv` and `Units.finOrderPart_inv`: the inverse of a unit.
* `Units.IsQuasiUnipotent.map`, `Units.monodromy_map` and `Units.finOrderPart_map`: the image of a
  quasi-unipotent unit under a ring homomorphism.
* `Units.conj_monodromy_of_conj_eq_pow` and `Units.conj_finOrderPart_of_conj_eq_pow`: the relation
  `F * u * F⁻¹ = u ^ q` scales the monodromy operator by `q` and holds for the part of finite order.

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

/-- A unipotent unit is quasi-unipotent. -/
theorem isQuasiUnipotent_of_isNilpotent_sub_one {u : Aˣ} (h : IsNilpotent ((u : A) - 1)) :
    IsQuasiUnipotent u :=
  ⟨1, one_ne_zero, by rwa [pow_one]⟩

/-- A unit of finite order is quasi-unipotent. -/
theorem _root_.IsOfFinOrder.isQuasiUnipotent {u : Aˣ} (hu : IsOfFinOrder u) :
    IsQuasiUnipotent u :=
  ⟨orderOf u, hu.orderOf_pos.ne', by simp [pow_orderOf_eq_one]⟩

/-- The unit `1` is quasi-unipotent. -/
@[simp]
theorem isQuasiUnipotent_one : IsQuasiUnipotent (1 : Aˣ) :=
  IsOfFinOrder.one.isQuasiUnipotent

/-- A nonzero power of a unit is quasi-unipotent if and only if the unit is quasi-unipotent. -/
@[simp]
theorem isQuasiUnipotent_pow_iff {u : Aˣ} {q : ℕ} (hq : q ≠ 0) :
    IsQuasiUnipotent (u ^ q) ↔ IsQuasiUnipotent u := by
  simp only [isQuasiUnipotent_iff]
  refine ⟨fun ⟨m, hm, h⟩ ↦ ⟨q * m, mul_ne_zero hq hm, by rwa [pow_mul]⟩,
    fun ⟨m, hm, h⟩ ↦ ⟨m, hm, ?_⟩⟩
  rw [pow_right_comm u q m]
  exact h.isNilpotent_pow_sub_one q

/-- The inverse of a unit is quasi-unipotent if and only if the unit is quasi-unipotent. -/
@[simp]
theorem isQuasiUnipotent_inv_iff {u : Aˣ} : IsQuasiUnipotent u⁻¹ ↔ IsQuasiUnipotent u := by
  simp only [isQuasiUnipotent_iff, _root_.inv_pow, isNilpotent_inv_sub_one_iff]

/-- A nonzero integer power is quasi-unipotent if and only if the unit is quasi-unipotent. -/
@[simp]
theorem isQuasiUnipotent_zpow_iff {u : Aˣ} {n : ℤ} (hn : n ≠ 0) :
    IsQuasiUnipotent (u ^ n) ↔ IsQuasiUnipotent u := by
  cases n with
  | ofNat m =>
    have hm : m ≠ 0 := fun h ↦ hn (h ▸ rfl)
    simpa [Int.ofNat_eq_natCast] using isQuasiUnipotent_pow_iff (u := u) hm
  | negSucc m => simp [zpow_negSucc]

/-- A ring homomorphism maps a quasi-unipotent unit to a quasi-unipotent unit. -/
theorem IsQuasiUnipotent.map {B : Type*} [Ring B] {u : Aˣ} (hu : IsQuasiUnipotent u)
    (f : A →+* B) : IsQuasiUnipotent (Units.map (f : A →* B) u) := by
  obtain ⟨m, hm, h⟩ := hu
  exact ⟨m, hm, by simpa using h.map f⟩

/-- An injective ring map reflects quasi-unipotence. -/
theorem isQuasiUnipotent_map_iff_of_injective {B : Type*} [Ring B] {f : A →+* B}
    (hf : Function.Injective f) {u : Aˣ} :
    IsQuasiUnipotent (Units.map (f : A →* B) u) ↔ IsQuasiUnipotent u := by
  refine ⟨?_, fun h ↦ h.map f⟩
  rintro ⟨m, hm, h⟩
  refine ⟨m, hm, (IsNilpotent.map_iff hf).mp ?_⟩
  simpa using h

/-- A conjugate of a unit is quasi-unipotent if and only if the unit is quasi-unipotent. -/
@[simp]
theorem isQuasiUnipotent_conj_iff {u : Aˣ} (v : Aˣ) :
    IsQuasiUnipotent (v * u * v⁻¹) ↔ IsQuasiUnipotent u := by
  rw [← map_conjRingEquiv, isQuasiUnipotent_map_iff_of_injective (conjRingEquiv v).injective]

section UnipotentProduct

variable [Module ℚ A]

variable {v : Aˣ} {x : A} (hv : IsOfFinOrder v) (hx : IsNilpotent x) (hc : Commute (v : A) x)

include hv hc

omit hv in
private theorem mul_nilpotentExpUnit_pow_orderOf :
    (v * nilpotentExpUnit hx) ^ orderOf v = nilpotentExpUnit hx ^ orderOf v := by
  rw [(hc.nilpotentExpUnit_right hx).mul_pow, pow_orderOf_eq_one, one_mul]

omit hv in
private theorem isNilpotent_mul_nilpotentExpUnit_pow_orderOf :
    IsNilpotent ((((v * nilpotentExpUnit hx) ^ orderOf v : Aˣ) : A) - 1) := by
  rw [mul_nilpotentExpUnit_pow_orderOf hx hc, nilpotentExpUnit_pow, coe_nilpotentExpUnit]
  exact isNilpotent_exp_sub_one (hx.smul _)

/-- The product of a unit of finite order and the exponential of a nilpotent element that commute is
quasi-unipotent. -/
@[simp]
theorem isQuasiUnipotent_mul_nilpotentExpUnit : IsQuasiUnipotent (v * nilpotentExpUnit hx) :=
  ⟨orderOf v, hv.orderOf_pos.ne', isNilpotent_mul_nilpotentExpUnit_pow_orderOf hx hc⟩

end UnipotentProduct

/-- A nilpotent exponential is quasi-unipotent. -/
@[simp]
theorem isQuasiUnipotent_nilpotentExpUnit [Module ℚ A] {x : A} (hx : IsNilpotent x) :
    IsQuasiUnipotent (nilpotentExpUnit hx) := by
  rw [← one_mul (nilpotentExpUnit hx)]
  exact isQuasiUnipotent_mul_nilpotentExpUnit IsOfFinOrder.one hx (Commute.one_left x)

variable [Algebra ℚ A]

open Classical in
/-- **The monodromy operator of a quasi-unipotent unit**: `m⁻¹ • log (u ^ m)` for an exponent `m ≠
0` such that `u ^ m` is unipotent. It is zero if `u` is not quasi-unipotent. -/
noncomputable def monodromy (u : Aˣ) : A :=
  if h : IsQuasiUnipotent u then (h.choose : ℚ)⁻¹ • log ((u ^ h.choose : Aˣ) : A) else 0

/-- The monodromy operator of a unit that is not quasi-unipotent is zero by definition. -/
@[simp]
theorem monodromy_of_not_isQuasiUnipotent {u : Aˣ} (hu : ¬ IsQuasiUnipotent u) :
    monodromy u = 0 := by
  rw [monodromy, dite_eq_right hu]

/-- **The monodromy operator does not depend on the exponent.** -/
theorem monodromy_eq_inv_smul_log_pow {u : Aˣ} {m : ℕ}
    (hm : m ≠ 0) (h : IsNilpotent (((u ^ m : Aˣ) : A) - 1)) :
    monodromy u = (m : ℚ)⁻¹ • log ((u ^ m : Aˣ) : A) := by
  have hu : IsQuasiUnipotent u := ⟨m, hm, h⟩
  rw [monodromy, dite_eq_left hu, ← inv_smul_log_pow_mul hm hu.choose_spec.2,
    ← inv_smul_log_pow_mul hu.choose_spec.1 h, mul_comm hu.choose m]

/-- The monodromy operator of a unipotent unit is its logarithm. -/
theorem monodromy_eq_log {u : Aˣ} (h : IsNilpotent ((u : A) - 1)) : monodromy u = log (u : A) := by
  rw [monodromy_eq_inv_smul_log_pow one_ne_zero (by rwa [pow_one]), pow_one, Nat.cast_one,
    inv_one, _root_.one_smul]

/-- The monodromy operator of a unit of finite order is zero. -/
theorem monodromy_eq_zero_of_isOfFinOrder {u : Aˣ} (hu : IsOfFinOrder u) : monodromy u = 0 := by
  rw [monodromy_eq_inv_smul_log_pow hu.orderOf_pos.ne' (by simp [pow_orderOf_eq_one]),
    pow_orderOf_eq_one]
  simp

/-- The monodromy operator of the unit `1` is zero. -/
@[simp]
theorem monodromy_one : monodromy (1 : Aˣ) = 0 :=
  monodromy_eq_zero_of_isOfFinOrder IsOfFinOrder.one

/-- The monodromy operator is nilpotent. -/
@[simp]
theorem isNilpotent_monodromy (u : Aˣ) : IsNilpotent (monodromy u) := by
  rw [monodromy]
  split_ifs with h
  · exact (isNilpotent_log h.choose_spec.2).smul _
  · exact IsNilpotent.zero

/-- The monodromy operator of a power. -/
@[simp]
theorem monodromy_pow (u : Aˣ) (q : ℕ) : monodromy (u ^ q) = q • monodromy u := by
  by_cases hu : IsQuasiUnipotent u
  · obtain ⟨m, hm, h⟩ := hu
    have hq : IsNilpotent ((((u ^ q) ^ m : Aˣ) : A) - 1) := by
      rw [pow_right_comm u q m]
      exact h.isNilpotent_pow_sub_one q
    rw [monodromy_eq_inv_smul_log_pow hm hq, monodromy_eq_inv_smul_log_pow hm h,
      pow_right_comm u q m, log_pow _ h, smul_comm ((m : ℚ)⁻¹) q]
  rcases eq_or_ne q 0 with rfl | hq
  · rw [pow_zero, monodromy_one, zero_smul]
  · rw [monodromy_of_not_isQuasiUnipotent hu,
      monodromy_of_not_isQuasiUnipotent (mt (isQuasiUnipotent_pow_iff hq).mp hu),
      smul_zero]

/-- If `u ^ m` is unipotent, then `m` times the monodromy operator is its logarithm. -/
theorem nsmul_monodromy {u : Aˣ} {m : ℕ} (h : IsNilpotent (((u ^ m : Aˣ) : A) - 1)) :
    m • monodromy u = log ((u ^ m : Aˣ) : A) := by
  rw [← monodromy_pow, monodromy_eq_log h]
/-- The monodromy operator of the inverse of a unit. -/
@[simp]
theorem monodromy_inv (u : Aˣ) : monodromy u⁻¹ = -monodromy u := by
  by_cases hu : IsQuasiUnipotent u
  · obtain ⟨m, hm, h⟩ := hu
    have h' : IsNilpotent (((u⁻¹ ^ m : Aˣ) : A) - 1) := by
      rwa [_root_.inv_pow, isNilpotent_inv_sub_one_iff]
    rw [monodromy_eq_inv_smul_log_pow hm h', monodromy_eq_inv_smul_log_pow hm h,
      _root_.inv_pow, log_inv (u ^ m) h, smul_neg]
  · rw [monodromy_of_not_isQuasiUnipotent hu,
      monodromy_of_not_isQuasiUnipotent (mt isQuasiUnipotent_inv_iff.mp hu), neg_zero]

/-- The monodromy operator of a quasi-unipotent unit is compatible with ring homomorphisms. -/
theorem monodromy_map {B : Type*} [Ring B] [Algebra ℚ B] {u : Aˣ} (hu : IsQuasiUnipotent u)
    (f : A →+* B) : monodromy (Units.map (f : A →* B) u) = f (monodromy u) := by
  obtain ⟨m, hm, h⟩ := hu
  have e : ((Units.map (f : A →* B) u ^ m : Bˣ) : B) = f (u ^ m : Aˣ) := by simp
  have h' : IsNilpotent (((Units.map (f : A →* B) u ^ m : Bˣ) : B) - 1) := by
    rw [e, ← map_one f, ← map_sub]
    exact h.map f
  rw [monodromy_eq_inv_smul_log_pow hm h', monodromy_eq_inv_smul_log_pow hm h, e,
    ← map_log h f, map_rat_smul]

/-- Monodromy commutes with injective ring maps, including outside the quasi-unipotent locus. -/
theorem monodromy_map_of_injective {B : Type*} [Ring B] [Algebra ℚ B] {f : A →+* B}
    (hf : Function.Injective f) (u : Aˣ) :
    monodromy (Units.map (f : A →* B) u) = f (monodromy u) := by
  by_cases hu : IsQuasiUnipotent u
  · exact monodromy_map hu f
  rw [monodromy_of_not_isQuasiUnipotent (mt (isQuasiUnipotent_map_iff_of_injective hf).mp hu),
    monodromy_of_not_isQuasiUnipotent hu, map_zero]

/-- The monodromy operator of a conjugate. -/
@[simp]
theorem monodromy_conj (u v : Aˣ) :
    monodromy (v * u * v⁻¹) = v * monodromy u * (v⁻¹ : Aˣ) := by
  rw [← map_conjRingEquiv, monodromy_map_of_injective (conjRingEquiv v).injective]
  simp [conjRingEquiv_apply]

/-- **The part of finite order of a quasi-unipotent unit**: the product of `u` and the inverse of
the exponential of its monodromy operator. If `u` is not quasi-unipotent, this is `u`. -/
noncomputable def finOrderPart (u : Aˣ) : Aˣ :=
  u * (nilpotentExpUnit (isNilpotent_monodromy u))⁻¹

/-- The definition of the part of finite order. -/
theorem finOrderPart_def (u : Aˣ) :
    finOrderPart u = u * (nilpotentExpUnit (isNilpotent_monodromy u))⁻¹ := by
  rw [finOrderPart]

/-- The decomposition of a unit. -/
@[simp]
theorem finOrderPart_mul_nilpotentExpUnit_monodromy (u : Aˣ) :
    finOrderPart u * nilpotentExpUnit (isNilpotent_monodromy u) = u := by
  rw [finOrderPart, _root_.inv_mul_cancel_right]

/-- A unit commutes with its monodromy operator. -/
theorem commute_monodromy (u : Aˣ) : Commute (u : A) (monodromy u) := by
  have h := monodromy_conj u u
  rw [_root_.mul_inv_cancel_right, Units.eq_mul_inv_iff_mul_eq] at h
  exact h.symm

/-- The part of finite order commutes with the monodromy operator. -/
theorem commute_finOrderPart_monodromy (u : Aˣ) :
    Commute (finOrderPart u : A) (monodromy u) := by
  have h : Commute (nilpotentExpUnit (isNilpotent_monodromy u) : A) (monodromy u) := by
    rw [coe_nilpotentExpUnit]
    exact (Commute.refl (monodromy u)).nilpotentExp_right.symm
  rw [finOrderPart_def, Units.val_mul]
  exact (commute_monodromy u).mul_left h.units_inv_left

/-- The part of finite order of a unipotent unit is `1`. -/
theorem finOrderPart_eq_one {u : Aˣ} (h : IsNilpotent ((u : A) - 1)) : finOrderPart u = 1 := by
  rw [finOrderPart, _root_.mul_inv_eq_one]
  simp only [monodromy_eq_log h, nilpotentExpUnit_log u h]

/-- The part of finite order of a power. -/
@[simp]
theorem finOrderPart_pow (u : Aˣ) (q : ℕ) : finOrderPart (u ^ q) = finOrderPart u ^ q := by
  have hN := isNilpotent_monodromy u
  have hc := (commute_monodromy u).nilpotentExpUnit_right hN
  have hq : nilpotentExpUnit (isNilpotent_monodromy (u ^ q)) = nilpotentExpUnit hN ^ q := by
    simp only [nilpotentExpUnit_pow, monodromy_pow]
  rw [finOrderPart, finOrderPart, hq, hc.inv_right.mul_pow, inv_pow]

/-- The part of finite order of a quasi-unipotent unit has finite order. -/
theorem isOfFinOrder_finOrderPart {u : Aˣ} (hu : IsQuasiUnipotent u) :
    IsOfFinOrder (finOrderPart u) := by
  obtain ⟨m, hm, h⟩ := hu
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, Nat.pos_of_ne_zero hm, ?_⟩
  rw [← finOrderPart_pow, finOrderPart_eq_one h]
/-- A unit is equal to its part of finite order if its monodromy operator is zero. -/
theorem finOrderPart_eq_self_of_monodromy_eq_zero {u : Aˣ} (hu : monodromy u = 0) :
    finOrderPart u = u := by
  have h : nilpotentExpUnit (isNilpotent_monodromy u) = 1 := by
    simp only [hu, nilpotentExpUnit_zero]
  rw [finOrderPart, h, inv_one, mul_one]

/-- A unit of finite order is equal to its part of finite order. -/
theorem finOrderPart_eq_self_of_isOfFinOrder {u : Aˣ} (hu : IsOfFinOrder u) : finOrderPart u = u :=
  finOrderPart_eq_self_of_monodromy_eq_zero (monodromy_eq_zero_of_isOfFinOrder hu)

/-- The part of finite order of a unit that is not quasi-unipotent is the unit. -/
@[simp]
theorem finOrderPart_of_not_isQuasiUnipotent {u : Aˣ} (hu : ¬ IsQuasiUnipotent u) :
    finOrderPart u = u :=
  finOrderPart_eq_self_of_monodromy_eq_zero (monodromy_of_not_isQuasiUnipotent hu)

/-- The finite-order part is quasi-unipotent if and only if the unit is quasi-unipotent. -/
@[simp]
theorem isQuasiUnipotent_finOrderPart_iff (u : Aˣ) :
    IsQuasiUnipotent (finOrderPart u) ↔ IsQuasiUnipotent u := by
  by_cases hu : IsQuasiUnipotent u
  · simp [hu, (isOfFinOrder_finOrderPart hu).isQuasiUnipotent]
  · rw [finOrderPart_of_not_isQuasiUnipotent hu]

/-- The monodromy operator of the part of finite order is zero. -/
@[simp]
theorem monodromy_finOrderPart (u : Aˣ) : monodromy (finOrderPart u) = 0 := by
  by_cases hu : IsQuasiUnipotent u
  · exact monodromy_eq_zero_of_isOfFinOrder (isOfFinOrder_finOrderPart hu)
  · rw [finOrderPart_of_not_isQuasiUnipotent hu, monodromy_of_not_isQuasiUnipotent hu]

/-- The part of finite order is equal to its own part of finite order. -/
@[simp]
theorem finOrderPart_finOrderPart (u : Aˣ) : finOrderPart (finOrderPart u) = finOrderPart u :=
  finOrderPart_eq_self_of_monodromy_eq_zero (monodromy_finOrderPart u)

/-- The part of finite order of the unit `1` is `1`. -/
@[simp]
theorem finOrderPart_one : finOrderPart (1 : Aˣ) = 1 :=
  finOrderPart_eq_self_of_isOfFinOrder IsOfFinOrder.one

section Unique

variable {v : Aˣ} {x : A} (hv : IsOfFinOrder v) (hx : IsNilpotent x) (hc : Commute (v : A) x)

include hv hc

/-- **Uniqueness of the monodromy operator.** -/
@[simp]
theorem monodromy_mul_nilpotentExpUnit : monodromy (v * nilpotentExpUnit hx) = x := by
  rw [monodromy_eq_inv_smul_log_pow hv.orderOf_pos.ne'
    (isNilpotent_mul_nilpotentExpUnit_pow_orderOf hx hc),
    mul_nilpotentExpUnit_pow_orderOf hx hc, nilpotentExpUnit_pow]
  rw [coe_nilpotentExpUnit, log_exp (hx.smul _), inv_natCast_smul_nsmul hv.orderOf_pos.ne']

/-- **Uniqueness of the part of finite order.** -/
@[simp]
theorem finOrderPart_mul_nilpotentExpUnit : finOrderPart (v * nilpotentExpUnit hx) = v := by
  rw [finOrderPart]
  simp only [monodromy_mul_nilpotentExpUnit hv hx hc, _root_.mul_inv_cancel_right]

end Unique

/-- The part of finite order of the inverse of a unit. -/
@[simp]
theorem finOrderPart_inv (u : Aˣ) : finOrderPart u⁻¹ = (finOrderPart u)⁻¹ := by
  have hN := isNilpotent_monodromy u
  have hc := (commute_monodromy u).nilpotentExpUnit_right hN
  have h : nilpotentExpUnit (isNilpotent_monodromy u⁻¹) = (nilpotentExpUnit hN)⁻¹ := by
    simpa only [monodromy_inv] using nilpotentExpUnit_neg hN
  rw [finOrderPart, finOrderPart, h, _root_.mul_inv_rev]
  exact hc.inv_left.inv_right.inv_right.eq

/-- The monodromy of a nilpotent exponential recovers its exponent. -/
@[simp]
theorem monodromy_nilpotentExpUnit {x : A} (hx : IsNilpotent x) :
    monodromy (nilpotentExpUnit hx) = x := by
  simpa only [one_mul] using monodromy_mul_nilpotentExpUnit
    (v := (1 : Aˣ)) (by simp) hx (by simp)

/-- The finite-order part of a nilpotent exponential is trivial. -/
@[simp]
theorem finOrderPart_nilpotentExpUnit {x : A} (hx : IsNilpotent x) :
    finOrderPart (nilpotentExpUnit hx) = 1 := by
  simpa only [one_mul] using finOrderPart_mul_nilpotentExpUnit
    (v := (1 : Aˣ)) (by simp) hx (by simp)

/-- Integer powers scale the monodromy by the exponent. -/
@[simp]
theorem monodromy_zpow (u : Aˣ) (n : ℤ) : monodromy (u ^ n) = n • monodromy u := by
  cases n with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, monodromy_inv, monodromy_pow, Int.negSucc_eq]
    simp [add_smul]

/-- Taking the finite-order part commutes with integer powers. -/
@[simp]
theorem finOrderPart_zpow (u : Aˣ) (n : ℤ) : finOrderPart (u ^ n) = finOrderPart u ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc]

/-- A ring homomorphism that preserves monodromy also preserves the finite-order part. -/
theorem finOrderPart_map_of_monodromy_map {B : Type*} [Ring B] [Algebra ℚ B] (u : Aˣ)
    (f : A →+* B) (hm : monodromy (Units.map (f : A →* B) u) = f (monodromy u)) :
    finOrderPart (Units.map (f : A →* B) u) = Units.map (f : A →* B) (finOrderPart u) := by
  have hN := isNilpotent_monodromy u
  have h : nilpotentExpUnit (isNilpotent_monodromy (Units.map (f : A →* B) u)) =
      Units.map (f : A →* B) (nilpotentExpUnit hN) := by
    rw [RingHom.map_nilpotentExpUnit]
    apply Units.ext
    rw [coe_nilpotentExpUnit, coe_nilpotentExpUnit, hm]
  rw [finOrderPart, finOrderPart, h, map_mul, map_inv]

/-- The part of finite order of a quasi-unipotent unit is compatible with ring homomorphisms. -/
theorem finOrderPart_map {B : Type*} [Ring B] [Algebra ℚ B] {u : Aˣ} (hu : IsQuasiUnipotent u)
    (f : A →+* B) :
    finOrderPart (Units.map (f : A →* B) u) = Units.map (f : A →* B) (finOrderPart u) :=
  finOrderPart_map_of_monodromy_map u f (monodromy_map hu f)

/-- The finite-order part commutes with injective ring maps. -/
theorem finOrderPart_map_of_injective {B : Type*} [Ring B] [Algebra ℚ B] {f : A →+* B}
    (hf : Function.Injective f) (u : Aˣ) :
    finOrderPart (Units.map (f : A →* B) u) = Units.map (f : A →* B) (finOrderPart u) :=
  finOrderPart_map_of_monodromy_map u f (monodromy_map_of_injective hf u)
/-- The part of finite order of a conjugate. -/
@[simp]
theorem finOrderPart_conj (u v : Aˣ) : finOrderPart (v * u * v⁻¹) = v * finOrderPart u * v⁻¹ := by
  rw [← map_conjRingEquiv, finOrderPart_map_of_injective (conjRingEquiv v).injective,
    map_conjRingEquiv]

/-- **The tame relation scales the monodromy operator.** -/
theorem conj_monodromy_of_conj_eq_pow {u F : Aˣ} {q : ℕ} (h : F * u * F⁻¹ = u ^ q) :
    F * monodromy u * (F⁻¹ : Aˣ) = q • monodromy u := by
  rw [← monodromy_conj, h, monodromy_pow]

/-- The part of finite order satisfies the tame relation. -/
theorem conj_finOrderPart_of_conj_eq_pow {u F : Aˣ} {q : ℕ} (h : F * u * F⁻¹ = u ^ q) :
    F * finOrderPart u * F⁻¹ = finOrderPart u ^ q := by
  rw [← finOrderPart_conj, h, finOrderPart_pow]

end Units
