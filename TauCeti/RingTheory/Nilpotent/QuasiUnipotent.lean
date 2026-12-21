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

Now let `F` be a unit with the tame relation `F * u * F⁻¹ = u ^ q`. Then `F * N * F⁻¹ = q • N`,
and the part of finite order satisfies the tame relation also. The bijection with Weil–Deligne data
that follows is in `TauCeti/RepresentationTheory/WeilDeligne/Tame.lean`.

Over a field of characteristic zero, the part of finite order of a quasi-unipotent invertible matrix
is its semisimple part. The construction here needs no field and no Jordan decomposition. If `u` is
not quasi-unipotent, then `N = 0` by definition and `Units.finitePart u = u`, which need not be
semisimple.

## Main declarations

* `Units.IsQuasiUnipotent`: a nonzero power is unipotent.
* `Units.monodromy` and `Units.monodromy_eq_inv_smul_log_pow`: the exponent formula.
* `Units.monodromy_eq_log` and `Units.monodromy_eq_zero_of_isOfFinOrder`: the monodromy operator of
  a unipotent unit and of a unit of finite order.
* `Units.finitePart`: the part of finite order.
* `Units.finitePart_eq_one` and `Units.finitePart_eq_self_of_isOfFinOrder`: the part of finite order
  of a unipotent unit and of a unit of finite order.
* `Units.finitePart_of_not_isQuasiUnipotent`: the fallback for a unit that is not quasi-unipotent.
* `Units.monodromy_finitePart` and `Units.finitePart_finitePart`: the part of finite order has the
  monodromy operator zero, and it is equal to its own part of finite order.
* `Units.monodromy_mul_nilpotentExpUnit` and `Units.finitePart_mul_nilpotentExpUnit`:
  the decomposition is unique.
* `Units.monodromy_inv` and `Units.finitePart_inv`: the inverse of a unit.
* `Units.IsQuasiUnipotent.map`, `Units.monodromy_map` and `Units.finitePart_map`: the image of a
  quasi-unipotent unit under a ring homomorphism.
* `Units.conj_monodromy_of_conj_eq_pow`: the scaling of the monodromy operator.
* `TauCeti.conj_mul_nilpotentExpUnit_of_conj_eq_pow`: conjugation acts by a power on a product
  of a unit and a commuting exponential under the corresponding hypotheses on the factors.
* `Units.conj_finitePart_of_conj_eq_pow`: the tame relation for the part of finite order.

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
  rw [(commute_nilpotentExpUnit hx hc).mul_pow, pow_orderOf_eq_one, one_mul]

omit hv in
private theorem isNilpotent_mul_nilpotentExpUnit_pow_orderOf :
    IsNilpotent ((((v * nilpotentExpUnit hx) ^ orderOf v : Aˣ) : A) - 1) := by
  rw [mul_nilpotentExpUnit_pow_orderOf hx hc, nilpotentExpUnit_pow, coe_nilpotentExpUnit]
  exact isNilpotent_exp_sub_one (hx.smul _)

/-- The product of a unit of finite order and the exponential of a nilpotent element that commute is
quasi-unipotent. -/
theorem isQuasiUnipotent_mul_nilpotentExpUnit : IsQuasiUnipotent (v * nilpotentExpUnit hx) :=
  ⟨orderOf v, hv.orderOf_pos.ne', isNilpotent_mul_nilpotentExpUnit_pow_orderOf hx hc⟩

end UnipotentProduct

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

/-- **The tame relation scales the monodromy operator.** -/
theorem conj_monodromy_of_conj_eq_pow {u F : Aˣ} {q : ℕ} (h : F * u * F⁻¹ = u ^ q) :
    F * monodromy u * (F⁻¹ : Aˣ) = q • monodromy u := by
  rw [← monodromy_conj, h, monodromy_pow]

/-- **The part of finite order of a quasi-unipotent unit**: the product of `u` and the inverse of
the exponential of its monodromy operator. If `u` is not quasi-unipotent, this is `u`. -/
noncomputable def finitePart (u : Aˣ) : Aˣ :=
  u * (nilpotentExpUnit (isNilpotent_monodromy u))⁻¹

/-- The definition of the part of finite order. -/
theorem finitePart_def (u : Aˣ) :
    finitePart u = u * (nilpotentExpUnit (isNilpotent_monodromy u))⁻¹ := by
  rw [finitePart]

/-- The decomposition of a unit. -/
@[simp]
theorem finitePart_mul_nilpotentExpUnit_monodromy (u : Aˣ) :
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
    exact (Commute.refl (monodromy u)).nilpotentExp_right.symm
  exact (commute_monodromy u).mul_left h.units_inv_left

/-- The part of finite order of a unipotent unit is `1`. -/
theorem finitePart_eq_one {u : Aˣ} (h : IsNilpotent ((u : A) - 1)) : finitePart u = 1 := by
  rw [finitePart, _root_.mul_inv_eq_one]
  simp only [monodromy_eq_log h, nilpotentExpUnit_log u h]

/-- The part of finite order of a power. -/
@[simp]
theorem finitePart_pow (u : Aˣ) (q : ℕ) : finitePart (u ^ q) = finitePart u ^ q := by
  have hN := isNilpotent_monodromy u
  have hc := commute_nilpotentExpUnit hN (commute_monodromy u)
  have hq : nilpotentExpUnit (isNilpotent_monodromy (u ^ q)) = nilpotentExpUnit hN ^ q := by
    simp only [nilpotentExpUnit_pow, monodromy_pow]
  rw [finitePart, finitePart, hq, hc.inv_right.mul_pow, inv_pow]

/-- The part of finite order has finite order. -/
theorem isOfFinOrder_finitePart {u : Aˣ} (hu : IsQuasiUnipotent u) :
    IsOfFinOrder (finitePart u) := by
  obtain ⟨m, hm, h⟩ := hu
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, Nat.pos_of_ne_zero hm, ?_⟩
  rw [← finitePart_pow, finitePart_eq_one h]
/-- A unit is equal to its part of finite order if its monodromy operator is zero. -/
theorem finitePart_eq_self_of_monodromy_eq_zero {u : Aˣ} (hu : monodromy u = 0) :
    finitePart u = u := by
  have h : nilpotentExpUnit (isNilpotent_monodromy u) = 1 := by
    simp only [hu, nilpotentExpUnit_zero]
  rw [finitePart, h, inv_one, mul_one]

/-- A unit of finite order is equal to its part of finite order. -/
theorem finitePart_eq_self_of_isOfFinOrder {u : Aˣ} (hu : IsOfFinOrder u) : finitePart u = u :=
  finitePart_eq_self_of_monodromy_eq_zero (monodromy_eq_zero_of_isOfFinOrder hu)

/-- The part of finite order of a unit that is not quasi-unipotent is the unit. -/
@[simp]
theorem finitePart_of_not_isQuasiUnipotent {u : Aˣ} (hu : ¬ IsQuasiUnipotent u) :
    finitePart u = u :=
  finitePart_eq_self_of_monodromy_eq_zero (monodromy_of_not_isQuasiUnipotent hu)

/-- The monodromy operator of the part of finite order is zero. -/
@[simp]
theorem monodromy_finitePart (u : Aˣ) : monodromy (finitePart u) = 0 := by
  by_cases hu : IsQuasiUnipotent u
  · exact monodromy_eq_zero_of_isOfFinOrder (isOfFinOrder_finitePart hu)
  · rw [finitePart_of_not_isQuasiUnipotent hu, monodromy_of_not_isQuasiUnipotent hu]

/-- The part of finite order is equal to its own part of finite order. -/
@[simp]
theorem finitePart_finitePart (u : Aˣ) : finitePart (finitePart u) = finitePart u :=
  finitePart_eq_self_of_monodromy_eq_zero (monodromy_finitePart u)

/-- The part of finite order of the unit `1` is `1`. -/
@[simp]
theorem finitePart_one : finitePart (1 : Aˣ) = 1 :=
  finitePart_eq_self_of_isOfFinOrder IsOfFinOrder.one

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
theorem finitePart_mul_nilpotentExpUnit : finitePart (v * nilpotentExpUnit hx) = v := by
  rw [finitePart]
  simp only [monodromy_mul_nilpotentExpUnit hv hx hc, _root_.mul_inv_cancel_right]

end Unique

/-- The part of finite order of the inverse of a unit. -/
@[simp]
theorem finitePart_inv (u : Aˣ) : finitePart u⁻¹ = (finitePart u)⁻¹ := by
  have hN := isNilpotent_monodromy u
  have hc := commute_nilpotentExpUnit hN (commute_monodromy u)
  have h : nilpotentExpUnit (isNilpotent_monodromy u⁻¹) = (nilpotentExpUnit hN)⁻¹ := by
    simpa only [monodromy_inv] using nilpotentExpUnit_neg hN
  rw [finitePart, finitePart, h, _root_.mul_inv_rev]
  exact hc.inv_left.inv_right.inv_right.eq

/-- The monodromy of a nilpotent exponential recovers its exponent. -/
@[simp]
theorem monodromy_nilpotentExpUnit {x : A} (hx : IsNilpotent x) :
    monodromy (nilpotentExpUnit hx) = x := by
  simpa only [one_mul] using monodromy_mul_nilpotentExpUnit
    (v := (1 : Aˣ)) (by simp) hx (by simp)

/-- The finite part of a nilpotent exponential is trivial. -/
@[simp]
theorem finitePart_nilpotentExpUnit {x : A} (hx : IsNilpotent x) :
    finitePart (nilpotentExpUnit hx) = 1 := by
  simpa only [one_mul] using finitePart_mul_nilpotentExpUnit
    (v := (1 : Aˣ)) (by simp) hx (by simp)

/-- Integer powers scale the monodromy by the exponent. -/
@[simp]
theorem monodromy_zpow (u : Aˣ) (n : ℤ) : monodromy (u ^ n) = n • monodromy u := by
  cases n with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, monodromy_inv, monodromy_pow, Int.negSucc_eq]
    simp [add_smul]

/-- Taking the finite part commutes with integer powers. -/
@[simp]
theorem finitePart_zpow (u : Aˣ) (n : ℤ) : finitePart (u ^ n) = finitePart u ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc]

/-- Compatibility of monodromy with a ring homomorphism implies compatibility of the finite part. -/
theorem finitePart_map_of_monodromy_map {B : Type*} [Ring B] [Algebra ℚ B] (u : Aˣ)
    (f : A →+* B) (hm : monodromy (Units.map (f : A →* B) u) = f (monodromy u)) :
    finitePart (Units.map (f : A →* B) u) = Units.map (f : A →* B) (finitePart u) := by
  have hN := isNilpotent_monodromy u
  have h : nilpotentExpUnit (isNilpotent_monodromy (Units.map (f : A →* B) u)) =
      Units.map (f : A →* B) (nilpotentExpUnit hN) := by
    rw [RingHom.map_nilpotentExpUnit]
    apply Units.ext
    rw [coe_nilpotentExpUnit, coe_nilpotentExpUnit, hm]
  rw [finitePart, finitePart, h, map_mul, map_inv]

/-- The part of finite order of a quasi-unipotent unit is compatible with ring homomorphisms. -/
theorem finitePart_map {B : Type*} [Ring B] [Algebra ℚ B] {u : Aˣ} (hu : IsQuasiUnipotent u)
    (f : A →+* B) :
    finitePart (Units.map (f : A →* B) u) = Units.map (f : A →* B) (finitePart u) :=
  finitePart_map_of_monodromy_map u f (monodromy_map hu f)

/-- The finite part commutes with injective ring maps. -/
theorem finitePart_map_of_injective {B : Type*} [Ring B] [Algebra ℚ B] {f : A →+* B}
    (hf : Function.Injective f) (u : Aˣ) :
    finitePart (Units.map (f : A →* B) u) = Units.map (f : A →* B) (finitePart u) :=
  finitePart_map_of_monodromy_map u f (monodromy_map_of_injective hf u)
/-- The part of finite order of a conjugate. -/
@[simp]
theorem finitePart_conj (u v : Aˣ) : finitePart (v * u * v⁻¹) = v * finitePart u * v⁻¹ := by
  rw [← map_conjRingEquiv, finitePart_map_of_injective (conjRingEquiv v).injective,
    map_conjRingEquiv]

/-- The part of finite order satisfies the tame relation. -/
theorem conj_finitePart_of_conj_eq_pow {u F : Aˣ} {q : ℕ} (h : F * u * F⁻¹ = u ^ q) :
    F * finitePart u * F⁻¹ = finitePart u ^ q := by
  rw [← finitePart_conj, h, finitePart_pow]

end Units

namespace TauCeti

variable {A : Type*} [Ring A] [Module ℚ A]

/-- If conjugation raises `v` to its `q`-th power and scales a commuting nilpotent `x` by
`q`, then it raises `v * exp x` to its `q`-th power as well. -/
theorem conj_mul_nilpotentExpUnit_of_conj_eq_pow {v F : Aˣ} {x : A}
    (hx : IsNilpotent x)
    (hc : Commute (v : A) x) {q : ℕ} (h : F * v * F⁻¹ = v ^ q)
    (hF : F * x * (F⁻¹ : Aˣ) = q • x) :
    F * (v * nilpotentExpUnit hx) * F⁻¹ = (v * nilpotentExpUnit hx) ^ q := by
  rw [(commute_nilpotentExpUnit hx hc).mul_pow, ← F.conj_nilpotentExpUnit_eq_pow hx hF, ← h]
  exact _root_.conj_mul.symm

end TauCeti
