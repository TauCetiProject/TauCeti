/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# The monodromy operator of a quasi-unipotent unit

Let `A` be a ring that is an algebra over the rational numbers, for example the endomorphism
ring of a module over a `ℚ`-algebra. A unit `u` of `A` is quasi-unipotent if a power `u ^ m`
with `m ≠ 0` is unipotent. Its monodromy operator is the nilpotent element `N = m⁻¹ • log (u ^
m)`. It does not depend on `m`. The unit `u * exp (-N)` has finite order and commutes with `N`.
So `u` is the product of a unit of finite order and the exponential of a nilpotent element that
commute, and this decomposition is unique.

Now let `F` be a unit with the tame relation `F * u * F⁻¹ = u ^ q`. Then `F * N * F⁻¹ = q • N`,
and the part of finite order satisfies the tame relation also. This gives a bijection between
the pairs `(u, F)` with the tame relation and `u` quasi-unipotent, and the triples `(u₀, F, N)`
that consist of a pair with the tame relation, where `u₀` has finite order, and a nilpotent
element `N` with `F * N * F⁻¹ = q • N` that commutes with `u₀`. These triples are the
Weil–Deligne parameters of the tame group with values in `A`, in terms of the generators.

Over a field of characteristic zero, the part of finite order of an invertible matrix is its
semisimple part. The construction here needs no field and no Jordan decomposition.

## Main declarations

* `Units.IsQuasiUnipotent`: a nonzero power is unipotent.
* `Units.monodromy` and `Units.monodromy_eq`: the monodromy operator, for each exponent.
* `Units.finitePart`: the part of finite order.
* `Units.monodromy_mul_exp` and `Units.finitePart_mul_exp`: the decomposition is unique.
* `Units.conj_monodromy_of_conj_eq_pow`: the scaling of the monodromy operator.
* `Units.tamePairEquiv`: pairs with the tame relation and Weil–Deligne data.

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
@[expose]
def IsQuasiUnipotent (u : Aˣ) : Prop :=
  ∃ m : ℕ, m ≠ 0 ∧ IsNilpotent (((u ^ m : Aˣ) : A) - 1)

/-- A power of a unipotent unit is unipotent. -/
private theorem isNilpotent_pow_sub_one {w : Aˣ} (hw : IsNilpotent ((w : A) - 1)) (k : ℕ) :
    IsNilpotent (((w ^ k : Aˣ) : A) - 1) := by
  rw [Units.val_pow_eq_pow_val, ← mul_geom_sum]
  refine Commute.isNilpotent_mul_right (Commute.sum_right _ _ _ fun i _ ↦ ?_) hw
  exact ((Commute.refl (w : A)).sub_left (Commute.one_left _)).pow_right i

/-- A conjugate of a unipotent unit is unipotent. -/
private theorem isNilpotent_conj_sub_one {w : Aˣ} (hw : IsNilpotent ((w : A) - 1)) (v : Aˣ) :
    IsNilpotent (((v * w * v⁻¹ : Aˣ) : A) - 1) := by
  obtain ⟨k, hk⟩ := hw
  have e : ((v * w * v⁻¹ : Aˣ) : A) - 1 = v * ((w : A) - 1) * (v⁻¹ : Aˣ) := by
    simp [mul_sub, sub_mul, mul_assoc]
  exact ⟨k, by rw [e, v.conj_pow, hk, mul_zero, zero_mul]⟩

/-- A conjugate of a quasi-unipotent unit is quasi-unipotent. -/
theorem IsQuasiUnipotent.conj {u : Aˣ} (hu : IsQuasiUnipotent u) (v : Aˣ) :
    IsQuasiUnipotent (v * u * v⁻¹) := by
  obtain ⟨m, hm, h⟩ := hu
  exact ⟨m, hm, by rw [_root_.conj_pow]; exact isNilpotent_conj_sub_one h v⟩

variable [Algebra ℚ A]

open Classical in
/-- **The monodromy operator of a quasi-unipotent unit**: `m⁻¹ • log (u ^ m)` for an exponent `m ≠
0` such that `u ^ m` is unipotent. It is zero if `u` is not quasi-unipotent. -/
noncomputable def monodromy (u : Aˣ) : A :=
  if h : IsQuasiUnipotent u then (h.choose : ℚ)⁻¹ • log ((u ^ h.choose : Aˣ) : A) else 0

private theorem inv_smul_log_pow_mul {u : Aˣ} {m k : ℕ} (hk : k ≠ 0)
    (h : IsNilpotent (((u ^ m : Aˣ) : A) - 1)) :
    ((m * k : ℕ) : ℚ)⁻¹ • log ((u ^ (m * k) : Aˣ) : A) =
      (m : ℚ)⁻¹ • log ((u ^ m : Aˣ) : A) := by
  rw [pow_mul, ← zpow_natCast (u ^ m) k, log_zpow _ h, natCast_zsmul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul, mul_inv_rev,
    mul_right_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk), one_mul]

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

/-- The monodromy operator of a power. -/
theorem monodromy_pow {u : Aˣ} (hu : IsQuasiUnipotent u) (q : ℕ) :
    monodromy (u ^ q) = q • monodromy u := by
  obtain ⟨m, hm, h⟩ := hu
  have h' : IsNilpotent ((((u ^ q) ^ m : Aˣ) : A) - 1) := by
    rw [pow_right_comm]
    exact isNilpotent_pow_sub_one h q
  rw [monodromy_eq hm h', monodromy_eq hm h, pow_right_comm, ← zpow_natCast (u ^ m) q,
    log_zpow _ h, natCast_zsmul, smul_comm]

/-- The monodromy operator of a conjugate. -/
theorem monodromy_conj {u : Aˣ} (hu : IsQuasiUnipotent u) (v : Aˣ) :
    monodromy (v * u * v⁻¹) = v * monodromy u * (v⁻¹ : Aˣ) := by
  obtain ⟨m, hm, h⟩ := hu
  have h' : IsNilpotent ((((v * u * v⁻¹) ^ m : Aˣ) : A) - 1) := by
    rw [_root_.conj_pow]
    exact isNilpotent_conj_sub_one h v
  rw [monodromy_eq hm h', monodromy_eq hm h, _root_.conj_pow, Units.val_mul, Units.val_mul,
    log_conj, mul_smul_comm, smul_mul_assoc]

/-- **The tame relation scales the monodromy operator.** -/
theorem conj_monodromy_of_conj_eq_pow {u F : Aˣ} (hu : IsQuasiUnipotent u) {q : ℕ}
    (h : F * u * F⁻¹ = u ^ q) : F * monodromy u * (F⁻¹ : Aˣ) = q • monodromy u := by
  rw [← monodromy_conj hu, h, monodromy_pow hu]

/-- The exponential of a nilpotent element is compatible with conjugation. -/
private theorem conj_nilpotentExpUnit (v : Aˣ) {x y : A} (hx : IsNilpotent x) (hy : IsNilpotent y)
    (h : v * x * (v⁻¹ : Aˣ) = y) :
    v * nilpotentExpUnit hx * v⁻¹ = nilpotentExpUnit hy := by
  have hn := isNilpotent_conj_sub_one (w := nilpotentExpUnit hx)
    (by rw [coe_nilpotentExpUnit]; exact isNilpotent_exp_sub_one hx) v
  refine Units.ext ?_
  rw [← exp_log hn, Units.val_mul, Units.val_mul, log_conj, coe_nilpotentExpUnit, log_exp hx, h,
    coe_nilpotentExpUnit]

/-- The exponential of the monodromy operator and the unit have a common power. -/
private theorem nilpotentExpUnit_pow {x : A} (hx : IsNilpotent x) (m : ℕ) :
    ((nilpotentExpUnit hx ^ m : Aˣ) : A) = exp (m • x) := by
  have h : IsNilpotent ((nilpotentExpUnit hx : A) - 1) := by
    rw [coe_nilpotentExpUnit]
    exact isNilpotent_exp_sub_one hx
  rw [← zpow_natCast, ← exp_zsmul_log _ h, coe_nilpotentExpUnit, log_exp hx, natCast_zsmul]

/-- **The part of finite order of a quasi-unipotent unit**: the product of `u` and the inverse of
the exponential of its monodromy operator. -/
noncomputable def finitePart (u : Aˣ) : Aˣ :=
  u * (nilpotentExpUnit (isNilpotent_monodromy u))⁻¹

/-- The decomposition of a unit. -/
theorem finitePart_mul_exp_monodromy (u : Aˣ) :
    finitePart u * nilpotentExpUnit (isNilpotent_monodromy u) = u := by
  rw [finitePart, _root_.inv_mul_cancel_right]

private theorem commute_nilpotentExpUnit {u : Aˣ} {x : A} (hx : IsNilpotent x)
    (h : Commute (u : A) x) : Commute u (nilpotentExpUnit hx) := by
  have e := conj_nilpotentExpUnit u hx hx (by rw [h.eq, mul_assoc, Units.mul_inv, mul_one])
  rwa [_root_.mul_inv_eq_iff_eq_mul] at e

/-- A quasi-unipotent unit commutes with its monodromy operator. -/
theorem commute_monodromy {u : Aˣ} (hu : IsQuasiUnipotent u) : Commute (u : A) (monodromy u) := by
  have h := monodromy_conj hu u
  rw [_root_.mul_inv_cancel_right, Units.eq_mul_inv_iff_mul_eq] at h
  exact h.symm

/-- The part of finite order commutes with the monodromy operator. -/
theorem commute_finitePart_monodromy {u : Aˣ} (hu : IsQuasiUnipotent u) :
    Commute (finitePart u : A) (monodromy u) := by
  have h : Commute (nilpotentExpUnit (isNilpotent_monodromy u) : A) (monodromy u) := by
    rw [coe_nilpotentExpUnit]
    obtain ⟨c, hc, he⟩ := exists_commute_mul_eq_exp_sub_one (isNilpotent_monodromy u)
    rw [← sub_add_cancel (exp (monodromy u)) 1, ← he]
    exact ((Commute.refl _).mul_left hc.symm).add_left (Commute.one_left _)
  exact (commute_monodromy hu).mul_left h.units_inv_left

/-- The part of finite order has finite order. -/
theorem isOfFinOrder_finitePart {u : Aˣ} (hu : IsQuasiUnipotent u) :
    IsOfFinOrder (finitePart u) := by
  have hc := commute_nilpotentExpUnit (isNilpotent_monodromy u) (commute_monodromy hu)
  obtain ⟨m, hm, h⟩ := hu
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, Nat.pos_of_ne_zero hm, ?_⟩
  rw [finitePart, hc.inv_right.mul_pow, inv_pow, _root_.mul_inv_eq_one]
  refine Units.ext ?_
  rw [nilpotentExpUnit_pow, monodromy_eq hm h, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm), one_smul, exp_log h]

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
  rw [mul_nilpotentExpUnit_pow_orderOf hx hc, nilpotentExpUnit_pow]
  exact isNilpotent_exp_sub_one (hx.smul _)

/-- The product of a unit of finite order and the exponential of a nilpotent element that commute is
quasi-unipotent. -/
theorem isQuasiUnipotent_mul_exp : IsQuasiUnipotent (v * nilpotentExpUnit hx) :=
  ⟨orderOf v, hv.orderOf_pos.ne', isNilpotent_mul_nilpotentExpUnit_pow_orderOf hx hc⟩

/-- **Uniqueness of the monodromy operator.** -/
theorem monodromy_mul_exp : monodromy (v * nilpotentExpUnit hx) = x := by
  rw [monodromy_eq hv.orderOf_pos.ne' (isNilpotent_mul_nilpotentExpUnit_pow_orderOf hx hc),
    mul_nilpotentExpUnit_pow_orderOf hx hc, nilpotentExpUnit_pow, log_exp (hx.smul _),
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hv.orderOf_pos.ne'), one_smul]

/-- **Uniqueness of the part of finite order.** -/
theorem finitePart_mul_exp : finitePart (v * nilpotentExpUnit hx) = v := by
  rw [finitePart]
  simp only [monodromy_mul_exp hv hx hc, _root_.mul_inv_cancel_right]

end Unique

/-- The part of finite order satisfies the tame relation. -/
theorem conj_finitePart_of_conj_eq_pow {u F : Aˣ} (hu : IsQuasiUnipotent u) {q : ℕ}
    (h : F * u * F⁻¹ = u ^ q) : F * finitePart u * F⁻¹ = finitePart u ^ q := by
  have hN := isNilpotent_monodromy u
  have hc := commute_nilpotentExpUnit hN (commute_monodromy hu)
  have e : F * nilpotentExpUnit hN * F⁻¹ = nilpotentExpUnit hN ^ q := by
    rw [conj_nilpotentExpUnit F hN (hN.smul q) (conj_monodromy_of_conj_eq_pow hu h)]
    exact Units.ext (by rw [nilpotentExpUnit_pow, coe_nilpotentExpUnit])
  rw [finitePart, hc.inv_right.mul_pow, inv_pow, ← h, ← e]
  group

/-- **Weil–Deligne data of the tame group.** Pairs `(u, F)` of units with the tame relation
`F * u * F⁻¹ = u ^ q` and `u` quasi-unipotent correspond to triples `(u₀, F, N)`: a pair with the
tame relation such that `u₀` has finite order, and a nilpotent element `N` that commutes with `u₀`
and satisfies `F * N * F⁻¹ = q • N`. -/
noncomputable def tamePairEquiv (q : ℕ) :
    {z : Aˣ × Aˣ // z.2 * z.1 * z.2⁻¹ = z.1 ^ q ∧ IsQuasiUnipotent z.1} ≃
      {z : (Aˣ × Aˣ) × A // (z.1.2 * z.1.1 * z.1.2⁻¹ = z.1.1 ^ q ∧ IsOfFinOrder z.1.1) ∧
        IsNilpotent z.2 ∧ Commute (z.1.1 : A) z.2 ∧ z.1.2 * z.2 * (z.1.2⁻¹ : Aˣ) = q • z.2} where
  toFun z := ⟨((finitePart z.val.1, z.val.2), monodromy z.val.1),
    ⟨conj_finitePart_of_conj_eq_pow z.property.2 z.property.1,
      isOfFinOrder_finitePart z.property.2⟩,
    isNilpotent_monodromy _, commute_finitePart_monodromy z.property.2,
    conj_monodromy_of_conj_eq_pow z.property.2 z.property.1⟩
  invFun z := ⟨(z.val.1.1 * nilpotentExpUnit z.property.2.1, z.val.1.2), by
    obtain ⟨⟨⟨v, F⟩, x⟩, ⟨h, hv⟩, hx, hc, hF⟩ := z
    refine ⟨?_, isQuasiUnipotent_mul_exp hv hx hc⟩
    have e : F * nilpotentExpUnit hx * F⁻¹ = nilpotentExpUnit hx ^ q := by
      rw [conj_nilpotentExpUnit F hx (hx.smul q) hF]
      exact Units.ext (by rw [nilpotentExpUnit_pow, coe_nilpotentExpUnit])
    change F * (v * nilpotentExpUnit hx) * F⁻¹ = (v * nilpotentExpUnit hx) ^ q
    rw [(commute_nilpotentExpUnit hx hc).mul_pow, ← e, ← show F * v * F⁻¹ = v ^ q from h]
    group⟩
  left_inv z := Subtype.ext (Prod.ext (finitePart_mul_exp_monodromy _) rfl)
  right_inv z := by
    obtain ⟨⟨⟨v, F⟩, x⟩, ⟨h, hv⟩, hx, hc, hF⟩ := z
    exact Subtype.ext (Prod.ext (Prod.ext (finitePart_mul_exp hv hx hc) rfl)
      (monodromy_mul_exp hv hx hc))

end Units
