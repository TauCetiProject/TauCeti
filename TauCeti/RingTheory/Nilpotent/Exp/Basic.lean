/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Associative
public import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.RingTheory.Nilpotent.Pi

/-!
# Nilpotent exponentials and their integral forms

Let `A` be an associative `ℚ`-algebra and `x : A` a nilpotent element. Mathlib's
`IsNilpotent.exp x` is the finite sum `∑ i, xⁱ / i!`. It commutes with passage to the opposite
ring, and exponentiating left or right multiplication by `x` gives multiplication by `exp x`.

This file also rewrites that sum in terms of the
divided powers `x⁽ⁱ⁾ = xⁱ / i!` of `TauCeti/RingTheory/DividedPowers/Associative.lean`, so that

```text
exp (t • x) = ∑ i, tⁱ • x⁽ⁱ⁾
```

holds for any monoid acting additively by central scalars. When `t` is an integer it has *integer*
coefficients. Consequently `exp (t • x)` lies in any additive subgroup containing the divided powers
of `x`, and it preserves any additive subgroup of a
module that the divided powers of `x` preserve. The map `t ↦ exp (t • x)` is a homomorphism from
the additive monoid of a commutative scalar semiring to `Aˣ`; for a ring of scalars this is the
one-parameter group, and its integer values lie in such an additive subgroup.

This is the shape of a **root subgroup map** `x_α : 𝔾ₐ → G` of a Chevalley--Demazure group scheme:
the divided powers of Chevalley root vectors are among the generators of the Kostant `ℤ`-form, so
the exponentials above preserve an integral lattice. The application to the Kostant form is in
`TauCeti/Algebra/Lie/UniversalEnveloping/Kostant/Exponential.lean`.

## Main results

* `IsNilpotent.exp_prodMk` computes the exponential of a nilpotent pair componentwise.

* `IsNilpotent.exp_eq_zero_of_not_isNilpotent`: a non-nilpotent element has exponential `0`.
* `IsNilpotent.isUnit_exp_iff`: the exponential is a unit exactly at the nilpotent elements.
* `IsNilpotent.unop_exp_op`: the exponential commutes with passage to the opposite ring.
* `IsNilpotent.exp_mulLeft_apply`, `IsNilpotent.exp_mulRight_apply`: exponentiating multiplication
  by a nilpotent element gives multiplication by its exponential.
* `TauCeti.nilpotencyClass_le_of_pow_eq_zero`: a vanishing power bounds the nilpotency class.
* `TauCeti.pow_sum_smul_pow_succ_eq_zero`: a power killing `x` kills every linear combination of
  positive powers of `x`.
* `IsNilpotent.pow_exp_sub_one_eq_zero`: if `x ^ n = 0`, then `(exp x - 1) ^ n = 0`.
* `IsNilpotent.exp_eq_one_add_of_sq_eq_zero`: if `x ^ 2 = 0`, then `exp x = 1 + x`.
* `IsNilpotent.exists_commute_mul_eq_exp_sub_one`: `exp x - 1` is `x` times a commuting unit.
* `IsNilpotent.exp_add_smul`: the addition formula `exp ((r + s) • x) = exp (r • x) * exp (s • x)`.
* `TauCeti.exp_smul_eq_sum_smul_dividedPower`: the rescaled expansion `exp (r • x) = ∑ rⁱ • x⁽ⁱ⁾`.
* `TauCeti.exp_zsmul_eq_sum_zsmul_dividedPower`: the same expansion with integer coefficients.
* `TauCeti.exp_zsmul_mem`: `exp (t • x)` lies in an additive subgroup holding the divided powers
  of `x`.
* `TauCeti.exp_zsmul_smul_mem`: `exp (t • x)` preserves an additive subgroup that the divided
  powers of `x` preserve.
* `TauCeti.nilpotentExpUnit`: the exponential of a nilpotent element as a unit, with its powers
  (`IsNilpotent.nilpotentExpUnit_pow`) and its conjugates (`Units.conj_nilpotentExpUnit`).
* `TauCeti.expSMulHom`: the homomorphism from the additive monoid of a commutative scalar semiring
  to the units, `t ↦ exp (t • x)`; the one-parameter group when the scalars form a ring.
* `IsNilpotent.exp_natCast_smul` gives the exponential of a natural multiple as a power in
  the ambient ring.
* `TauCeti.expZSMulAddAut`: the induced action by additive automorphisms on an additive subgroup
  preserved by the divided powers of `x`.
* `Commute.nilpotentExp_right`: commutation is preserved by taking the finite exponential on the
  right.
* `SemiconjBy.nilpotentExp_right`, `SemiconjBy.nilpotentExp_smul_right`: if `a * x = y * a`, then
  `a * exp x = exp y * a`, and the case `y = c • x` for the exponentials of multiples of `x`.
* `Units.conj_mul_nilpotentExpUnit_of_conj_eq_pow`: conjugation acts by a power on a product
  of a unit and a commuting exponential under the corresponding hypotheses on the factors.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §26.
* R. W. Carter, *Simple Groups of Lie Type*, §4.
-/

public section

namespace IsNilpotent

open Finset

variable {A : Type*} [Ring A] [Module ℚ A]

/-- The exponential of a non-nilpotent element is the junk value `0`. -/
theorem exp_eq_zero_of_not_isNilpotent {x : A} (hx : ¬ IsNilpotent x) : exp x = 0 := by
  rw [exp, Nat.eq_zero_of_not_pos (mt isNilpotent_of_pos_nilpotencyClass hx), range_zero,
    sum_empty]

/-- The exponential is a unit exactly at the nilpotent elements, since its value elsewhere is the
junk value `0`. -/
@[simp]
theorem isUnit_exp_iff {x : A} : IsUnit (exp x) ↔ IsNilpotent x := by
  refine ⟨fun h ↦ by_contra fun hx ↦ hx ?_, isUnit_exp⟩
  rw [exp_eq_zero_of_not_isNilpotent hx, isUnit_zero_iff] at h
  have := subsingleton_of_zero_eq_one h
  exact Subsingleton.elim x 0 ▸ .zero

/-- Taking the exponential in the opposite ring and reading it back in the original ring gives the
original exponential. Both sides take the junk value `0` at a non-nilpotent element. -/
@[simp]
theorem unop_exp_op {x : A} : MulOpposite.unop (exp (MulOpposite.op x)) = exp x := by
  by_cases hx : IsNilpotent x
  · obtain ⟨k, hk⟩ := hx
    have hk_op : MulOpposite.op x ^ k = 0 := by
      rw [← MulOpposite.op_pow, hk, MulOpposite.op_zero]
    rw [exp_eq_sum hk, exp_eq_sum hk_op]
    simp
  · have hx_op : ¬ IsNilpotent (MulOpposite.op x) := by simpa only [isNilpotent_op] using hx
    rw [exp_eq_zero_of_not_isNilpotent hx_op, exp_eq_zero_of_not_isNilpotent hx,
      MulOpposite.unop_zero]

variable {R : Type*} [Semiring R] [Module R A]

variable [SMulCommClass R A A] in
/-- The exponential of left multiplication is left multiplication by the exponential. -/
@[simp]
theorem exp_mulLeft_apply {x : A} (hx : IsNilpotent x) (a : A) :
    exp (LinearMap.mulLeft R x) a = exp x * a := by
  obtain ⟨k, hk⟩ := hx
  have hk_left : LinearMap.mulLeft R x ^ k = 0 := by
    simp [LinearMap.pow_mulLeft, hk]
  simp [exp_eq_sum hk_left, exp_eq_sum hk, sum_mul, smul_mul_assoc]

variable [IsScalarTower R A A] in
/-- The exponential of right multiplication is right multiplication by the exponential. -/
@[simp]
theorem exp_mulRight_apply {x : A} (hx : IsNilpotent x) (a : A) :
    exp (LinearMap.mulRight R x) a = a * exp x := by
  obtain ⟨k, hk⟩ := hx
  have hk_right : LinearMap.mulRight R x ^ k = 0 := by
    simp [LinearMap.pow_mulRight, hk]
  simp [exp_eq_sum hk_right, exp_eq_sum hk, mul_sum, mul_smul_comm]

/-- The finite exponential of a pair of nilpotent elements is computed componentwise. -/
theorem exp_prodMk {B : Type*} [Ring B] [Module ℚ B] {a : A} {b : B}
    (ha : IsNilpotent a) (hb : IsNilpotent b) :
    exp (a, b) = (exp a, exp b) := by
  have h : IsNilpotent (a, b) := Prod.isNilpotent_iff.2 ⟨ha, hb⟩
  exact Prod.ext (map_exp h (RingHom.fst A B)) (map_exp h (RingHom.snd A B))

end IsNilpotent

namespace TauCeti

open Finset IsNilpotent

variable {R : Type*} [Zero R] [Pow R ℕ]

/-- Any vanishing power gives an upper bound for the nilpotency class. -/
theorem nilpotencyClass_le_of_pow_eq_zero {x : R} {n : ℕ} (h : x ^ n = 0) :
    nilpotencyClass x ≤ n := by
  rw [nilpotencyClass]
  exact Nat.sInf_le h

/-- Every power that kills `x` also kills a linear combination of positive powers of `x`: such a
combination is `x` times an element commuting with `x`. -/
theorem pow_sum_smul_pow_succ_eq_zero {S A : Type*} [Semiring S] [Semiring A] [Module S A]
    [IsScalarTower S A A] [SMulCommClass S A A] {x : A} {n : ℕ} (hx : x ^ n = 0)
    (s : Finset ℕ) (c : ℕ → S) : (∑ i ∈ s, c i • x ^ (i + 1)) ^ n = 0 := by
  have hmul : ∑ i ∈ s, c i • x ^ (i + 1) = x * ∑ i ∈ s, c i • x ^ i := by
    simp only [mul_sum, mul_smul_comm, ← pow_succ']
  have hcomm : Commute x (∑ i ∈ s, c i • x ^ i) :=
    Commute.sum_right _ _ _ fun i _ => ((Commute.refl x).pow_right i).smul_right (c i)
  rw [hmul, hcomm.mul_pow, hx, zero_mul]

end TauCeti

namespace IsNilpotent

open Finset

variable {A : Type*} [Ring A] [Module ℚ A]

/-- The exponential preserves nilpotency bounds: if `a ^ n = 0`, then `(exp a - 1) ^ n = 0`. -/
theorem pow_exp_sub_one_eq_zero {a : A} {n : ℕ} (ha : a ^ n = 0) : (exp a - 1) ^ n = 0 := by
  rw [exp_eq_sum (pow_eq_zero_of_le n.le_succ ha), sum_range_succ']
  simpa using TauCeti.pow_sum_smul_pow_succ_eq_zero ha (range n) fun i => ((i + 1).factorial : ℚ)⁻¹

/-- An element of square zero has exponential `1 + a`. -/
theorem exp_eq_one_add_of_sq_eq_zero {a : A} (ha : a ^ 2 = 0) : exp a = 1 + a := by
  simp [exp_eq_sum ha, sum_range_succ]

/-- For nilpotent `a`, the difference `exp a - 1` is `a` times a commuting unit.
Thus the exponential preserves not just vanishing powers but the kernels and images of powers
when applied to endomorphisms. -/
theorem exists_commute_mul_eq_exp_sub_one {a : A} (ha : IsNilpotent a) :
    ∃ u : Aˣ, Commute a (u : A) ∧ a * u = exp a - 1 := by
  obtain ⟨n, hn⟩ := ha
  let q : A := ∑ i ∈ range (n + 1), ((i + 1).factorial : ℚ)⁻¹ • a ^ i
  have hq : Commute a q :=
    Commute.sum_right _ _ _ fun i _ => ((Commute.refl a).pow_right i).smul_right _
  have hnil : IsNilpotent (q - 1) := by
    have heq : q - 1 = ∑ i ∈ range n, ((i + 2).factorial : ℚ)⁻¹ • a ^ (i + 1) := by
      simp [q, sum_range_succ']
    rw [heq]
    exact ⟨n, TauCeti.pow_sum_smul_pow_succ_eq_zero hn _ _⟩
  obtain ⟨u, hu⟩ := hnil.isUnit_add_one
  have huq : (u : A) = q := by simpa using hu
  refine ⟨u, huq.symm ▸ hq, ?_⟩
  rw [huq, exp_eq_sum (pow_eq_zero_of_le (by omega : n ≤ n + 2) hn), sum_range_succ']
  simp [q, mul_sum, mul_smul_comm, ← pow_succ']

end IsNilpotent

namespace TauCeti

open IsNilpotent

variable {A : Type*} [Ring A] [Module ℚ A]

/-- **The addition formula** for the exponentials of the scalar multiples of a nilpotent element. -/
theorem _root_.IsNilpotent.exp_add_smul {R : Type*} [CommSemiring R] [Algebra R A] {x : A}
    (hx : IsNilpotent x) (r s : R) : exp ((r + s) • x) = exp (r • x) * exp (s • x) := by
  rw [add_smul, exp_add_of_commute (((Commute.refl x).smul_left r).smul_right s) (hx.smul r)
    (hx.smul s)]

/-! ## The homomorphism from scalars to units -/

/-- The unit `exp x` attached to a nilpotent element `x`, with inverse `exp (-x)`.

For a Chevalley root vector this is the root subgroup element `x_α (1)`. -/
noncomputable def nilpotentExpUnit {x : A} (hx : IsNilpotent x) : Aˣ where
  val := exp x
  inv := exp (-x)
  val_inv := exp_mul_exp_neg_self hx
  inv_val := exp_neg_mul_exp_self hx

/-- Coercing `nilpotentExpUnit hx` to `A` yields `exp x`. -/
@[simp]
theorem coe_nilpotentExpUnit {x : A} (hx : IsNilpotent x) :
    ((nilpotentExpUnit hx : Aˣ) : A) = exp x :=
  -- The parentheses opt out of the exported-theorem exposure check, so that `nilpotentExpUnit`
  -- can stay sealed and this `@[simp]` lemma remain its public characterization.
  (rfl)

/-- Coercing the inverse of `nilpotentExpUnit hx` to `A` yields `exp (-x)`. -/
@[simp]
theorem coe_inv_nilpotentExpUnit {x : A} (hx : IsNilpotent x) :
    (((nilpotentExpUnit hx)⁻¹ : Aˣ) : A) = exp (-x) :=
  (rfl)

/-- The homomorphism `t ↦ exp (t • x)` from the additive monoid of a commutative scalar semiring
to the units, attached to a nilpotent element `x`. For scalars forming a ring this is the
one-parameter group of units.

The scalars can in particular be `ℤ`, giving the integral points of a root subgroup map. -/
noncomputable def expSMulHom (R : Type*) [CommSemiring R] [Algebra R A]
    {x : A} (hx : IsNilpotent x) : Multiplicative R →* Aˣ where
  toFun t := nilpotentExpUnit (hx.smul (Multiplicative.toAdd t))
  map_one' := by
    apply Units.ext
    simp
  map_mul' t u := by
    apply Units.ext
    simpa only [coe_nilpotentExpUnit, Units.val_mul, toAdd_mul] using hx.exp_add_smul _ _

/-- Applying the scalar-to-unit homomorphism gives the unit exponential of the scalar multiple. -/
-- See note [hom simp lemma priority].
@[simp low]
theorem expSMulHom_apply (R : Type*) [CommSemiring R] [Algebra R A]
    {x : A} (hx : IsNilpotent x) (t : Multiplicative R) :
    expSMulHom R hx t = nilpotentExpUnit (hx.smul (Multiplicative.toAdd t)) :=
  (rfl)

/-- The scalar-to-unit homomorphism at parameter one is the original nilpotent exponential unit. -/
@[simp]
theorem expSMulHom_ofAdd_one (R : Type*) [CommSemiring R] [Algebra R A]
    {x : A} (hx : IsNilpotent x) :
    expSMulHom R hx (Multiplicative.ofAdd 1) = nilpotentExpUnit hx := by
  apply Units.ext
  simp [expSMulHom_apply]

/-- The underlying value of the scalar-to-unit homomorphism is the finite exponential. -/
theorem coe_expSMulHom (R : Type*) [CommSemiring R] [Algebra R A]
    {x : A} (hx : IsNilpotent x) (t : Multiplicative R) :
    (expSMulHom R hx t : A) = exp (Multiplicative.toAdd t • x) :=
  (rfl)

/-- A ring homomorphism compatible with a change of scalars preserves the exponential curve. -/
theorem map_expSMulHom (R : Type*) [CommSemiring R] [Algebra R A]
    {S B : Type*} [CommSemiring S] [Ring B] [Module ℚ B] [Algebra S B]
    {x : A} (hx : IsNilpotent x) (f : A →+* B) (σ : R →+* S)
    (hf : ∀ r a, f (r • a) = σ r • f a) (t : Multiplicative R) :
    Units.map f.toMonoidHom (expSMulHom R hx t) =
      expSMulHom S (hx.map f) (Multiplicative.ofAdd (σ (Multiplicative.toAdd t))) := by
  apply Units.ext
  simp only [Units.coe_map, coe_expSMulHom, toAdd_ofAdd]
  exact (map_exp (hx.smul _) f).trans (congrArg exp (hf _ _))

/-- Natural-number parameters give powers of the value at one. -/
theorem expSMulHom_ofAdd_natCast (R : Type*) [CommSemiring R] [Algebra R A]
    {x : A} (hx : IsNilpotent x) (m : ℕ) :
    expSMulHom R hx (Multiplicative.ofAdd (m : R)) =
      nilpotentExpUnit hx ^ m := by
  simpa only [← ofAdd_nsmul, nsmul_eq_mul, mul_one, expSMulHom_ofAdd_one] using
    (expSMulHom R hx).map_pow (Multiplicative.ofAdd 1) m

/-- The exponential unit of zero is the identity. -/
@[simp]
theorem _root_.IsNilpotent.nilpotentExpUnit_zero (hx : IsNilpotent (0 : A)) :
    nilpotentExpUnit hx = 1 :=
  Units.ext (by rw [coe_nilpotentExpUnit, exp_zero, Units.val_one])

/-- The exponential unit of a negative nilpotent element is the inverse exponential unit. -/
@[simp]
theorem _root_.IsNilpotent.nilpotentExpUnit_neg {x : A} (hx : IsNilpotent x) :
    nilpotentExpUnit hx.neg = (nilpotentExpUnit hx)⁻¹ :=
  Units.ext (by rw [coe_nilpotentExpUnit, coe_inv_nilpotentExpUnit])

/-- Ring homomorphisms preserve exponential units of nilpotent elements. -/
@[simp]
theorem _root_.RingHom.map_nilpotentExpUnit {B : Type*} [Ring B] [Module ℚ B]
    (f : A →+* B) {x : A} (hx : IsNilpotent x) :
    Units.map (f : A →* B) (nilpotentExpUnit hx) = nilpotentExpUnit (hx.map f) := by
  apply Units.ext
  rw [Units.coe_map, coe_nilpotentExpUnit, coe_nilpotentExpUnit]
  exact map_exp hx f

/-- A power of the unit `exp x` is the unit `exp (m • x)`. -/
theorem _root_.IsNilpotent.nilpotentExpUnit_pow {x : A} (hx : IsNilpotent x) (m : ℕ) :
    nilpotentExpUnit hx ^ m = nilpotentExpUnit (hx.smul m) := by
  simp only [← expSMulHom_ofAdd_natCast ℕ hx m, expSMulHom_apply,
    toAdd_ofAdd, Nat.cast_id]

/-- The unit `exp x` is compatible with conjugation by a unit. -/
theorem _root_.Units.conj_nilpotentExpUnit (v : Aˣ) {x y : A} (hx : IsNilpotent x)
    (hy : IsNilpotent y) (h : v * x * (v⁻¹ : Aˣ) = y) :
    v * nilpotentExpUnit hx * v⁻¹ = nilpotentExpUnit hy := by
  subst h
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_nilpotentExpUnit, coe_nilpotentExpUnit]
  simpa only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] using
    (exp_smul (ConjAct.toConjAct v) hx).symm

/-- If conjugation by a unit multiplies `x` by a natural number `q`, then it sends the unit `exp x`
to its `q`-th power. -/
theorem _root_.Units.conj_nilpotentExpUnit_eq_pow (v : Aˣ) {x : A} (hx : IsNilpotent x) {q : ℕ}
    (h : v * x * (v⁻¹ : Aˣ) = q • x) :
    v * nilpotentExpUnit hx * v⁻¹ = nilpotentExpUnit hx ^ q := by
  rw [nilpotentExpUnit_pow, v.conj_nilpotentExpUnit hx (hx.smul q) h]

/-- The exponential of a natural multiple of a nilpotent element is the corresponding
power of its exponential. -/
theorem _root_.IsNilpotent.exp_natCast_smul (R : Type*) [CommSemiring R] [Algebra R A]
    {x : A} (hx : IsNilpotent x) (n : ℕ) : exp ((n : R) • x) = exp x ^ n := by
  simpa only [coe_expSMulHom, toAdd_ofAdd, Units.val_pow_eq_pow_val, coe_nilpotentExpUnit] using
    congrArg Units.val (expSMulHom_ofAdd_natCast R hx n)

end TauCeti

namespace TauCeti

open Finset IsNilpotent

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-! ## The divided-power expansion -/

/-- The exponential of a scalar multiple of a nilpotent element, expanded in divided powers.

The scalars act additively and commute with multiplication in `A`. The divided powers themselves
do not depend on the scalar: rescaling `x` only rescales the coefficients. -/
theorem exp_smul_eq_sum_smul_dividedPower {M : Type*} [Monoid M] [DistribMulAction M A]
    [IsScalarTower M A A] [SMulCommClass M A A]
    {x : A} {k : ℕ} (hk : x ^ k = 0) (r : M) :
    exp (r • x) = ∑ i ∈ range k, r ^ i • Associative.dividedPower i x := by
  have hk' : (r • x) ^ k = 0 := by rw [smul_pow, hk, smul_zero]
  rw [exp_eq_sum hk']
  exact sum_congr rfl fun i _ => by
    rw [smul_pow, Associative.dividedPower_def, smul_comm]

/-- The exponential of an integer multiple of a nilpotent element has integer coefficients on the
divided powers. This is the integrality that lets a root subgroup map be defined over `ℤ`. -/
theorem exp_zsmul_eq_sum_zsmul_dividedPower {x : A} {k : ℕ} (hk : x ^ k = 0) (t : ℤ) :
    exp (t • x) = ∑ i ∈ range k, t ^ i • Associative.dividedPower i x :=
  exp_smul_eq_sum_smul_dividedPower hk t

/-- The exponential of a nonzero integer multiple of a non-nilpotent element is `0` by
convention. -/
theorem exp_zsmul_eq_zero_of_not_isNilpotent {x : A} (hx : ¬ IsNilpotent x) {t : ℤ} (ht : t ≠ 0) :
    exp (t • x) = 0 := by
  have hnil : ¬ IsNilpotent (t • x) := fun h => hx <| by
    simpa [← Int.cast_smul_eq_zsmul ℚ, smul_smul, ht] using h.smul ((t : ℚ)⁻¹)
  exact exp_eq_zero_of_not_isNilpotent hnil

/-- An additive subgroup containing every divided power of an element contains every integral
exponential of it. For a nilpotent element this is the integrality of root subgroup maps; for a
non-nilpotent one the exponential is `0` by convention for `t ≠ 0` and `1` for `t = 0`. -/
theorem exp_zsmul_mem {x : A} {S : Type*} [SetLike S A]
    [AddSubgroupClass S A] {T : S} (hT : ∀ i, Associative.dividedPower i x ∈ T) (t : ℤ) :
    exp (t • x) ∈ T := by
  by_cases hx : IsNilpotent x
  · obtain ⟨k, hk⟩ := hx
    rw [exp_zsmul_eq_sum_zsmul_dividedPower hk]
    exact sum_mem fun i _ => zsmul_mem (hT i) _
  · obtain rfl | ht := eq_or_ne t 0
    · simpa [Associative.dividedPower_zero] using hT 0
    · rw [exp_zsmul_eq_zero_of_not_isNilpotent hx ht]
      simp

section Modules

variable {V : Type*} [AddCommGroup V] [Module A V]

/-- An additive subgroup of a module that is stable under the action of every divided power of an
element is stable under the action of every integral exponential of it. For a non-nilpotent
element the exponential is `0` by convention for `t ≠ 0` and `1` for `t = 0`.

For the divided powers of a Chevalley root vector this says that a root subgroup element preserves
an admissible lattice. -/
theorem exp_zsmul_smul_mem {x : A} {S : Type*} [SetLike S V]
    [AddSubgroupClass S V] {M : S}
    (hM : ∀ n, ∀ v ∈ M, Associative.dividedPower n x • v ∈ M) (t : ℤ)
    {v : V} (hv : v ∈ M) : exp (t • x) • v ∈ M := by
  by_cases hx : IsNilpotent x
  · obtain ⟨k, hk⟩ := hx
    rw [exp_zsmul_eq_sum_zsmul_dividedPower hk, Finset.sum_smul]
    exact sum_mem fun n _ => by
      rw [← Int.cast_smul_eq_zsmul A, smul_assoc, Int.cast_smul_eq_zsmul]
      exact zsmul_mem (hM n v hv) _
  · obtain rfl | ht := eq_or_ne t 0
    · simpa using hv
    · rw [exp_zsmul_eq_zero_of_not_isNilpotent hx ht]
      simp

end Modules

/-! ## The action on an invariant additive subgroup -/

variable {V : Type*} [AddCommGroup V] [Module A V]

/-- The additive automorphism induced on a subgroup preserved by every divided power of a
nilpotent element.

The inverse is the action of the inverse unit, equivalently the exponential with the negated
integer parameter. The preservation hypothesis is deliberately stated only for the divided powers
of `x`; `exp_zsmul_smul_mem` supplies preservation by every integral exponential. -/
private noncomputable def expZSMulAddEquiv {x : A} (hx : IsNilpotent x)
    {S : Type*} [SetLike S V] [AddSubgroupClass S V] (M : S)
    (hM : ∀ n, ∀ v ∈ M, Associative.dividedPower n x • v ∈ M)
    (t : Multiplicative ℤ) : M ≃+ M where
  toFun v := ⟨(expSMulHom ℤ hx t : Aˣ) • (v : V), by
    simpa only [Units.smul_def, coe_expSMulHom] using
      exp_zsmul_smul_mem hM (Multiplicative.toAdd t) v.property⟩
  invFun v := ⟨(expSMulHom ℤ hx t)⁻¹ • (v : V), by
    simpa only [← map_inv, Units.smul_def, coe_expSMulHom] using
      exp_zsmul_smul_mem hM (Multiplicative.toAdd t⁻¹) v.property⟩
  left_inv v := by
    apply Subtype.ext
    simp
  right_inv v := by
    apply Subtype.ext
    simp
  map_add' v w := by
    apply Subtype.ext
    exact smul_add _ _ _

private theorem coe_expZSMulAddEquiv {x : A} (hx : IsNilpotent x)
    {S : Type*} [SetLike S V] [AddSubgroupClass S V] (M : S)
    (hM : ∀ n, ∀ v ∈ M, Associative.dividedPower n x • v ∈ M)
    (t : Multiplicative ℤ) (v : M) :
    (expZSMulAddEquiv hx M hM t v : V) = (expSMulHom ℤ hx t : Aˣ) • (v : V) :=
  rfl

/-- Integral exponentials act on a divided-power-stable additive subgroup by additive
automorphisms. This is the restriction of `expSMulHom ℤ hx` from units of the ambient algebra to
automorphisms of the invariant subgroup. -/
noncomputable def expZSMulAddAut {x : A} (hx : IsNilpotent x)
    {S : Type*} [SetLike S V] [AddSubgroupClass S V] (M : S)
    (hM : ∀ n, ∀ v ∈ M, Associative.dividedPower n x • v ∈ M) :
    Multiplicative ℤ →* Multiplicative (AddAut M) where
  toFun t := Multiplicative.ofAdd (expZSMulAddEquiv hx M hM t)
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext v : 1
    apply Subtype.ext
    exact (coe_expZSMulAddEquiv hx M hM 1 v).trans (by simp)
  map_mul' t u := by
    apply Multiplicative.toAdd.injective
    ext v : 1
    apply Subtype.ext
    exact (coe_expZSMulAddEquiv hx M hM (t * u) v).trans (by
      simp [coe_expZSMulAddEquiv, mul_smul])

/-- The action of `expZSMulAddAut` on the invariant subgroup is the ambient nilpotent
exponential. -/
@[simp]
theorem coe_expZSMulAddAut {x : A} (hx : IsNilpotent x)
    {S : Type*} [SetLike S V] [AddSubgroupClass S V] (M : S)
    (hM : ∀ n, ∀ v ∈ M, Associative.dividedPower n x • v ∈ M)
    (t : Multiplicative ℤ) (v : M) :
    ((Multiplicative.toAdd (expZSMulAddAut hx M hM t) v : M) : V) =
      exp ((Multiplicative.toAdd t : ℤ) • x) • (v : V) := by
  simp only [expZSMulAddAut, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, coe_expZSMulAddEquiv,
    Units.smul_def, coe_expSMulHom]

end TauCeti

/-- Commutation is preserved by taking the finite exponential on the right. -/
theorem Commute.nilpotentExp_right {A : Type*} [Ring A] [Module ℚ A] {a b : A}
    (h : Commute a b) : Commute a (IsNilpotent.exp b) := by
  rw [IsNilpotent.exp]
  exact Commute.sum_right _ _ _ fun i _ ↦ (h.pow_right i).smul_right _

/-- If `a * x = y * a` for nilpotent elements `x` and `y`, then `a * exp x = exp y * a`. -/
theorem SemiconjBy.nilpotentExp_right {A : Type*} [Ring A] [Module ℚ A] {a x y : A}
    (h : SemiconjBy a x y) (hx : IsNilpotent x) (hy : IsNilpotent y) :
    SemiconjBy a (IsNilpotent.exp x) (IsNilpotent.exp y) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left m n) hm),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right m n) hn), SemiconjBy, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ ((h.pow_right i).smul_right _).eq

/-- If `a * x = c • x * a` for a nilpotent element `x` and a scalar `c`, then
`a * exp (r • x) = exp ((c * r) • x) * a` for each scalar `r`. -/
theorem SemiconjBy.nilpotentExp_smul_right {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [Module ℚ A] {a x : A} {c : R} (h : SemiconjBy a x (c • x)) (hx : IsNilpotent x) (r : R) :
    SemiconjBy a (IsNilpotent.exp (r • x)) (IsNilpotent.exp ((c * r) • x)) := by
  rw [mul_comm, mul_smul]
  exact (h.smul_right r).nilpotentExp_right (hx.smul r) ((hx.smul c).smul r)

namespace TauCeti

variable {A : Type*} [Ring A] [Module ℚ A]

/-- A unit that commutes with `x` commutes with the unit `exp x`. -/
theorem _root_.Commute.nilpotentExpUnit_right {u : Aˣ} {x : A} (h : Commute (u : A) x)
    (hx : IsNilpotent x) :
    Commute u (nilpotentExpUnit hx) :=
  Commute.units_of_val (by simpa only [coe_nilpotentExpUnit] using h.nilpotentExp_right)

/-- If conjugation raises `v` to its `q`-th power and scales a commuting nilpotent `x` by
`q`, then it raises `v * exp x` to its `q`-th power as well. -/
theorem _root_.Units.conj_mul_nilpotentExpUnit_of_conj_eq_pow (F : Aˣ) {v : Aˣ} {x : A}
    (hx : IsNilpotent x)
    (hc : Commute (v : A) x) {q : ℕ} (h : F * v * F⁻¹ = v ^ q)
    (hF : F * x * (F⁻¹ : Aˣ) = q • x) :
    F * (v * nilpotentExpUnit hx) * F⁻¹ = (v * nilpotentExpUnit hx) ^ q := by
  rw [(hc.nilpotentExpUnit_right hx).mul_pow, ← F.conj_nilpotentExpUnit_eq_pow hx hF, ← h]
  exact _root_.conj_mul.symm

end TauCeti
