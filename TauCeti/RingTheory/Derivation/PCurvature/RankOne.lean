/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Basic
public import TauCeti.RingTheory.Derivation.PPow
import TauCeti.LinearAlgebra.End.KatzProjector
public import TauCeti.RingTheory.Kaehler.DualDerivation
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Lie.Restricted.Jacobson
import TauCeti.RingTheory.Derivation.FirstOrder
import TauCeti.RingTheory.Derivation.Localization

/-!
# The `p`-curvature of a rank-one connection

Let `A` be a commutative `R`-algebra of prime characteristic `p` and `D` an `R`-derivation of `A`.
A rank-one connection on `A` acts on `A` through the operators `D + a`, with `a : A` the value of
its connection form on `D`. Its `p`-curvature `(∇_D)^p - ∇_{D^[p]}` is a multiplication operator:
in `Module.End R A`,

`(D + a) ^ p = D^[p] + (a ^ p + D^[p - 1] a)`,

which is Jacobson's formula for the pair `D`, `a`, whose iterated commutators are the
multiplications by the derivatives `D^[k] a` (`Derivation.add_mulLeft_pow_char`). Hence the
`p`-curvature of the connection with `∇_D = D + a` and `∇_{D^[p]} = D^[p] + b` is multiplication
by `a ^ p + D^[p - 1] a - b` (`Derivation.rankOne_pCurvature_eq`), and it vanishes when the
connection has a horizontal unit (`Derivation.pow_add_iterate_eq_of_unit`).

Clearing denominators in the last statement for the connection `D - x⁻¹ D x`, which kills a unit
`x`, gives Hochschild's identity
`D^[p - 1] (x ^ (p - 1) * D x) - x ^ (p - 1) * D^[p] x = -(D x) ^ p`, and this holds for every
`x : A` (`Derivation.iterate_pow_mul_sub_pow_mul_iterate`), since an identity of this kind can be
checked on units (`Derivation.eq_zero_of_semiconj_of_forall_unit`).

In one variable the converse holds without any smoothness hypothesis. If `A` is a local ring,
`D^[p] = 0` and `D x = 1` for some `x : A`, then `D + a` kills a unit of `A` if and only if
`a ^ p + D^[p - 1] a = 0` (`Derivation.exists_unit_horizontal_iff`). This applies to `κ(x)`, to
`κ⟦x⟧` and to the local rings of `κ[x]` with `D = d/dx`. For instance, on `𝔽_p[x]_(x)` the
operator `d/dx + 1` kills no unit, since `1 ^ p + 0 = 1`.

## Main statements

* `Derivation.add_mulLeft_pow_char`: `(D + a) ^ p = D^[p] + (a ^ p + D^[p - 1] a)`.
* `Derivation.rankOne_pCurvature_eq`: the `p`-curvature of a rank-one connection.
* `Derivation.pow_add_iterate_eq_of_unit`: a rank-one connection with a horizontal unit has
  vanishing `p`-curvature.
* `Derivation.iterate_pow_mul_sub_pow_mul_iterate`: Hochschild's identity
  `D^[p - 1] (x ^ (p - 1) * D x) - x ^ (p - 1) * D^[p] x = -(D x) ^ p`.
* `Derivation.exists_unit_horizontal_iff`: over a local ring with a coordinate `x`, `D x = 1`,
  and `D^[p] = 0`, the operator `D + a` has a horizontal unit if and only if
  `a ^ p + D^[p - 1] a = 0`.
* `Derivation.exists_unit_mem_horizontal`: if `a ^ p + D^[p - 1] a = 0`, the operator `D + a` has a
  horizontal unit in any local subring that is stable under `D` and contains `a` and an element `x`
  with `D x = 1`, whether or not `D^[p] = 0`.
* `Module.Basis.exists_units_dualDerivation_eq_mul`: over a field, for the derivations `∂ᵢ` dual to
  a basis of exact differentials, `∂ᵢ u = a u` has a unit solution when `a ^ p = -∂ᵢ^[p - 1] a`, and
  `u` is killed by every other `∂ⱼ` that kills `a`.

## Implementation notes

The converse direction of `Derivation.exists_unit_horizontal_iff` uses `Module.End.katzProjector`
for the operator `∇ = D + a`. Since `∇ ^ p = 0`, `Module.End.apply_katzProjector_eq_zero`
shows that each projected section is horizontal, and `Module.End.sum_katzProjector_eq`
reconstructs `1` as a sum of scalar multiples of the projected derivatives of `1`.
Since `A` is local, one summand is a unit, so its horizontal factor is a unit.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS **39** (1970), 175--232, §5 and (5.1.2)--(5.1.6).
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1--118, (3.5.2.4) and (3.5.2.6).
* N. Jacobson, *Abstract derivation and Lie algebras*, Trans. Amer. Math. Soc. **42** (1937),
  206--224.
-/

public section

open Finset

namespace Derivation

section Jacobson

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- The coefficients of Jacobson's polynomial at `D` and multiplication by `a`: the only nonzero
iterated commutator of length `k + 1` is `⁅D, … ⁅D, ⁅a, D⁆⁆ …⁆`, with `k` copies of `D` outside
`⁅a, D⁆`, namely `-D^[k + 1] a`. -/
private theorem jacobsonCoeff_toLinearMap_mulLeft (D : Derivation R A A) (a : A) (k j : ℕ) :
    TauCeti.LieAlgebra.jacobsonCoeff D.toLinearMap (LinearMap.mulLeft R a) (k + 1) j =
      if j = k then -LinearMap.mulLeft R (D^[k + 1] a) else 0 := by
  -- Multiplication operators commute.
  have lie_mulLeft_mulLeft (b c : A) : ⁅LinearMap.mulLeft R b, LinearMap.mulLeft R c⁆ = 0 := by
    ext
    simp [Ring.lie_def, mul_left_comm]
  induction k generalizing j with
  | zero =>
    rcases j with _ | _ | j
    · simp [← lie_skew (LinearMap.mulLeft R a)]
    · simp
    · simp
  | succ k ih =>
    rcases j with _ | j
    · rw [TauCeti.LieAlgebra.jacobsonCoeff_succ_zero, ih]
      simp only [(Nat.succ_ne_zero k).symm, ↓reduceIte]
      split_ifs
      · rw [lie_neg, lie_mulLeft_mulLeft, neg_zero]
      · rw [lie_zero]
    · rw [TauCeti.LieAlgebra.jacobsonCoeff_succ_succ, ih, ih]
      by_cases hj : j = k
      · subst hj
        simp [Function.iterate_succ_apply']
      · split_ifs <;> simp_all

variable (p : ℕ) [Fact p.Prime] [CharP A p]

/-- **Jacobson's formula in rank one.** In characteristic `p`, for a derivation `D` of `A` and
`a : A`, `(D + a) ^ p = D^[p] + (a ^ p + D^[p - 1] a)` in `Module.End R A`, where `a` stands for
multiplication by `a`. -/
theorem add_mulLeft_pow_char (D : Derivation R A A) (a : A) :
    (D.toLinearMap + LinearMap.mulLeft R a) ^ p =
      (D.pPow p).toLinearMap + LinearMap.mulLeft R (a ^ p + D^[p - 1] a) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  have : CharP (Module.End R A) (q + 2) :=
    (expChar_prime_iff (R := Module.End R A) Fact.out).mp inferInstance
  -- The weight of the only nonzero word is the representative `q + 1` of `(p - 1)⁻¹ = -1`.
  have hinv : (((q : ZMod (q + 2)) + 1)⁻¹).val = q + 1 := by
    have : ((q : ZMod (q + 2)) + 1) = -1 := by
      rw [eq_neg_iff_add_eq_zero, add_assoc, one_add_one_eq_two]
      exact_mod_cast ZMod.natCast_self (q + 2)
    rw [this, ZMod.inv_neg_one]
    exact ZMod.val_neg_one (q + 1)
  have hq : (q : A) + 2 = 0 := by exact_mod_cast CharP.cast_eq_zero A (q + 2)
  have hq1 : q + 2 - 1 = q + 1 := by omega
  -- Jacobson's sum collapses to its only nonzero term, indexed by `j = q`.
  have hcollapse : TauCeti.LieAlgebra.jacobson (q + 2) D.toLinearMap (LinearMap.mulLeft R a) =
      (q + 1) • -LinearMap.mulLeft R (D^[q + 1] a) := by
    rw [TauCeti.LieAlgebra.jacobson_def, hq1,
      sum_eq_single_of_mem q (by simp) fun j _ hj ↦ by
        simp [jacobsonCoeff_toLinearMap_mulLeft, hj],
      jacobsonCoeff_toLinearMap_mulLeft, hinv]
    simp only [↓reduceIte]
  rw [TauCeti.LieAlgebra.add_pow_eq_jacobson, LinearMap.pow_mulLeft, ← toLinearMap_pPow,
    hcollapse, add_assoc, hq1]
  congr 1
  ext b
  simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
    LinearMap.neg_apply]
  rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  linear_combination (-(D^[q + 1] a * b)) * hq

/-- **The `p`-curvature of a rank-one connection.** If a connection on `A` acts as `D + a` along
`D` and as `D^[p] + b` along `D^[p]`, its `p`-curvature `(D + a) ^ p - (D^[p] + b)` at `D` is
multiplication by `a ^ p + D^[p - 1] a - b`. -/
theorem rankOne_pCurvature_eq (D : Derivation R A A) (a b : A) :
    (D.toLinearMap + LinearMap.mulLeft R a) ^ p -
        ((D.pPow p).toLinearMap + LinearMap.mulLeft R b) =
      LinearMap.mulLeft R (a ^ p + D^[p - 1] a - b) := by
  rw [add_mulLeft_pow_char]
  ext c
  simp
  ring

/-- The `p`-curvature of the rank-one operator `D + a` (with `p`-th power operator `D^[p] + b`)
vanishes if and only if `a ^ p + D^[p - 1] a = b`. -/
theorem rankOne_pCurvature_eq_zero_iff (D : Derivation R A A) (a b : A) :
    (D.toLinearMap + LinearMap.mulLeft R a) ^ p =
        (D.pPow p).toLinearMap + LinearMap.mulLeft R b ↔
      a ^ p + D^[p - 1] a = b := by
  rw [← sub_eq_zero, rankOne_pCurvature_eq]
  exact ⟨fun h ↦ sub_eq_zero.mp (by simpa using LinearMap.congr_fun h 1),
    fun h ↦ by rw [h, sub_self]; ext c; simp⟩

/-- The `p`-curvature of the rank-one operator `D - a` (with `p`-th power operator `D^[p] - b`)
is multiplication by `-(a ^ p + D^[p - 1] a - b)`. -/
theorem rankOne_pCurvature_sub_eq (D : Derivation R A A) (a b : A) :
    (D.toLinearMap - LinearMap.mulLeft R a) ^ p -
        ((D.pPow p).toLinearMap - LinearMap.mulLeft R b) =
      -LinearMap.mulLeft R (a ^ p + D^[p - 1] a - b) := by
  have hmul (x : A) : -LinearMap.mulLeft R x = LinearMap.mulLeft R (-x) := by
    ext c; simp
  have h1 : D.toLinearMap - LinearMap.mulLeft R a = D.toLinearMap + LinearMap.mulLeft R (-a) := by
    rw [sub_eq_add_neg, hmul]
  have h2 : (D.pPow p).toLinearMap - LinearMap.mulLeft R b =
      (D.pPow p).toLinearMap + LinearMap.mulLeft R (-b) := by
    rw [sub_eq_add_neg, hmul]
  rw [h1, h2, rankOne_pCurvature_eq, hmul]
  congr 1
  have hneg : (-a) ^ p = -(a ^ p) := by
    rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
    · rw [neg_sq]
      exact eq_neg_of_add_eq_zero_left (by
        rw [← two_mul, ← Nat.cast_two, CharP.cast_eq_zero A 2, zero_mul])
    · exact hodd.neg_pow a
  have hiter : D^[p - 1] (-a) = -(D^[p - 1] a) := by
    induction p - 1 with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_neg]
  rw [hneg, hiter]
  ring

/-- The `p`-curvature of the rank-one operator `D - a` (with `p`-th power operator `D^[p] - b`)
vanishes if and only if `a ^ p + D^[p - 1] a = b`. -/
theorem rankOne_pCurvature_sub_eq_zero_iff (D : Derivation R A A) (a b : A) :
    (D.toLinearMap - LinearMap.mulLeft R a) ^ p =
        (D.pPow p).toLinearMap - LinearMap.mulLeft R b ↔
      a ^ p + D^[p - 1] a = b := by
  rw [← sub_eq_zero, rankOne_pCurvature_sub_eq, neg_eq_zero]
  exact ⟨fun h ↦ sub_eq_zero.mp (by simpa using LinearMap.congr_fun h 1),
    fun h ↦ by rw [h, sub_self]; ext c; simp⟩

/-- **A horizontal unit forces zero `p`-curvature.** If a unit `u` is killed by both `D + a` and
`D^[p] + b`, the rank-one connection acting by these operators has vanishing `p`-curvature:
`a ^ p + D^[p - 1] a = b`. -/
theorem pow_add_iterate_eq_of_unit (D : Derivation R A A) {a b : A} (u : Aˣ)
    (ha : D u + a * u = 0) (hb : D.pPow p u + b * u = 0) : a ^ p + D^[p - 1] a = b := by
  have key : (D.toLinearMap + LinearMap.mulLeft R a) ^ p =
      (D.pPow p).toLinearMap + LinearMap.mulLeft R b := by
    have ha' : a = -(↑u⁻¹ * D u) := by linear_combination (↑u⁻¹ : A) * ha - a * u.inv_mul
    have hb' : b = -(↑u⁻¹ * D.pPow p u) := by
      linear_combination (↑u⁻¹ : A) * hb - b * u.inv_mul
    convert sub_mulLeft_inv_mul_pow_expChar (R := R) p D u using 2 <;>
      ext c <;> simp [ha', hb', sub_eq_add_neg, mul_assoc]
  rw [add_mulLeft_pow_char, add_right_inj] at key
  simpa using congr($key 1)

end Jacobson

/-! ### Hochschild's identity -/

section Hochschild

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- Hochschild's identity for a unit `u`: it is the vanishing `p`-curvature of the rank-one
connection `D - u⁻¹ D u` killing `u` (`Derivation.pow_add_iterate_eq_of_unit`), multiplied by
`u ^ p`. -/
private theorem iterate_pow_mul_sub_pow_mul_iterate_of_unit (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) (u : Aˣ) :
    D^[p - 1] (u ^ (p - 1) * D u) - u ^ (p - 1) * D^[p] u = -D u ^ p := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one_of_ne_zero (Fact.out : p.Prime).ne_zero
  set v : A := ↑u⁻¹
  have huv : (u : A) * v = 1 := u.mul_inv
  have key := D.pow_add_iterate_eq_of_unit p (a := -(v * D u)) (b := -(v * D^[p] u)) u
    (by linear_combination (-D u) * huv) (by rw [pPow_apply]; linear_combination (-D^[p] u) * huv)
  -- `D` kills `u ^ p`, so `D^[p - 1]` commutes with multiplication by `u ^ p`.
  have hup : D ((u : A) ^ p) = 0 := by simp [leibniz_pow]
  have hiter : D^[p - 1] (u ^ (p - 1) * D u) = u ^ p * D^[p - 1] (v * D u) := by
    rw [← iterate_apply_mul_of_apply_eq_zero D hup, hq, Nat.add_sub_cancel]
    congr 1
    linear_combination (-(u : A) ^ q * D u) * huv
  have hneg : (-(v * D u)) ^ p = -(v ^ p * D u ^ p) := by
    rw [neg_pow, neg_one_pow_char, mul_pow, neg_one_mul]
  have hvp : (u : A) ^ p * v ^ p = 1 := by rw [← mul_pow, huv, one_pow]
  rw [iterate_map_neg D, hneg] at key
  rw [hiter]
  subst hq
  rw [Nat.add_sub_cancel] at key ⊢
  linear_combination (-(u : A) ^ (q + 1)) * key - D u ^ (q + 1) * hvp +
    (u : A) ^ q * D^[q + 1] u * huv

/-- A ring homomorphism intertwining two maps carries the Hochschild expression of the first map
at `b` to that of the second at the image of `b`. -/
private theorem map_hochschild {B C : Type*} [CommRing B] [CommRing C] (φ : B →+* C) {f : B → B}
    {g : C → C} (h : Function.Semiconj φ f g) (p : ℕ) (b : B) :
    φ (f^[p - 1] (b ^ (p - 1) * f b) - b ^ (p - 1) * f^[p] b + f b ^ p) =
      g^[p - 1] (φ b ^ (p - 1) * g (φ b)) - φ b ^ (p - 1) * g^[p] (φ b) + g (φ b) ^ p := by
  simp only [map_add, map_sub, map_mul, map_pow, (h.iterate_right _).eq, h.eq]

/-- **Hochschild's identity.** For a derivation `D` of a commutative ring `A` of prime
characteristic `p` and any `x : A`,
`D^[p - 1] (x ^ (p - 1) * D x) - x ^ (p - 1) * D^[p] x = -(D x) ^ p`.
When `x` is a unit, dividing by `x ^ p` recovers the vanishing of the `p`-curvature of the
rank-one connection `D - x⁻¹ D x`, which kills `x` (`Derivation.pow_add_iterate_eq_of_unit`). -/
theorem iterate_pow_mul_sub_pow_mul_iterate (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) (x : A) :
    D^[p - 1] (x ^ (p - 1) * D x) - x ^ (p - 1) * D^[p] x = -D x ^ p := by
  rw [← sub_eq_zero, sub_neg_eq_add]
  refine eq_zero_of_semiconj_of_forall_unit p
    (fun B _ f b ↦ f^[p - 1] (b ^ (p - 1) * f b) - b ^ (p - 1) * f^[p] b + f b ^ p)
    (fun φ _ _ h b ↦ map_hochschild φ h p b) (fun E u ↦ ?_) D x
  rw [← sub_neg_eq_add, sub_eq_zero]
  exact iterate_pow_mul_sub_pow_mul_iterate_of_unit p E u

end Hochschild

/-! ### Horizontal units in one variable -/

section Projector

open scoped Nat

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- **Horizontal units in one variable.** Let `A` be a local ring of characteristic `p`, `D` a
derivation of `A` with `D^[p] = 0`, and `x : A` with `D x = 1`. Then `D + a` kills a unit of `A`
if and only if `a ^ p + D^[p - 1] a = 0`, that is, if and only if the rank-one connection acting
as `D + a` along `D` and as `D^[p]` along `D^[p] = 0` has vanishing `p`-curvature. -/
theorem exists_unit_horizontal_iff (p : ℕ) [Fact p.Prime] [CharP A p] [IsLocalRing A]
    (D : Derivation R A A) (hD : D.pPow p = 0) {x : A} (hx : D x = 1) (a : A) :
    (∃ u : Aˣ, D u + a * u = 0) ↔ a ^ p + D^[p - 1] a = 0 := by
  constructor
  · rintro ⟨u, hu⟩
    exact pow_add_iterate_eq_of_unit p D u hu (by simp [hD])
  intro h
  set N : Module.End R A := D.toLinearMap + LinearMap.mulLeft R a
  have hN : N ^ p = 0 := by
    rw [add_mulLeft_pow_char, h, hD]
    ext
    simp
  have hp := (Fact.out : p.Prime)
  have hfac : IsUnit ((p - 1)! : A) :=
    (IsUnit.natCast_factorial_iff_of_charP p).mpr (Nat.sub_lt hp.pos one_pos)
  -- By Taylor's formula at `m = 1`, a sum of `p` multiples of horizontal elements is `1`; since
  -- `A` is local, one of them is a unit.
  obtain ⟨j, -, hj⟩ : ∃ j ∈ range p,
      IsUnit (Ring.inverse (j ! : A) * x ^ j * N.katzProjector x p ((N ^ j) 1)) := by
    have htaylor := N.sum_katzProjector_eq x 1 hfac (by simp [hN])
    simp only [smul_eq_mul] at htaylor
    exact IsLocalRing.exists_of_isUnit_sum (htaylor.symm ▸ isUnit_one)
  refine ⟨(isUnit_of_mul_isUnit_right hj).unit, ?_⟩
  have hleib (m : A) : N (x • m) = x • N m + m := by
    simp [N, D.leibniz, smul_eq_mul, hx]
    ring
  have hproj := N.apply_katzProjector_eq_zero hleib hfac ((N ^ j) 1) (by simp [hN])
  rw [IsUnit.unit_spec]
  simpa only [N, LinearMap.add_apply, coeFn_coe, LinearMap.mulLeft_apply] using hproj

/-- The case of `exists_unit_mem_horizontal` in which `D^[p]` vanishes on the subring `S`. -/
private theorem exists_unit_mem_horizontal_of_pPow_eq_zero (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) (S : Subring A) [IsLocalRing S] (hS : ∀ y ∈ S, D y ∈ S)
    (hD : ∀ y ∈ S, D.pPow p y = 0) {x a : A} (hxS : x ∈ S) (hx : D x = 1) (haS : a ∈ S)
    (h : a ^ p + D^[p - 1] a = 0) : ∃ u : Aˣ, (u : A) ∈ S ∧ D u + a * u = 0 := by
  have : CharP S p := S.subtype.charP Subtype.val_injective p
  -- The restriction of `D` to `S`.
  let E : Derivation ℤ S S := Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun y ↦ ⟨D y, hS y y.property⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun y z ↦ Subtype.ext (by simp) }) fun y z ↦ Subtype.ext (by simp)
  have hE : Function.Semiconj (Subtype.val : S → A) E D := fun y ↦ by
    simp [E, Derivation.coe_mk']
  obtain ⟨u, hu⟩ := (exists_unit_horizontal_iff p E (x := ⟨x, hxS⟩)
    (Derivation.ext fun y ↦ Subtype.ext (by
      rw [pPow_apply, (hE.iterate_right p).eq, ← pPow_apply, hD y y.property]
      simp))
    (Subtype.ext hx) ⟨a, haS⟩).mpr (Subtype.ext (by
      rw [Subring.coe_add, (hE.iterate_right (p - 1)).eq]
      simpa using h))
  exact ⟨Units.map S.subtype.toMonoidHom u, u.val.property, congr(Subtype.val $hu)⟩

/-- **Horizontal units in a subring.** Let `D` be a derivation of a ring `A` of characteristic `p`,
and let `S` be a local subring stable under `D` that contains `a` and an element `x` with `D x = 1`.
If `a ^ p + D^[p - 1] a = 0`, then `D + a` kills a unit of `A` lying in `S`. There is no hypothesis
on `D^[p]`, as `D` preserves its kernel, which contains `x` and `a`. -/
theorem exists_unit_mem_horizontal (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation R A A)
    (S : Subring A) [IsLocalRing S] (hS : ∀ y ∈ S, D y ∈ S) {x a : A}
    (hxS : x ∈ S) (hx : D x = 1) (haS : a ∈ S) (h : a ^ p + D^[p - 1] a = 0) :
    ∃ u : Aˣ, (u : A) ∈ S ∧ D u + a * u = 0 := by
  have hp : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).pos
  -- The kernel `T` of `D^[p]` in `S`, a local ring stable under `D`. The derivation is viewed over
  -- `ℤ` because a subalgebra is a subring only over a ring of scalars.
  let T : Subring A := S ⊓ ((D.pPow p).restrictScalars ℤ).kerSubalgebra.toSubring
  have hT {y : A} : y ∈ T ↔ y ∈ S ∧ D.pPow p y = 0 := by simp [T, Subring.mem_inf]
  have hunit (y : T) (hy : IsUnit (⟨y, y.property.1⟩ : S)) : IsUnit y := by
    obtain ⟨z, hz⟩ := hy.exists_left_inv
    have hz' : (z : A) * y = 1 := congr(Subtype.val $hz)
    exact .of_mul_eq_one_right ⟨z, hT.mpr ⟨z.property, by
      simpa [(hT.mp y.property).2] using ((D.pPow p).restrictScalars ℤ).leibniz_of_mul_eq_one hz'⟩⟩
      (Subtype.ext hz')
  have : Nontrivial A := S.subtype_injective.nontrivial
  have : IsLocalRing T := .of_isUnit_or_isUnit_one_sub_self fun y ↦
    (IsLocalRing.isUnit_or_isUnit_one_sub_self (⟨y, y.property.1⟩ : S)).imp (hunit y)
      (hunit (1 - y))
  have hTD (y : A) (hy : y ∈ T) : D y ∈ T := hT.mpr ⟨hS y (hT.mp hy).1, by
    rw [pPow_apply, (Function.Commute.iterate_self D p).eq, ← pPow_apply, (hT.mp hy).2, map_zero]⟩
  have hxT : x ∈ T := hT.mpr ⟨hxS, pPow_apply_eq_zero_of_apply_apply_eq_zero p
    (Fact.out : p.Prime).ne_one D (by rw [hx, map_one_eq_zero])⟩
  have haT : a ∈ T := hT.mpr ⟨haS, by
    rw [pPow_apply, ← hp, Function.iterate_succ_apply', eq_neg_of_add_eq_zero_right h, map_neg,
      D.map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero A p), neg_zero]⟩
  obtain ⟨u, hu, hDu⟩ := D.exists_unit_mem_horizontal_of_pPow_eq_zero p T hTD
    (fun y hy ↦ (hT.mp hy).2) hxT hx haT h
  exact ⟨u, (hT.mp hu).1, hDu⟩

end Projector

end Derivation

/-! ### Horizontal units for the coordinate derivations of a field -/

namespace Module.Basis

open KaehlerDifferential

variable (p : ℕ) [Fact p.Prime] {A k ι : Type*} [CommRing A] [Field k] [CharP k p] [Algebra A k]
  {B : Module.Basis ι k Ω[k⁄A]} {b : ι → k}

/-- **Solving `∂ᵢ u = a u` in coordinates.** Let the exact differentials `dbⱼ` form a basis of
`Ω[k⁄A]`, with dual derivations `∂ⱼ`, and let `a` be killed by the `∂ⱼ` with `j ∉ s`.
If `a ^ p = -∂ᵢ^[p - 1] a`, there is a unit `u` with `∂ᵢ u = a u` and `∂ⱼ u = 0` for `j ∉ s`. -/
theorem exists_units_dualDerivation_eq_mul (hB : ∀ j, D A k (b j) = B j)
    {s : Set ι} {a : k} (ha : ∀ j ∉ s, B.dualDerivation j a = 0) {i : ι}
    (hcurv : a ^ p = -(B.dualDerivation i)^[p - 1] a) :
    ∃ u : kˣ, (∀ j ∉ s, B.dualDerivation j u = 0) ∧ B.dualDerivation i u = a * u := by
  classical
  have hp : p - 1 = p - 2 + 1 := by have := (Fact.out : p.Prime).two_le; omega
  by_cases hi : i ∈ s
  swap
  · -- Here `∂ᵢ a = 0`, so `a = 0` and `u = 1` is a solution.
    have ha0 : a = 0 := by
      rw [hp, Function.iterate_succ_apply, ha i hi, iterate_map_zero, neg_zero] at hcurv
      exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 hcurv
    exact ⟨1, by simp only [Units.val_one, Derivation.map_one_eq_zero, implies_true],
      by simp only [Units.val_one, Derivation.map_one_eq_zero, ha0, zero_mul]⟩
  set δ := B.dualDerivation i
  -- The subfield `L` killed by the `∂ⱼ` for `j ∉ s` is stable under `δ` and contains `a` and `bᵢ`.
  let L : Subfield k := ⨅ j : (sᶜ : Set ι), (B.dualDerivation j).kerSubfield
  have hL {x : k} : x ∈ L ↔ ∀ j ∉ s, B.dualDerivation j x = 0 := by simp [L, Subfield.mem_iInf]
  have hδL (x : k) (hx : x ∈ L) : δ x ∈ L := hL.mpr fun j hj ↦ by
    have h := congr($(B.lie_dualDerivation_eq_zero hB j i) x)
    rwa [Derivation.commutator_apply, hL.mp hx j hj, map_zero, sub_zero, zero_apply] at h
  have hbL : b i ∈ L := hL.mpr fun j hj ↦ by
    rw [B.dualDerivation_apply_of_kaehlerD_eq hB, ite_eq_right (ne_of_mem_of_not_mem hi hj)]
  -- `L.toSubring` and `L` have the same underlying ring, and `L` is a field.
  have : IsLocalRing L.toSubring := inferInstanceAs (IsLocalRing L)
  obtain ⟨u, huL, hu⟩ := δ.exists_unit_mem_horizontal p L.toSubring hδL hbL
    (by rw [B.dualDerivation_apply_of_kaehlerD_eq hB, ite_eq_left rfl]) (neg_mem (hL.mpr ha)) (by
      rw [neg_pow, neg_one_pow_char, iterate_map_neg δ, hcurv]
      ring)
  exact ⟨u, hL.mp huL, by linear_combination hu⟩

end Module.Basis
