/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.NormalOrdering
public import TauCeti.RingTheory.Nilpotent.BaseChangeAction
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# The Chevalley commutator relation for integral nilpotent exponentials

Let `V` be a module over a `ℚ`-algebra `A`, let `M ≤ V` be an additive subgroup, and let
`x`, `y`, `z` be elements of `A` with

```text
x * y = y * x + z,   z commuting with both x and y.
```

Suppose the divided powers of `x`, `y`, `z` preserve `M`. Their integral exponentials
`TauCeti.baseChangeExp` act on the scalar extension `R ⊗[ℤ] M` over every commutative ring `R`
and satisfy the **Chevalley commutator relation**

```text
E_x(t) E_y(u) = E_y(u) E_z(t * u) E_x(t).
```

If `x` is nilpotent, `E_x(-t)` is the inverse of `E_x(t)`, giving the conjugation formula

```text
E_x(t) E_y(u) E_x(-t) = E_y(u) E_z(t * u).
```

If `y` is non-nilpotent, `E_y(u) = 0` and both identities hold for any `x` satisfying the
bracket relations. Thus the conjugation formula needs nilpotence of `x` only when `y` is nilpotent.

This is the class-two case of the Chevalley commutator formula, in which the only root
`i α + j β` with positive `i` and `j` is `α + β`. In a simply-laced root system every pair of
non-proportional roots falls under this case or the commuting case
`TauCeti.commute_baseChangeExp` from `TauCeti.RingTheory.Nilpotent.BaseChangeAction`.

The coefficient-one normal-ordering rule
`TauCeti.Associative.dividedPower_mul_dividedPower_of_commutator_eq` reorders rational divided
powers with integral structure constants. Its generating-function identity involves no factorial
division in `R`, so the formula holds in every characteristic.

## Main results

* `TauCeti.integralDividedPower_mul_integralDividedPower_of_commutator_eq`: normal ordering for the
  integral operators restricted to `M`.
* `TauCeti.baseChangeExp_mul_baseChangeExp_of_commutator_eq` and
  `TauCeti.baseChangeExp_conj_of_commutator_eq`: the Chevalley commutator relation and its
  conjugation form.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§26--27.
* R. W. Carter, *Simple Groups of Lie Type*, §4.4 and Theorem 5.2.2.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

namespace TauCeti

open Finset TensorProduct

universe u v

variable {A : Type*} [Ring A] [Algebra ℚ A]
variable {V : Type u} [AddCommGroup V] [Module A V]
variable {S : Type*} [SetLike S V] [AddSubgroupClass S V]

/-! ## Normal ordering the restricted operators -/

/-- **Normal ordering for restricted divided powers.** If `x * y = y * x + z` and `z` commutes with
both `x` and `y`, the integral operators obtained by restricting divided powers to a stable additive
subgroup satisfy the coefficient-one straightening rule. -/
theorem integralDividedPower_mul_integralDividedPower_of_commutator_eq
    {x y z : A} (M : S) (hxy : x * y = y * x + z) (hxz : Commute x z) (hyz : Commute y z)
    (hMx : ∀ n, ∀ v ∈ M, Associative.dividedPower n x • v ∈ M)
    (hMy : ∀ n, ∀ v ∈ M, Associative.dividedPower n y • v ∈ M)
    (hMz : ∀ n, ∀ v ∈ M, Associative.dividedPower n z • v ∈ M)
    (m n : ℕ) :
    integralDividedPower x M m (hMx m) * integralDividedPower y M n (hMy n) =
      ∑ k ∈ range (min m n + 1),
        integralDividedPower y M (n - k) (hMy (n - k)) *
          integralDividedPower z M k (hMz k) *
          integralDividedPower x M (m - k) (hMx (m - k)) := by
  ext v
  simp only [mul_apply_eq_comp, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum,
    coe_integralDividedPower_apply, ← mul_smul, ← Finset.sum_smul]
  congr 1
  simpa only [mul_assoc] using
    Associative.dividedPower_mul_dividedPower_of_commutator_eq hxy hxz hyz m n

-- Match tensor products to the module structure carried by the explicit `ℤ`-algebra.
attribute [local instance high] Algebra.toModule

/-! ## The Chevalley commutator relation -/

section Commutator

variable {R : Type v} [CommRing R] [Algebra ℤ R]

/-- **The Chevalley commutator relation for integral nilpotent exponentials.** If
`x * y = y * x + z` with `z` commuting with `x` and with `y`, then over every commutative ring `R`
the integral divided-power exponentials on `R ⊗[ℤ] M` satisfy

```text
E_x(t) E_y(u) = E_y(u) E_z(t * u) E_x(t).
```

No factorial is inverted in `R`: the relation holds in every characteristic. Neither `x` nor `y`
need be nilpotent: otherwise its exponential is the junk value `0` and both sides vanish. -/
theorem baseChangeExp_mul_baseChangeExp_of_commutator_eq
    {x y z : A} (M : S) (hxy : x * y = y * x + z) (hxz : Commute x z) (hyz : Commute y z)
    (hMx : ∀ n, ∀ v ∈ M, Associative.dividedPower n x • v ∈ M)
    (hMy : ∀ n, ∀ v ∈ M, Associative.dividedPower n y • v ∈ M)
    (hMz : ∀ n, ∀ v ∈ M, Associative.dividedPower n z • v ∈ M)
    (t u : R) :
    baseChangeExp x M hMx t * baseChangeExp y M hMy u =
      baseChangeExp y M hMy u * baseChangeExp z M hMz (t * u) * baseChangeExp x M hMx t := by
  classical
  -- If `x` or `y` is not nilpotent, its exponential is zero and both sides vanish.
  by_cases hx : IsNilpotent x
  swap
  · simp [baseChangeExp_eq_zero_of_not_isNilpotent hx M hMx]
  by_cases hy : IsNilpotent y
  swap
  · simp [baseChangeExp_eq_zero_of_not_isNilpotent hy M hMy]
  let : HasUniqueDiv A := .of_module_rat A
  obtain ⟨kx, hkx⟩ := hx
  obtain ⟨ky, hky⟩ := hy
  have hkz := Associative.pow_eq_zero_of_commutator_eq hxy hyz hkx
    (.nat_of_hasUniqueDiv kx.factorial_ne_zero)
  set N := 2 * kx + ky
  have hxN : x ^ N = 0 := pow_eq_zero_of_le (by omega) hkx
  have hyN : y ^ N = 0 := pow_eq_zero_of_le (by omega) hky
  have hzN : z ^ N = 0 := pow_eq_zero_of_le (by omega) hkz
  rw [baseChangeExp_of_pow_eq_zero x M hMx hxN,
    baseChangeExp_of_pow_eq_zero y M hMy hyN,
    baseChangeExp_of_pow_eq_zero z M hMz hzN]
  refine Finset.sum_smul_mul_sum_smul_of_mul_eq_sum (R := R)
    (fun n => (integralDividedPower x M n (hMx n)).baseChange R)
    (fun n => (integralDividedPower y M n (hMy n)).baseChange R)
    (fun n => (integralDividedPower z M n (hMz n)).baseChange R) N ?_ ?_ t u
  · intro m _ n _
    have h := congrArg (fun f : Module.End ℤ M => (Module.End.baseChangeHom ℤ R M) f)
      (integralDividedPower_mul_integralDividedPower_of_commutator_eq M hxy hxz hyz hMx hMy hMz m n)
    simp only [map_mul, map_sum] at h
    exact h
  · -- Outside the truncation the reordered triple has a vanishing factor.
    have hvx := forall_baseChange_integralDividedPower_eq_zero_of_le (R := R) x M hMx hkx
    have hvy := forall_baseChange_integralDividedPower_eq_zero_of_le (R := R) y M hMy hky
    have hvz := forall_baseChange_integralDividedPower_eq_zero_of_le (R := R) z M hMz hkz
    rintro p _ k _ q _ (hpk | hqk)
    · rcases le_or_gt ky p with hp | hp
      · rw [hvy p hp, zero_mul, zero_mul]
      · rw [hvz k (by omega), mul_zero, zero_mul]
    · rcases le_or_gt kx q with hq | hq
      · rw [hvx q hq, mul_zero]
      · rw [hvz k (by omega), mul_zero, zero_mul]

/-- The conjugation form of the Chevalley commutator relation. Conjugating the exponential
of `y` by that of `x` introduces the exponential of `z` at the product parameter.
Nilpotence of `x` is needed only when `y` is nilpotent, since otherwise both sides vanish. -/
theorem baseChangeExp_conj_of_commutator_eq
    {x y z : A} (M : S) (hxy : x * y = y * x + z) (hxz : Commute x z) (hyz : Commute y z)
    (hx : IsNilpotent y → IsNilpotent x)
    (hMx : ∀ n, ∀ v ∈ M, Associative.dividedPower n x • v ∈ M)
    (hMy : ∀ n, ∀ v ∈ M, Associative.dividedPower n y • v ∈ M)
    (hMz : ∀ n, ∀ v ∈ M, Associative.dividedPower n z • v ∈ M)
    (t u : R) :
    baseChangeExp x M hMx t * baseChangeExp y M hMy u * baseChangeExp x M hMx (-t) =
      baseChangeExp y M hMy u * baseChangeExp z M hMz (t * u) := by
  by_cases hy : IsNilpotent y
  case neg => simp only [baseChangeExp_eq_zero_of_not_isNilpotent hy, mul_zero, zero_mul]
  specialize hx hy
  rw [baseChangeExp_mul_baseChangeExp_of_commutator_eq M hxy hxz hyz hMx hMy hMz t u,
    mul_assoc, ← baseChangeExp_add x M hMx hx t (-t), add_neg_cancel,
    baseChangeExp_zero x M hMx hx, mul_one]

end Commutator

end TauCeti
