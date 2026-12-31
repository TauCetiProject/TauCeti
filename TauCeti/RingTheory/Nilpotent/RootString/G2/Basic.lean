/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.RingTheory.DividedPowers.RootString.G2.Basic
public import TauCeti.RingTheory.Nilpotent.RootString.Basic
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# The Chevalley commutator relation in type `G₂`

Let `V` be a module over a `ℚ`-algebra `A`, let `M ≤ V` be an additive subgroup, and let `x`, `y`,
`z`, `w`, `v`, `s` be elements of `A` with

```text
x * y = y * x + z,   x * z = z * x + 2 • w,   x * w = w * x + 3 • v,   w * z = z * w + 3 • s,
```

`x` commuting with `v`, and `y` commuting with `z`. The integral divided-power exponentials act on
`R ⊗[ℤ] M` over every commutative ring `R`, by `TauCeti.baseChangeExp`. The main result below is the
**Chevalley commutator relation in type `G₂`**

```text
E_x(t) E_y(u) = E_y(u) E_z(t * u) E_w(t ^ 2 * u) E_v(t ^ 3 * u) E_s(t ^ 3 * u ^ 2) E_x(t).
```

This is the case of the Chevalley commutator formula in which the roots of the form `i α + j β`
with `i, j > 0` are `α + β`, `2α + β`, `3α + β`, and `3α + 2β`. It occurs for the two simple roots
of a root system of type `G₂`, `α` short and `β` long, and in no other type; it extends the chain
`β`, `α + β`, `2α + β` of
`TauCeti.baseChangeExp_mul_baseChangeExp_of_commutator_eq_two_nsmul`. The parameter of each factor
is `t ^ i * u ^ j` for the root `i α + j β` it belongs to; in particular the last factor has the
parameter `t ^ 3 * u ^ 2`, which is what makes this case not a chain in `ad x` alone. The one
remaining type-`G₂` configuration, the pair `α`, `α + β`, is not treated here; see
`TauCeti.RingTheory.Nilpotent.RootString.G2.ShortPair` for its exponential relation.

Nothing here divides by a factorial in `R`, so the relation holds over a ring of arbitrary
characteristic. The whole point is the coefficient-one straightening rule
`TauCeti.Associative.dividedPower_mul_dividedPower_of_commutator_eq_three_nsmul`; the exponential
identity is its generating-function form, and the parameters `u`, `t * u`, `t ^ 2 * u`, `t ^ 3 * u`,
`t ^ 3 * u ^ 2`, `t` are exactly the six monomials into which `t ^ m u ^ n` factors.

## Main results

* `TauCeti.integralDividedPower_mul_integralDividedPower_of_commutator_eq_three_nsmul`: the
  straightening rule for the integral operators restricted to `M`.
* `TauCeti.baseChangeExp_mul_baseChangeExp_of_commutator_eq_three_nsmul`: the Chevalley commutator
  relation in type `G₂`.
* `TauCeti.baseChangeExp_conj_of_commutator_eq_three_nsmul`: its conjugation form.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §4.2 and Theorem 5.2.2.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§25--26.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

namespace TauCeti

open Finset TensorProduct

attribute [local instance] HasUniqueDiv.of_module_rat

universe u v

variable {A : Type*} [Ring A] [Algebra ℚ A]
variable {V : Type u} [AddCommGroup V] [Module A V]
variable {S : Type*} [SetLike S V] [AddSubgroupClass S V]

/-! ## Straightening the restricted operators -/

/-- **Straightening restricted divided powers in type `G₂`.** The type-`G₂` straightening rule
transported to the integral operators obtained by restricting divided powers to a stable additive
subgroup. -/
theorem integralDividedPower_mul_integralDividedPower_of_commutator_eq_three_nsmul
    {x y z w v s : A} (M : S) (hxy : x * y = y * x + z) (hxz : x * z = z * x + 2 • w)
    (hxw : x * w = w * x + 3 • v) (hwz : w * z = z * w + 3 • s)
    (hxv : Commute x v) (hyz : Commute y z)
    (hMx : ∀ n, ∀ a ∈ M, Associative.dividedPower n x • a ∈ M)
    (hMy : ∀ n, ∀ a ∈ M, Associative.dividedPower n y • a ∈ M)
    (hMz : ∀ n, ∀ a ∈ M, Associative.dividedPower n z • a ∈ M)
    (hMw : ∀ n, ∀ a ∈ M, Associative.dividedPower n w • a ∈ M)
    (hMv : ∀ n, ∀ a ∈ M, Associative.dividedPower n v • a ∈ M)
    (hMs : ∀ n, ∀ a ∈ M, Associative.dividedPower n s • a ∈ M)
    (m n : ℕ) :
    integralDividedPower x M m (hMx m) * integralDividedPower y M n (hMy n) =
      ∑ p ∈ Associative.chainG2Index m n,
        integralDividedPower y M (n - p.1 - p.2.1 - p.2.2.1 - 2 * p.2.2.2)
            (hMy (n - p.1 - p.2.1 - p.2.2.1 - 2 * p.2.2.2)) *
          integralDividedPower z M p.1 (hMz p.1) *
          integralDividedPower w M p.2.1 (hMw p.2.1) *
          integralDividedPower v M p.2.2.1 (hMv p.2.2.1) *
          integralDividedPower s M p.2.2.2 (hMs p.2.2.2) *
          integralDividedPower x M (m - p.1 - 2 * p.2.1 - 3 * p.2.2.1 - 3 * p.2.2.2)
            (hMx (m - p.1 - 2 * p.2.1 - 3 * p.2.2.1 - 3 * p.2.2.2)) := by
  ext a
  simp only [mul_apply_eq_comp, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum,
    coe_integralDividedPower_apply, ← mul_smul, ← Finset.sum_smul]
  congr 1
  simpa only [mul_assoc] using
    Associative.dividedPower_mul_dividedPower_of_commutator_eq_three_nsmul
      hxy hxz hxw hwz hxv hyz m n

/-! ## The generating-function form of the straightening rule -/

/-- The finite generating-function identity for the `chainG2Index` straightening rule.
The four correction factors have bidegrees `(1,1)`, `(2,1)`, `(3,1)` and `(3,2)`. -/
private theorem sum_smul_mul_sum_smul_of_chainG2Order {R : Type*} [CommMonoid R]
    {B : Type*} [NonUnitalNonAssocSemiring B] [DistribSMul R B] [IsScalarTower R R B]
    [IsScalarTower R B B] [SMulCommClass R B B]
    (Dx Dy Dz Dw Dv Ds : ℕ → B) (N : ℕ)
    (hno : ∀ m n, Dx m * Dy n =
      ∑ p ∈ Associative.chainG2Index m n,
        Dy (n - p.1 - p.2.1 - p.2.2.1 - 2 * p.2.2.2) * Dz p.1 * Dw p.2.1 * Dv p.2.2.1 *
          Ds p.2.2.2 * Dx (m - p.1 - 2 * p.2.1 - 3 * p.2.2.1 - 3 * p.2.2.2))
    (hzero : ∀ a b c d e q : ℕ,
      N ≤ a + b + c + d + 2 * e ∨ N ≤ q + b + 2 * c + 3 * d + 3 * e →
      Dy a * Dz b * Dw c * Dv d * Ds e * Dx q = 0)
    (t u : R) :
    (∑ m ∈ range N, t ^ m • Dx m) * (∑ n ∈ range N, u ^ n • Dy n) =
      (∑ a ∈ range N, u ^ a • Dy a) * (∑ b ∈ range N, (t * u) ^ b • Dz b) *
        (∑ c ∈ range N, (t ^ 2 * u) ^ c • Dw c) * (∑ d ∈ range N, (t ^ 3 * u) ^ d • Dv d) *
        (∑ e ∈ range N, (t ^ 3 * u ^ 2) ^ e • Ds e) * (∑ q ∈ range N, t ^ q • Dx q) := by
  rw [sum_mul_sum]
  simp only [smul_mul_smul_comm, hno, smul_sum]
  rw [sum_range_weighted_diag_flip_of_eq_zero (range N ×ˢ range N ×ˢ range N ×ˢ range N)
    (fun ⟨b, c, d, e⟩ => b + 2 * c + 3 * d + 3 * e) (fun ⟨b, c, d, e⟩ => b + c + d + 2 * e)]
  · conv_rhs => simp only [sum_mul_sum, ← sum_product']
    simp only [sum_product, smul_mul_smul_comm, Nat.sub_sub, Nat.add_sub_cancel]
    simp only [mul_pow, pow_add, pow_mul]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  · rintro m hm n hn ⟨b, c, d, e⟩
    simp only [Associative.mem_chainG2Index, mem_product, mem_range]
    omega
  · rintro a _ ⟨b, c, d, e⟩ _ q _ h
    dsimp only at h
    simp only [Nat.sub_sub, Nat.add_sub_cancel, hzero a b c d e q (by omega), smul_zero]

/-! ## The Chevalley commutator relation -/

section Commutator

variable {R : Type v} [CommRing R] [Algebra ℤ R]

-- Match tensor products to the module structure carried by the explicit `ℤ`-algebra.
attribute [local instance high] Algebra.toModule

/-- Outside the truncation the reordered sextuple already has a vanishing factor: if each family
`D‹·›` vanishes from its own bound `k‹·›` onwards, then past
`kx + ky + kz + 2 * kw + 3 * kv + 3 * ks` in either of the two weightings the product is zero.
This is the vanishing half of `sum_smul_mul_sum_smul_of_chainG2Order`'s hypothesis, stated for
arbitrary families over any `MulZeroClass` so that the type-`G₂` proof only has to supply the six
bounds. -/
private theorem mul_eq_zero_of_le_of_chainG2Order {B : Type*} [MulZeroClass B]
    (Dx Dy Dz Dw Dv Ds : ℕ → B) {kx ky kz kw kv ks : ℕ}
    (hvx : ∀ n, kx ≤ n → Dx n = 0) (hvy : ∀ n, ky ≤ n → Dy n = 0)
    (hvz : ∀ n, kz ≤ n → Dz n = 0) (hvw : ∀ n, kw ≤ n → Dw n = 0)
    (hvv : ∀ n, kv ≤ n → Dv n = 0) (hvs : ∀ n, ks ≤ n → Ds n = 0) (a b c d e q : ℕ)
    (h : kx + ky + kz + 2 * kw + 3 * kv + 3 * ks ≤ a + b + c + d + 2 * e ∨
      kx + ky + kz + 2 * kw + 3 * kv + 3 * ks ≤ q + b + 2 * c + 3 * d + 3 * e) :
    Dy a * Dz b * Dw c * Dv d * Ds e * Dx q = 0 := by
  by_cases ha : ky ≤ a
  · simp [hvy a ha]
  · by_cases hq : kx ≤ q
    · simp [hvx q hq]
    · by_cases hb : kz ≤ b
      · simp [hvz b hb]
      · by_cases hc : kw ≤ c
        · simp [hvw c hc]
        · by_cases hd : kv ≤ d
          · simp [hvv d hd]
          · -- Every other index is below its bound, so either weighting forces `ks ≤ e`.
            simp [hvs e (by omega)]

/-- **The Chevalley commutator relation in type `G₂`.** If

```text
x * y = y * x + z,   x * z = z * x + 2 • w,   x * w = w * x + 3 • v,   w * z = z * w + 3 • s,
```

with `x` commuting with `v` and `y` commuting with `z`, then over every commutative ring `R`
the integral divided-power exponentials on `R ⊗[ℤ] M` satisfy

```text
E_x(t) E_y(u) = E_y(u) E_z(t * u) E_w(t ^ 2 * u) E_v(t ^ 3 * u) E_s(t ^ 3 * u ^ 2) E_x(t).
```

If either input is non-nilpotent, both sides vanish. Otherwise the bracket relations
force all four corrections to be nilpotent. The relation holds in every characteristic. -/
theorem baseChangeExp_mul_baseChangeExp_of_commutator_eq_three_nsmul
    {x y z w v s : A} (M : S) (hxy : x * y = y * x + z) (hxz : x * z = z * x + 2 • w)
    (hxw : x * w = w * x + 3 • v) (hwz : w * z = z * w + 3 • s)
    (hxv : Commute x v) (hyz : Commute y z)
    (hMx : ∀ n, ∀ a ∈ M, Associative.dividedPower n x • a ∈ M)
    (hMy : ∀ n, ∀ a ∈ M, Associative.dividedPower n y • a ∈ M)
    (hMz : ∀ n, ∀ a ∈ M, Associative.dividedPower n z • a ∈ M)
    (hMw : ∀ n, ∀ a ∈ M, Associative.dividedPower n w • a ∈ M)
    (hMv : ∀ n, ∀ a ∈ M, Associative.dividedPower n v • a ∈ M)
    (hMs : ∀ n, ∀ a ∈ M, Associative.dividedPower n s • a ∈ M)
    (t u : R) :
    baseChangeExp x M hMx t * baseChangeExp y M hMy u =
      baseChangeExp y M hMy u * baseChangeExp z M hMz (t * u) *
        baseChangeExp w M hMw (t ^ 2 * u) * baseChangeExp v M hMv (t ^ 3 * u) *
        baseChangeExp s M hMs (t ^ 3 * u ^ 2) * baseChangeExp x M hMx t := by
  by_cases hx : IsNilpotent x
  case neg => rw [baseChangeExp_eq_zero_of_not_isNilpotent hx, zero_mul, mul_zero]
  by_cases hy : IsNilpotent y
  case neg => simp only [baseChangeExp_eq_zero_of_not_isNilpotent hy, mul_zero, zero_mul]
  obtain ⟨kx, hkx⟩ := hx
  obtain ⟨ky, hky⟩ := hy
  obtain ⟨hkz, hkw, hkv, hks⟩ :=
    Associative.pow_eq_zero_of_g2_root_string hxy hxz hxw hwz hxv hyz hkx
      (.nat_of_hasUniqueDiv two_ne_zero) (.nat_of_hasUniqueDiv three_ne_zero)
      (.nat_of_hasUniqueDiv (Nat.factorial_ne_zero _))
  let N := kx + ky + kx + 2 * (kx * (kx + 1) - 1) + 3 * kx + 3 * kx
  rw [baseChangeExp_of_pow_eq_zero x M hMx (k := N) (pow_eq_zero_of_le (by omega) hkx),
    baseChangeExp_of_pow_eq_zero y M hMy (k := N) (pow_eq_zero_of_le (by omega) hky),
    baseChangeExp_of_pow_eq_zero z M hMz (k := N) (pow_eq_zero_of_le (by omega) hkz),
    baseChangeExp_of_pow_eq_zero w M hMw (k := N) (pow_eq_zero_of_le (by omega) hkw),
    baseChangeExp_of_pow_eq_zero v M hMv (k := N) (pow_eq_zero_of_le (by omega) hkv),
    baseChangeExp_of_pow_eq_zero s M hMs (k := N) (pow_eq_zero_of_le (by omega) hks)]
  refine sum_smul_mul_sum_smul_of_chainG2Order (R := R)
    (fun n => (integralDividedPower x M n (hMx n)).baseChange R)
    (fun n => (integralDividedPower y M n (hMy n)).baseChange R)
    (fun n => (integralDividedPower z M n (hMz n)).baseChange R)
    (fun n => (integralDividedPower w M n (hMw n)).baseChange R)
    (fun n => (integralDividedPower v M n (hMv n)).baseChange R)
    (fun n => (integralDividedPower s M n (hMs n)).baseChange R) N ?_ ?_ t u
  · intro m n
    have h := congrArg (fun f : Module.End ℤ M => (Module.End.baseChangeHom ℤ R M) f)
      (integralDividedPower_mul_integralDividedPower_of_commutator_eq_three_nsmul
        M hxy hxz hxw hwz hxv hyz hMx hMy hMz hMw hMv hMs m n)
    simp only [map_mul, map_sum] at h
    exact h
  · -- Outside the truncation the reordered sextuple has a vanishing factor.
    exact mul_eq_zero_of_le_of_chainG2Order _ _ _ _ _ _
      (forall_baseChange_integralDividedPower_eq_zero_of_le (R := R) x M hMx hkx)
      (forall_baseChange_integralDividedPower_eq_zero_of_le (R := R) y M hMy hky)
      (forall_baseChange_integralDividedPower_eq_zero_of_le (R := R) z M hMz hkz)
      (forall_baseChange_integralDividedPower_eq_zero_of_le (R := R) w M hMw hkw)
      (forall_baseChange_integralDividedPower_eq_zero_of_le (R := R) v M hMv hkv)
      (forall_baseChange_integralDividedPower_eq_zero_of_le (R := R) s M hMs hks)

/-- The conjugation form of the Chevalley commutator relation in type `G₂`: conjugating the
base-changed exponential of `y` by that of `x` multiplies it by the base-changed exponentials of
`z`, `w`, `v`, and `s`, at the parameters `t * u`, `t ^ 2 * u`, `t ^ 3 * u`, and `t ^ 3 * u ^ 2`.
Nilpotence of `x` is required only when `y` is nilpotent, since otherwise both sides vanish. -/
theorem baseChangeExp_conj_of_commutator_eq_three_nsmul
    {x y z w v s : A} (M : S) (hxy : x * y = y * x + z) (hxz : x * z = z * x + 2 • w)
    (hxw : x * w = w * x + 3 • v) (hwz : w * z = z * w + 3 • s)
    (hxv : Commute x v) (hyz : Commute y z)
    (hx : IsNilpotent y → IsNilpotent x)
    (hMx : ∀ n, ∀ a ∈ M, Associative.dividedPower n x • a ∈ M)
    (hMy : ∀ n, ∀ a ∈ M, Associative.dividedPower n y • a ∈ M)
    (hMz : ∀ n, ∀ a ∈ M, Associative.dividedPower n z • a ∈ M)
    (hMw : ∀ n, ∀ a ∈ M, Associative.dividedPower n w • a ∈ M)
    (hMv : ∀ n, ∀ a ∈ M, Associative.dividedPower n v • a ∈ M)
    (hMs : ∀ n, ∀ a ∈ M, Associative.dividedPower n s • a ∈ M)
    (t u : R) :
    baseChangeExp x M hMx t * baseChangeExp y M hMy u * baseChangeExp x M hMx (-t) =
      baseChangeExp y M hMy u * baseChangeExp z M hMz (t * u) *
        baseChangeExp w M hMw (t ^ 2 * u) * baseChangeExp v M hMv (t ^ 3 * u) *
        baseChangeExp s M hMs (t ^ 3 * u ^ 2) := by
  by_cases hy : IsNilpotent y
  case neg => simp only [baseChangeExp_eq_zero_of_not_isNilpotent hy, mul_zero, zero_mul]
  specialize hx hy
  rw [baseChangeExp_mul_baseChangeExp_of_commutator_eq_three_nsmul M hxy hxz hxw hwz hxv hyz
      hMx hMy hMz hMw hMv hMs t u,
    mul_assoc, ← baseChangeExp_add x M hMx hx t (-t), add_neg_cancel,
    baseChangeExp_zero x M hMx hx, mul_one]

end Commutator

end TauCeti
