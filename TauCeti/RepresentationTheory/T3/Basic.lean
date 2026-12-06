/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Laurent

/-!
# Miller's complex group `T₃` and its multiplier representation

Miller's group `T₃` is `ℂ³` with the law
`(b, c, τ) (b', c', τ') = (b + e^τ b', c + e^{-τ} c', τ + τ')`, Miller's matrix group (3.4) of
W. Miller, Jr., *Lie Theory and Special Functions*, Academic Press, 1968, §3-1, written in his
coordinates. Its Lie algebra, with `[J³, J^±] = ±J^±` and `[J⁺, J⁻] = 0`, is the complexification
of the Lie algebra of the Euclidean motion group of the plane. For complex `ω` and `m₀` the group
acts on functions of `z` by the multiplier representation (Miller (3.6))

`(A(g) f)(z) = exp (ω b z + ω c / z + m₀ τ) f (e^τ z)`,

and on the Laurent monomials `f_k(z) = z ^ k` its matrix elements are (Miller (3.11))

`A_{lk}(g) = e^{(k + m₀) τ} ∑ₛ (ω b) ^ (s + (l - k)⁺) (ω c) ^ (s + (k - l)⁺) /
  ((s + (l - k)⁺)! (s + (k - l)⁺)!)`,

the Laurent coefficients of `exp (ω b z + ω c / z)` (`TauCeti.expLaurentCoeff`) times
`e^{(k + m₀) τ}`. With `b = r v / 2`, `c = -r / (2 v)` they are Bessel functions of integer order
(Miller (3.13)–(3.14)), so the generating function and the addition theorem below are the
group-theoretic source of the corresponding identities for those Bessel functions.

## Main statements

* `TauCeti.T3.millerAction_mul`, `TauCeti.T3.millerAction_one`: `A` is a representation of `T₃`
  on functions (Miller (3.7)).
* `TauCeti.T3.hasSum_millerMatrix`: the generating function
  `exp (ω b z + ω c / z + (k + m₀) τ) = ∑_l A_{lk}(g) z ^ (l - k)` for `z ≠ 0` (Miller (3.9)), and
  `TauCeti.T3.hasSum_millerAction_zpow`, the same identity read as `A(g) f_k = ∑_l A_{lk}(g) f_l`.
* `TauCeti.T3.hasSum_millerMatrix_mul`: the addition theorem
  `A_{lk}(g h) = ∑_j A_{lj}(g) A_{jk}(h)` (Miller (3.10)).
* `TauCeti.T3.millerMatrix_eq_mul_regularizedHGFun_of_le`,
  `TauCeti.T3.millerMatrix_eq_mul_regularizedHGFun_of_ge`: Miller's `₀F₁` form (3.12) of the
  matrix elements.
* `TauCeti.T3.millerMatrix_one`: `A_{lk}(1) = δ_{lk}`.

The same targets are formalized, under the same names up to the `T3` namespace, in lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>, Apache-2.0, `SFVK/MotionGroups/Basic/Miller.lean` and
`SFVK/MotionGroups/Miller.lean`); the proofs here were not ported from it, and are built instead
on Tau Ceti's Laurent-series API through `TauCeti.expLaurentCoeff`.
-/

public section

open Complex

namespace TauCeti

/-- Miller's complex group `T₃` in the coordinates `(b, c, τ)`, with the group law
`(b, c, τ) (b', c', τ') = (b + e^τ b', c + e^{-τ} c', τ + τ')`. -/
@[ext]
structure T3 where
  /-- The coordinate of the raising direction. -/
  b : ℂ
  /-- The coordinate of the lowering direction. -/
  c : ℂ
  /-- The coordinate of the diagonal direction. -/
  τ : ℂ

namespace T3

noncomputable instance : Mul T3 :=
  ⟨fun g h => ⟨g.b + exp g.τ * h.b, g.c + exp (-g.τ) * h.c, g.τ + h.τ⟩⟩

instance : One T3 := ⟨⟨0, 0, 0⟩⟩

noncomputable instance : Inv T3 := ⟨fun g => ⟨-(exp (-g.τ) * g.b), -(exp g.τ * g.c), -g.τ⟩⟩

/-- The raising coordinate of a product in `T3`. -/
@[simp] theorem mul_b (g h : T3) : (g * h).b = g.b + exp g.τ * h.b := (rfl)

/-- The lowering coordinate of a product in `T3`. -/
@[simp] theorem mul_c (g h : T3) : (g * h).c = g.c + exp (-g.τ) * h.c := (rfl)

/-- The diagonal coordinate of a product in `T3`. -/
@[simp] theorem mul_τ (g h : T3) : (g * h).τ = g.τ + h.τ := (rfl)

/-- The raising coordinate of the identity in `T3`. -/
@[simp] theorem one_b : (1 : T3).b = 0 := (rfl)

/-- The lowering coordinate of the identity in `T3`. -/
@[simp] theorem one_c : (1 : T3).c = 0 := (rfl)

/-- The diagonal coordinate of the identity in `T3`. -/
@[simp] theorem one_τ : (1 : T3).τ = 0 := (rfl)

/-- The raising coordinate of an inverse in `T3`. -/
@[simp] theorem inv_b (g : T3) : g⁻¹.b = -(exp (-g.τ) * g.b) := (rfl)

/-- The lowering coordinate of an inverse in `T3`. -/
@[simp] theorem inv_c (g : T3) : g⁻¹.c = -(exp g.τ * g.c) := (rfl)

/-- The diagonal coordinate of an inverse in `T3`. -/
@[simp] theorem inv_τ (g : T3) : g⁻¹.τ = -g.τ := (rfl)

noncomputable instance : Group T3 where
  mul_assoc g h l := by
    ext <;> simp only [mul_b, mul_c, mul_τ, exp_add, neg_add] <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp

/-- Miller's multiplier representation of `T₃` on functions of `z` (Miller (3.6)):
`(A(g) f)(z) = exp (ω b z + ω c / z + m₀ τ) f (e^τ z)`. -/
noncomputable def millerAction (ω m₀ : ℂ) (g : T3) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (ω * g.b * z + ω * g.c / z + m₀ * g.τ) * f (exp g.τ * z)

/-- Unfolding `millerAction` at a point. -/
@[simp]
theorem millerAction_apply (ω m₀ : ℂ) (g : T3) (f : ℂ → ℂ) (z : ℂ) :
    millerAction ω m₀ g f z = exp (ω * g.b * z + ω * g.c / z + m₀ * g.τ) * f (exp g.τ * z) :=
  (rfl)

/-- Miller's matrix elements of `T₃` (Miller (3.11)):
`A_{lk}(g) = e^{(k + m₀) τ} ∑ₛ (ω b) ^ (s + (l - k)⁺) (ω c) ^ (s + (k - l)⁺) /
((s + (l - k)⁺)! (s + (k - l)⁺)!)`. -/
noncomputable def millerMatrix (ω m₀ : ℂ) (l k : ℤ) (g : T3) : ℂ :=
  exp ((k + m₀) * g.τ) *
    ∑' s : ℕ, (ω * g.b) ^ (s + (l - k).toNat) * (ω * g.c) ^ (s + (k - l).toNat) /
      (((s + (l - k).toNat).factorial : ℂ) * ((s + (k - l).toNat).factorial : ℂ))

/-- Miller's matrix element `A_{lk}(g)` is `e^{(k + m₀) τ}` times the `(l - k)`-th Laurent
coefficient of `z ↦ exp (ω b z + ω c / z)`. -/
theorem millerMatrix_eq_exp_mul_expLaurentCoeff (ω m₀ : ℂ) (l k : ℤ) (g : T3) :
    millerMatrix ω m₀ l k g =
      exp ((k + m₀) * g.τ) * expLaurentCoeff (ω * g.b) (ω * g.c) (l - k) := by
  rw [millerMatrix, expLaurentCoeff_def, neg_sub]

/-- Miller's `₀F₁` form of the matrix elements on and above the diagonal (Miller (3.12)): for
`l ≤ k`, `A_{lk}(g) = e^{(k + m₀) τ} (ω c) ^ (k - l) ₀F₁(; k - l + 1; ω² b c) / (k - l)!`,
with Mathlib's regularized `₀F₁(; c; w) / Γ(c) = regularizedHGFun 0 {c} w`. -/
theorem millerMatrix_eq_mul_regularizedHGFun_of_le (ω m₀ : ℂ) {l k : ℤ} (h : l ≤ k) (g : T3) :
    millerMatrix ω m₀ l k g = exp ((k + m₀) * g.τ) * (ω * g.c) ^ (k - l).toNat *
      regularizedHGFun 0 {((k - l).toNat : ℂ) + 1} (ω ^ 2 * g.b * g.c) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k - l = n := ⟨(k - l).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [millerMatrix_eq_exp_mul_expLaurentCoeff, show l - k = -(n : ℤ) by omega, hn,
    Int.toNat_natCast, expLaurentCoeff_neg_natCast,
    show ω * g.b * (ω * g.c) = ω ^ 2 * g.b * g.c by ring]
  ring

/-- Miller's `₀F₁` form of the matrix elements on and below the diagonal (Miller (3.12)): for
`k ≤ l`, `A_{lk}(g) = e^{(k + m₀) τ} (ω b) ^ (l - k) ₀F₁(; l - k + 1; ω² b c) / (l - k)!`,
with Mathlib's regularized `₀F₁(; c; w) / Γ(c) = regularizedHGFun 0 {c} w`. -/
theorem millerMatrix_eq_mul_regularizedHGFun_of_ge (ω m₀ : ℂ) {l k : ℤ} (h : k ≤ l) (g : T3) :
    millerMatrix ω m₀ l k g = exp ((k + m₀) * g.τ) * (ω * g.b) ^ (l - k).toNat *
      regularizedHGFun 0 {((l - k).toNat : ℂ) + 1} (ω ^ 2 * g.b * g.c) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, l - k = n := ⟨(l - k).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [millerMatrix_eq_exp_mul_expLaurentCoeff, hn, Int.toNat_natCast, expLaurentCoeff_natCast,
    show ω * g.b * (ω * g.c) = ω ^ 2 * g.b * g.c by ring]
  ring

/-- **Representation law of Miller's model** (Miller (3.7)): `A(g h) = A(g) A(h)` on all
functions. -/
theorem millerAction_mul (ω m₀ : ℂ) (g h : T3) (f : ℂ → ℂ) :
    millerAction ω m₀ (g * h) f = millerAction ω m₀ g (millerAction ω m₀ h f) := by
  ext z
  have harg : exp (g.τ + h.τ) * z = exp h.τ * (exp g.τ * z) := by
    rw [exp_add]
    ring
  have hc : ω * (g.c + exp (-g.τ) * h.c) / z = ω * g.c / z + ω * h.c / (exp g.τ * z) := by
    simp only [exp_neg, div_eq_mul_inv, mul_inv]
    ring
  simp only [millerAction_apply, T3.mul_b, T3.mul_c, T3.mul_τ, harg, hc, ← mul_assoc, ← exp_add]
  congr 2
  ring

/-- **The identity acts trivially** in Miller's model. -/
@[simp]
theorem millerAction_one (ω m₀ : ℂ) (f : ℂ → ℂ) : millerAction ω m₀ 1 f = f := by
  ext z
  simp

/-- **Generating function of Miller's matrix elements** (Miller (3.9)): for `z ≠ 0`,
`exp (ω b z + ω c / z + (k + m₀) τ) = ∑_l A_{lk}(g) z ^ (l - k)`. -/
theorem hasSum_millerMatrix (ω m₀ : ℂ) (k : ℤ) (g : T3) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun l : ℤ => millerMatrix ω m₀ l k g * z ^ (l - k))
      (exp (ω * g.b * z + ω * g.c / z + (k + m₀) * g.τ)) := by
  have h := (hasSum_expLaurentCoeff_mul_zpow (ω * g.b) (ω * g.c) hz).mul_left
    (exp ((k + m₀) * g.τ))
  rw [← (Equiv.subRight k).hasSum_iff] at h
  convert h using 1
  · ext l
    rw [Function.comp_apply, Equiv.subRight_apply, millerMatrix_eq_exp_mul_expLaurentCoeff,
      mul_assoc]
  · rw [← exp_add]
    congr 1
    ring

/-- Miller's matrix elements are the matrix of `A(g)` on the Laurent monomials `f_k(z) = z ^ k`:
`A(g) f_k = ∑_l A_{lk}(g) f_l` on `ℂ \ {0}` (Miller (3.8)–(3.9)). -/
theorem hasSum_millerAction_zpow (ω m₀ : ℂ) (k : ℤ) (g : T3) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun l : ℤ => millerMatrix ω m₀ l k g * z ^ l)
      (millerAction ω m₀ g (· ^ k) z) := by
  have h := (hasSum_millerMatrix ω m₀ k g hz).mul_right (z ^ k)
  have hz' : ∀ l : ℤ, z ^ (l - k) * z ^ k = z ^ l := fun l => by
    rw [← zpow_add₀ hz, sub_add_cancel]
  simp only [mul_assoc, hz'] at h
  convert h using 1
  rw [millerAction_apply, mul_zpow, ← exp_intCast_mul, ← mul_assoc, ← exp_add]
  congr 2
  ring

/-- **Addition theorem for Miller's matrix elements** (Miller (3.10)):
`A_{lk}(g h) = ∑_j A_{lj}(g) A_{jk}(h)`. -/
theorem hasSum_millerMatrix_mul (ω m₀ : ℂ) (l k : ℤ) (g h : T3) :
    HasSum (fun j : ℤ => millerMatrix ω m₀ l j g * millerMatrix ω m₀ j k h)
      (millerMatrix ω m₀ l k (g * h)) := by
  /- With `u = ω b`, `v = ω c` and the rescaled `u' = e^τ ω b'`, `v' = e^{-τ} ω c'`, the
  addition theorem is the convolution formula for the Laurent coefficients of `exp (u z + v / z)`
  and `exp (u' z + v' / z)`, reindexed by `j = m + k`. -/
  have hconv := (hasSum_expLaurentCoeff_mul_expLaurentCoeff (ω * g.b) (ω * g.c)
    (exp g.τ * (ω * h.b)) ((exp g.τ)⁻¹ * (ω * h.c)) (l - k)).mul_left
      (exp ((k + m₀) * (g.τ + h.τ)))
  rw [← (Equiv.subRight k).hasSum_iff] at hconv
  have hgh : millerMatrix ω m₀ l k (g * h) = exp ((k + m₀) * (g.τ + h.τ)) *
      expLaurentCoeff (ω * g.b + exp g.τ * (ω * h.b)) (ω * g.c + (exp g.τ)⁻¹ * (ω * h.c))
        (l - k) := by
    rw [millerMatrix_eq_exp_mul_expLaurentCoeff, T3.mul_b, T3.mul_c, T3.mul_τ, exp_neg]
    congr 2 <;> ring
  rw [hgh]
  convert hconv using 1
  ext j
  have hexp : exp ((j + m₀) * g.τ) * exp ((k + m₀) * h.τ) =
      exp ((k + m₀) * (g.τ + h.τ)) * exp (((j - k : ℤ) : ℂ) * g.τ) := by
    rw [← exp_add, ← exp_add]
    push_cast
    congr 1
    ring
  simp only [Function.comp_apply, Equiv.subRight_apply, millerMatrix_eq_exp_mul_expLaurentCoeff,
    expLaurentCoeff_mul_mul_inv _ _ (exp_ne_zero g.τ), show l - k - (j - k) = l - j by ring,
    ← exp_intCast_mul]
  linear_combination (expLaurentCoeff (ω * g.b) (ω * g.c) (l - j) *
    expLaurentCoeff (ω * h.b) (ω * h.c) (j - k)) * hexp

/-- Miller's matrix elements at the identity: `A_{lk}(1) = δ_{lk}`. -/
@[simp]
theorem millerMatrix_one (ω m₀ : ℂ) (l k : ℤ) :
    millerMatrix ω m₀ l k 1 = if l = k then 1 else 0 := by
  simp [millerMatrix_eq_exp_mul_expLaurentCoeff, expLaurentCoeff_zero_zero, sub_eq_zero]

end T3

end TauCeti
