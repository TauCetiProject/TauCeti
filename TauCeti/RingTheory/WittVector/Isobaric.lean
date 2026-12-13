/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Isobaricity of the Witt polynomials

Give the Witt coordinate `X j` the weight `p ^ j`. The Witt polynomial
`W_n = ∑_{i ≤ n} p ^ i X_i ^ (p ^ (n - i))` is then weighted homogeneous (*isobaric*) of weight
`p ^ n`, and so is its inverse family `xInTermsOfW`. Consequently the polynomials describing the
Witt vector operations are isobaric: if the polynomial `Φ` in the variables `X_i` is weighted
homogeneous of weight `d` for weights `c i`, then the `n`-th Witt structure polynomial of `Φ`, a
polynomial in the variables `X_{(i, j)}`, is weighted homogeneous of weight `d * p ^ n` for the
weights `c i * p ^ j`. In particular the `n`-th coordinate of a sum is isobaric of weight `p ^ n`,
the `n`-th coordinate of a product is isobaric of weight `p ^ n` in the coordinates of each factor
separately, and the `n`-th coordinate of the Frobenius is isobaric of weight `p ^ (n + 1)`.

Isobaricity is what bounds Witt vector operations on coordinates lying in an ideal: a monomial of
weight `p ^ n` in coordinates `X_j` with `j < r` has degree at least `p ^ (n - r + 1)`. This is
how Zink's ideal of Witt vectors with coordinates tending to zero is shown to be an ideal.

## Main results

* `WittVector.isWeightedHomogeneous_wittPolynomial`, `WittVector.isWeightedHomogeneous_xInTermsOfW`:
  `W_n` and `xInTermsOfW p R n` are isobaric of weight `p ^ n`.
* `WittVector.isWeightedHomogeneous_wittStructureRat`,
  `WittVector.isWeightedHomogeneous_wittStructureInt`: the Witt structure polynomials of a weighted
  homogeneous polynomial are weighted homogeneous.
* `WittVector.isWeightedHomogeneous_wittAdd`, `WittVector.isWeightedHomogeneous_wittMul`: the
  addition and multiplication polynomials are isobaric, the latter for any weights on the two
  factors, so in particular in each factor separately.
* `WittVector.isWeightedHomogeneous_frobeniusPoly`: the Frobenius polynomials are isobaric of
  weight `p ^ (n + 1)`.

## References

* T. Zink, *The display of a formal p-divisible group*, Astérisque 278 (2002), §1, where the
  isobaricity of the Witt polynomials gives that Witt vectors with coordinates tending to zero
  form an ideal.
-/

public section

namespace WittVector

open MvPolynomial

variable (p : ℕ)

/-- The Witt polynomial `W_n = ∑_{i ≤ n} p ^ i X_i ^ (p ^ (n - i))` is isobaric of weight `p ^ n`
when `X_j` has weight `p ^ j`. -/
theorem isWeightedHomogeneous_wittPolynomial (R : Type*) [CommRing R] (n : ℕ) :
    (wittPolynomial p R n).IsWeightedHomogeneous (p ^ ·) (p ^ n) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun i hi ↦ isWeightedHomogeneous_monomial _ _ _ ?_
  rw [Finsupp.weight_single, smul_eq_mul, ← pow_add,
    Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- The polynomial `xInTermsOfW p R n`, which expresses `X_n` in terms of the Witt polynomials, is
isobaric of weight `p ^ n` when `X_j` has weight `p ^ j`. -/
theorem isWeightedHomogeneous_xInTermsOfW (R : Type*) [CommRing R] [Invertible (p : R)] (n : ℕ) :
    (xInTermsOfW p R n).IsWeightedHomogeneous (p ^ ·) (p ^ n) := by
  induction n using Nat.strong_induction_on with | _ n ih
  rw [xInTermsOfW_eq, ← add_zero (p ^ n)]
  refine IsWeightedHomogeneous.mul (IsWeightedHomogeneous.sub (isWeightedHomogeneous_X R _ n)
    (IsWeightedHomogeneous.sum _ _ _ fun i hi ↦ ?_)) (isWeightedHomogeneous_C _ _)
  have hi : i < n := Finset.mem_range.mp hi
  have h := ((ih i hi).pow (p ^ (n - i))).C_mul ((p : R) ^ i)
  rwa [smul_eq_mul, ← pow_add, Nat.sub_add_cancel hi.le] at h

variable [Fact p.Prime]

/-- **The Witt structure polynomials are isobaric.** If `Φ` is weighted homogeneous of weight `d`
for the weights `c`, the rational Witt structure polynomial `wittStructureRat p Φ n` is weighted
homogeneous of weight `d * p ^ n` when `X_{(i, j)}` has weight `c i * p ^ j`. -/
theorem isWeightedHomogeneous_wittStructureRat {idx : Type*} {c : idx → ℕ} {d : ℕ}
    {Φ : MvPolynomial idx ℚ} (hΦ : Φ.IsWeightedHomogeneous c d) (n : ℕ) :
    (wittStructureRat p Φ n).IsWeightedHomogeneous (fun v ↦ c v.1 * p ^ v.2) (d * p ^ n) := by
  have hX := (isWeightedHomogeneous_xInTermsOfW p ℚ n).comp_weight (AddMonoidHom.mulLeft d)
  simp only [AddMonoidHom.coe_mulLeft, Function.comp_def] at hX
  rw [wittStructureRat]
  refine hX.aeval fun k ↦ ?_
  have hΦk := hΦ.comp_weight (AddMonoidHom.mulRight (p ^ k))
  simp only [AddMonoidHom.coe_mulRight, Function.comp_def] at hΦk
  refine hΦk.aeval fun i ↦ ?_
  have hW := (isWeightedHomogeneous_wittPolynomial p ℚ k).comp_weight (AddMonoidHom.mulLeft (c i))
  simp only [AddMonoidHom.coe_mulLeft, Function.comp_def] at hW
  exact hW.rename _ fun _ ↦ by simp

/-- **The Witt structure polynomials are isobaric.** If `Φ` is weighted homogeneous of weight `d`
for the weights `c`, the integral Witt structure polynomial `wittStructureInt p Φ n` is weighted
homogeneous of weight `d * p ^ n` when `X_{(i, j)}` has weight `c i * p ^ j`. -/
theorem isWeightedHomogeneous_wittStructureInt {idx : Type*} {c : idx → ℕ} {d : ℕ}
    {Φ : MvPolynomial idx ℤ} (hΦ : Φ.IsWeightedHomogeneous c d) (n : ℕ) :
    (wittStructureInt p Φ n).IsWeightedHomogeneous (fun v ↦ c v.1 * p ^ v.2) (d * p ^ n) := by
  rw [← isWeightedHomogeneous_map_iff (Int.castRingHom ℚ).injective_int, map_wittStructureInt]
  exact isWeightedHomogeneous_wittStructureRat p (hΦ.map _) n

/-- The polynomial giving the `n`-th coordinate of a sum of Witt vectors is isobaric of weight
`p ^ n` when the `j`-th coordinate of either summand has weight `p ^ j`. -/
theorem isWeightedHomogeneous_wittAdd (n : ℕ) :
    (wittAdd p n).IsWeightedHomogeneous (fun v ↦ p ^ v.2) (p ^ n) := by
  have hΦ : (X 0 + X 1 : MvPolynomial (Fin 2) ℤ).IsWeightedHomogeneous (fun _ ↦ 1) 1 :=
    (isWeightedHomogeneous_X ℤ _ 0).add (isWeightedHomogeneous_X ℤ _ 1)
  simpa [wittAdd] using isWeightedHomogeneous_wittStructureInt p hΦ n

/-- The polynomial giving the `n`-th coordinate of a product `x * y` of Witt vectors is isobaric of
weight `(a + b) * p ^ n` when the `j`-th coordinates of `x` and `y` have weights `a * p ^ j` and
`b * p ^ j`. Taking `(a, b) = (1, 0)` or `(0, 1)` gives isobaricity of weight `p ^ n` in the
coordinates of `x` or of `y` alone. -/
theorem isWeightedHomogeneous_wittMul (a b n : ℕ) :
    (wittMul p n).IsWeightedHomogeneous (fun v ↦ ![a, b] v.1 * p ^ v.2) ((a + b) * p ^ n) := by
  have hΦ : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ).IsWeightedHomogeneous ![a, b] (a + b) :=
    (isWeightedHomogeneous_X ℤ _ 0).mul (isWeightedHomogeneous_X ℤ _ 1)
  rw [wittMul]
  exact isWeightedHomogeneous_wittStructureInt p hΦ n

/-- The polynomial giving the `n`-th coordinate of the Frobenius of a Witt vector is isobaric of
weight `p ^ (n + 1)` when the `j`-th coordinate has weight `p ^ j`. -/
theorem isWeightedHomogeneous_frobeniusPoly (n : ℕ) :
    (frobeniusPoly p n).IsWeightedHomogeneous (p ^ ·) (p ^ (n + 1)) := by
  have hX := (isWeightedHomogeneous_xInTermsOfW p ℚ n).comp_weight (AddMonoidHom.mulLeft p)
  simp only [AddMonoidHom.coe_mulLeft, Function.comp_def, ← pow_succ'] at hX
  rw [← isWeightedHomogeneous_map_iff (Int.castRingHom ℚ).injective_int, map_frobeniusPoly,
    frobeniusPolyRat]
  refine hX.aeval fun k ↦ ?_
  simpa only [Function.comp_apply] using isWeightedHomogeneous_wittPolynomial p ℚ (k + 1)

end WittVector
