/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.NonUnital.Gamma

/-!
# Nonunital λ-algebras with zero multiplication

Let `I` be a nonunital pre-λ ring in which every product is zero. Then the λ-operations are
additive, and Newton's identities reduce to `ψⁿ x = (-1)ⁿ⁺¹ n λⁿ x`. Higher algebraic K-groups are
nonunital λ-algebras of this kind over `K₀`: their λ-operations are additive, and the product that
enters the λ-ring `K₀ ⊕ Kₘ` is zero on `Kₘ`.

Every such `I` carries the *weight-one structure* `λⁿ x = (-1)ⁿ⁺¹ x`, on which `ψⁿ` is
multiplication by `n` and `γⁿ` is zero for `n ≥ 2`. In the unitization over the binomial λ-ring `ℤ`,
the elements `1 + x` are then line elements. It makes `I` a nonunital λ-algebra over `ℤ`, since
`ℤ ⊕ I` is the image of the group ring of the additive group of `I`, in which group elements are
line elements.

## Main definitions

* `TauCeti.NonUnitalPreLambdaStructure.weightOne`: the weight-one structure.

## Main results

* `TauCeti.NonUnitalPreLambdaStructure.lambda_add_of_mul_eq_zero`: the operations are additive.
* `TauCeti.NonUnitalPreLambdaStructure.adams_of_mul_eq_zero`: `ψⁿ x = (-1)ⁿ⁺¹ n λⁿ x`.
* `TauCeti.NonUnitalPreLambdaStructure.weightOne_gamma_lambda_eq_zero`: `γⁿ x = 0` for `n ≥ 2` in
  the weight-one structure.
* `TauCeti.NonUnitalPreLambdaStructure.isSpecialOver_weightOne`: the weight-one structure is a
  nonunital λ-algebra over `ℤ`.

## References

* C. Soulé, *Opérations en K-théorie algébrique*, Canad. J. Math. 37 (1985), §1.4 and
  Proposition 4.
* C. A. Weibel, *The K-book*, §II.4 and §IV.5.
-/

public noncomputable section

open Finset Unitization

namespace TauCeti

namespace NonUnitalPreLambdaStructure

variable {I : Type*} [NonUnitalCommRing I] (N : NonUnitalPreLambdaStructure I)

/-- If the product of `I` is zero, the λ-operations are additive. -/
theorem lambda_add_of_mul_eq_zero (h : ∀ x y : I, x * y = 0) (n : ℕ) (x y : I) :
    N.lambda n (x + y) = N.lambda n x + N.lambda n y := by
  simp [N.lambda_add, h]

/-- If the product of `I` is zero, `ψⁿ x = (-1)ⁿ⁺¹ n λⁿ x`. -/
theorem adams_of_mul_eq_zero (h : ∀ x y : I, x * y = 0) (n : ℕ) (x : I) :
    N.adams n x = ((-1) ^ (n + 1) * n : ℤ) • N.lambda n x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  -- stated in a general ring, so that the casts are those of the ring structure
  have hsmul {A : Type _} [CommRing A] (z : A) :
      (-1) ^ (n + 1) * n * z = ((-1) ^ (n + 1) * n : ℤ) • z := by
    simp [zsmul_eq_mul]
  refine inr_injective (R := ℤ) ?_
  have hsum : ∀ i ∈ Ico 1 n, (-1 : Unitization ℤ I) ^ (i + 1) *
      ((PreLambdaStructure.binomial ℤ).unitization N).lambda i x *
        ((PreLambdaStructure.binomial ℤ).unitization N).adams (n - i) x = 0 := fun i hi => by
    have hmul : (N.lambda i x : Unitization ℤ I) * N.adams (n - i) x = 0 := by
      rw [← inr_mul, h, inr_zero]
    rw [PreLambdaStructure.unitization_lambda_inr _ _ (by simp at hi; omega),
      PreLambdaStructure.unitization_adams_inr]
    linear_combination (-1) ^ (i + 1) * hmul
  rw [← PreLambdaStructure.unitization_adams_inr (PreLambdaStructure.binomial ℤ),
    PreLambdaStructure.adams_eq_sum, sum_eq_zero hsum, zero_add,
    PreLambdaStructure.unitization_lambda_inr _ _ hn, inr_smul]
  exact hsmul _

/-- The **weight-one structure** on a ring `I` with zero multiplication: `λⁿ x = (-1)ⁿ⁺¹ x` for
`n ≥ 1`. -/
def weightOne (h : ∀ x y : I, x * y = 0) : NonUnitalPreLambdaStructure I where
  lambda n x := if n = 0 then 0 else (-1 : ℤ) ^ (n + 1) • x
  lambda_zero x := by simp
  lambda_one x := by simp
  lambda_add n x y := by split_ifs <;> simp [h, smul_add]

variable (h : ∀ x y : I, x * y = 0)

/-- The operations of the weight-one structure: `λⁿ x = (-1)ⁿ⁺¹ x` for `n ≥ 1`. -/
@[simp]
theorem weightOne_lambda {n : ℕ} (hn : n ≠ 0) (x : I) :
    (weightOne h).lambda n x = (-1 : ℤ) ^ (n + 1) • x := by
  simp [weightOne, hn]

/-- In the weight-one structure `ψⁿ` is multiplication by `n`. -/
@[simp]
theorem weightOne_adams (n : ℕ) (x : I) : (weightOne h).adams n x = n • x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [adams_of_mul_eq_zero _ h, weightOne_lambda h hn, smul_smul, mul_right_comm, ← mul_pow]
  simp

/-- In the weight-one structure, `γⁿ x = 0` for `n ≥ 2`. -/
@[simp]
theorem weightOne_gamma_lambda_eq_zero {n : ℕ} (hn : 2 ≤ n) (x : I) :
    (weightOne h).gamma.lambda n x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum := Int.alternating_sum_range_choose_of_ne (n := n + 1) (by omega)
  rw [gamma_lambda_succ, ← zero_smul ℤ x, ← hsum, sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [weightOne_lambda h j.succ_ne_zero, ← natCast_zsmul, smul_smul]
  congr 1
  rw [Nat.succ_eq_add_one, pow_add]
  ring

/-- In the unitization of the weight-one structure over `ℤ`, the elements `1 + x` are line
elements. -/
theorem isLine_one_add_inr_weightOne (x : I) :
    ((PreLambdaStructure.binomial ℤ).unitization (weightOne h)).IsLine
      (1 + (x : Unitization ℤ I)) := by
  refine (PreLambdaStructure.isLine_iff _).2 fun n hn => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := PreLambdaStructure.isLine_binomial_one (R := ℤ)
  rw [← inl_one, PreLambdaStructure.unitization_lambda_inl_add_inr, h1.lambda_eq_zero hn,
    sum_range_succ', sum_range_succ', sum_eq_zero fun i _ => by
      rw [h1.lambda_eq_zero (by omega), zero_smul]]
  simp [pow_succ]

/-- **The weight-one structure is a nonunital λ-algebra** over `ℤ`. Its unitization is a quotient of
the line-monomial λ-ring on the group ring of `I`, through `[x] ↦ 1 + x`. -/
theorem isSpecialOver_weightOne :
    (weightOne h).IsSpecialOver (PreLambdaStructure.binomial ℤ) := by
  let f : Multiplicative I →* Unitization ℤ I :=
    { toFun := fun x => 1 + (x.toAdd : Unitization ℤ I)
      map_one' := by simp
      map_mul' := fun x y => by
        have hxy : (x.toAdd : Unitization ℤ I) * y.toAdd = 0 := by rw [← inr_mul, h, inr_zero]
        rw [toAdd_mul, inr_add]
        linear_combination -hxy }
  refine isSpecialOver_iff_unitization.2 <|
    (PreLambdaStructure.isSpecial_lineMonomial_binomial_int (Multiplicative I)).of_surjective
    (PreLambdaStructure.lineMonomialLift f fun x => isLine_one_add_inr_weightOne h x.toAdd)
    fun y : Unitization ℤ I => ⟨MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd y.snd) +
      ((y.fst - 1 : ℤ) : MonoidAlgebra ℤ (Multiplicative I)), ?_⟩
  rw [map_add, PreLambdaStructure.lineMonomialLift_of, map_intCast,
    ← map_intCast (inlRingHom ℤ I), inlRingHom_apply, Int.cast_id]
  ext <;> simp [f]

end NonUnitalPreLambdaStructure

end TauCeti
