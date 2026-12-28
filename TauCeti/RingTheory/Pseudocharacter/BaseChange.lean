/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Multilinear.BaseChange
public import TauCeti.RingTheory.Pseudocharacter.Basis

/-!
# Scalar extension of pseudocharacters

Let `T : R → A` be a linear map on an algebra `R` over a commutative ring `A`, and let `S` be a
commutative `A`-algebra. The `S`-linear extension `s ⊗ x ↦ s T(x)` of `T` to `S ⊗[A] R` is
`(Algebra.linearMap A S ∘ₗ T).liftBaseChange S`. Its alternating cycle sums are the multilinear
extensions of those of `T`, so the extension of a `d`-dimensional pseudocharacter is a
`d`-dimensional pseudocharacter.

## Main declarations

* `LinearMap.cycleSumMultilinear_liftBaseChange`: the cycle sums of the scalar extension of `T`.
* `TauCeti.IsPseudocharacter.liftBaseChange`: the scalar extension of a pseudocharacter is a
  pseudocharacter.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.10](https://arxiv.org/abs/0809.0415)
-/

public section

open TensorProduct

namespace TauCeti

/-- The scalar extension of a linear map `T` with `T(xy) = T(yx)` has the same property. -/
theorem _root_.LinearMap.liftBaseChange_mul_comm {A R : Type*} [CommSemiring A] [Semiring R]
    [Algebra A R] (S : Type*) [CommSemiring S] [Algebra A S] {T : R →ₗ[A] A}
    (hT : ∀ x y, T (x * y) = T (y * x)) (x y : S ⊗[A] R) :
    (Algebra.linearMap A S ∘ₗ T).liftBaseChange S (x * y) =
      (Algebra.linearMap A S ∘ₗ T).liftBaseChange S (y * x) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_mul, mul_add, map_add, hx, hx']
  | tmul s r =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [add_mul, mul_add, map_add, hy, hy']
    | tmul s' r' => simp [hT r r', mul_comm s s']

variable {A R : Type*} [CommRing A] [Semiring R] [Algebra A R] (S : Type*) [CommRing S]
  [Algebra A S]

/-- The alternating cycle sum of the scalar extension of `T` to `S`, as a multilinear map, is the
multilinear extension of the alternating cycle sum of `T`. -/
theorem _root_.LinearMap.cycleSumMultilinear_liftBaseChange (T : R →ₗ[A] A) (n : ℕ) :
    ((Algebra.linearMap A S ∘ₗ T).liftBaseChange S).cycleSumMultilinear n =
      ((Algebra.linearMap A S).compMultilinearMap (T.cycleSumMultilinear n)).liftBaseChange S := by
  refine MultilinearMap.ext_one_tmul fun r ↦ ?_
  have h : (Algebra.linearMap A S ∘ₗ T).liftBaseChange S ∘
      (Algebra.TensorProduct.includeRight : R →ₐ[A] S ⊗[A] R) = algebraMap A S ∘ T := by
    ext x
    simp
  have h' := cycleSum_comp ((Algebra.linearMap A S ∘ₗ T).liftBaseChange S)
    (Algebra.TensorProduct.includeRight : R →ₐ[A] S ⊗[A] R) r
  rw [h, ← map_cycleSum] at h'
  simpa [Function.comp_def] using h'

/-- **Scalar extension of pseudocharacters.** The `S`-linear extension `s ⊗ x ↦ s T(x)` of a
`d`-dimensional `A`-valued pseudocharacter `T` on `R` is a `d`-dimensional `S`-valued
pseudocharacter on `S ⊗[A] R`. -/
theorem IsPseudocharacter.liftBaseChange {T : R →ₗ[A] A} {d : ℕ} (hT : IsPseudocharacter T d) :
    IsPseudocharacter ((Algebra.linearMap A S ∘ₗ T).liftBaseChange S) d where
  map_mul_comm := LinearMap.liftBaseChange_mul_comm S hT.map_mul_comm
  map_one := by simp [Algebra.TensorProduct.one_def, hT.map_one]
  cycleSum_eq_zero x := by
    have h : ((Algebra.linearMap A S ∘ₗ T).liftBaseChange S).cycleSumMultilinear (d + 1) = 0 := by
      rw [LinearMap.cycleSumMultilinear_liftBaseChange]
      exact MultilinearMap.ext_one_tmul fun r ↦ by simp [hT.cycleSum_eq_zero]
    simpa using DFunLike.congr_fun h x

end TauCeti
