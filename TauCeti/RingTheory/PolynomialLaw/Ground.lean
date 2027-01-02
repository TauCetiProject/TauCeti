/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Multiplicative
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.PolynomialLaw.Bilinear
import TauCeti.RingTheory.PolynomialLaw.Coeff
import TauCeti.RingTheory.PolynomialLaw.Mul

/-!
# Polynomial laws over an infinite integral domain are determined by their ground maps

Let `R` be an infinite integral domain and `N` a torsion-free `R`-module. A polynomial law
`f : M → N` is determined by the map of sets `f.ground : M → N` it induces over `R` itself. Indeed
`f` is determined by its coefficients at the finite families `m` of elements of `M`, and these are
the coefficients of the polynomial function `r ↦ f.ground (∑ⱼ rⱼ mⱼ)` on `Rⁿ`. A polynomial function
on `Rⁿ` with values in a torsion-free module determines its coefficients.

So an identity between polynomial laws can be checked on the ground maps. In particular, a law
between `R`-algebras, with torsion-free target, is multiplicative after every scalar extension as
soon as its ground map is multiplicative.

## Main results

* `PolynomialLaw.ground_injective`: a law with values in a torsion-free module is determined by
  its ground map.
* `PolynomialLaw.isMultiplicative_of_ground`: a law with values in a torsion-free algebra whose
  ground map preserves `1` and products is multiplicative.

The domain must be infinite: over the field `𝔽_p` the laws `x ↦ x` and `x ↦ x ^ p` on `𝔽_p` are
different and have the same ground map. The target must be torsion-free: over `ℤ` the laws `x ↦ x`
and `x ↦ x ^ p` from `ℤ` to `ℤ/p` are different and have the same ground map.
-/

public section

noncomputable section

universe u

open TensorProduct

namespace PolynomialLaw

variable {R : Type u} [CommRing R] [IsDomain R] [Infinite R]

/-- Over an infinite integral domain `R`, a polynomial law with values in a torsion-free module is
determined by its ground map. -/
theorem ground_injective {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] [Module.IsTorsionFree R N] :
    Function.Injective (ground : (M →ₚₗ[R] N) → M → N) := fun f g h ↦ by
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  refine ext_coeff fun n m ↦ sub_eq_zero.mp (Finsupp.ext fun k ↦ ?_)
  set c := coeff R N m f - coeff R N m g with hc
  have hc0 (r : Fin n → R) : (c.sum fun k b ↦ (∏ j, r j ^ k j) • b) = 0 := by
    simp [hc, Finsupp.sum_sub_index, smul_sub, ← ground_sum_smul_eq_coeff_sum, h]
  by_contra hk
  let e : (Fin n →₀ ℕ) ≃ (Fin n → ℕ) := Finsupp.equivFunOnFinite
  refine hk ?_
  simpa [e] using TauCeti.eq_zero_of_forall_sum_prod_pow_smul_eq_zero
    (s := c.support.map e.toEmbedding) (c := fun α ↦ c (e.symm α)) (α := e k)
    (fun r ↦ by simpa [e, Finsupp.sum] using hc0 r) (by simpa [e] using hk)

/-- Over an infinite integral domain `R`, a polynomial law between algebras, with torsion-free
target, is multiplicative after every scalar extension if its ground map preserves `1` and
products. -/
theorem isMultiplicative_of_ground {A B : Type*} [Semiring A] [Algebra R A] [Semiring B]
    [Algebra R B] [Module.IsTorsionFree R B] {f : A →ₚₗ[R] B}
    (h1 : f.ground 1 = 1) (hmul : ∀ x y, f.ground (x * y) = f.ground x * f.ground y) :
    f.IsMultiplicative where
  toFun'_one S _ _ := by
    simpa [h1, Algebra.TensorProduct.one_def] using (one_tmul_ground_apply' f (1 : A)).symm
  toFun'_mul {S} _ _ x y := by
    have h : f.comp (LinearMap.mul R A).toPolynomialLaw₂ =
        f.comp (LinearMap.fst R A A).toPolynomialLaw *
          f.comp (LinearMap.snd R A A).toPolynomialLaw :=
      ground_injective <| funext fun z ↦ by simp [hmul]
    have hxy := congr(($h).toFun' S ((LinearMap.inl R A A).baseChange S x +
      (LinearMap.inr R A A).baseChange S y))
    have hfst : (LinearMap.fst R A A).baseChange S ((LinearMap.inl R A A).baseChange S x +
        (LinearMap.inr R A A).baseChange S y) = x := by
      simp [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    have hsnd : (LinearMap.snd R A A).baseChange S ((LinearMap.inl R A A).baseChange S x +
        (LinearMap.inr R A A).baseChange S y) = y := by
      simp [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    simpa only [mul_toFun', comp_toFun', Function.comp_apply, LinearMap.toPolynomialLaw_toFun',
      LinearMap.toPolynomialLaw₂_toFun', LinearMap.BilinMap.baseChange_compl₁₂,
      LinearMap.compl₁₂_apply, LinearMap.BilinMap.baseChange_mul, LinearMap.mul_apply', hfst,
      hsnd] using hxy

end PolynomialLaw
