/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.Polynomial.Dickson
public import TauCeti.RingTheory.Polynomial.SeparatedDifference
import Mathlib.FieldTheory.RatFunc.IntermediateField
import TauCeti.FieldTheory.RatFunc.Basic
import TauCeti.RingTheory.AlgebraicIndependent.Polynomial

/-!
# The separated difference of a Dickson polynomial of odd degree

Let `K` be a field containing a primitive `n`-th root of unity `ζ`, with `n = 2m + 1` odd. Then
the Dickson polynomial `Dₙ(x, a)` of the first kind satisfies
`Dₙ(x, a) - Dₙ(y, a) = (x - y) ∏_{k=1}^{m} (x² - (ζᵏ + ζ⁻ᵏ) x y + y² + (ζᵏ - ζ⁻ᵏ)² a)`,
so its separated difference is the product of these quadratics. For `n = 1` the product is empty
and both sides are `1`.

## Main definitions

* `Polynomial.dicksonQuadratic a c`: the quadratic `x² - (c + c⁻¹) x y + y² + (c - c⁻¹)² a` in
  `K[x, y] = MvPolynomial (Fin 2) K`.

## Main results

* `Polynomial.aeval_dicksonQuadratic`: for `c, v ≠ 0`, substituting `y = v + a / v` splits
  `dicksonQuadratic a c` into the linear factors `x - (c v + c⁻¹ a / v)` and
  `x - (c⁻¹ v + c a / v)`.
* `Polynomial.dickson_one_sub_dickson_one_eq_prod`: the factorization of
  `Dₙ(x, a) - Dₙ(y, a)` above.
* `Polynomial.separatedDifference_dickson_one`: the separated difference of `Dₙ(x, a)` is
  `∏_{k=1}^{m} dicksonQuadratic a (ζᵏ)`.

## Implementation notes

The factorization is checked after substituting `y = v + a / v` in `K(v)`, which is injective
on `K[x, y]` because `v + a / v` is transcendental over `K`. As a polynomial in `x`, the left
side becomes `Dₙ(x, a) - Dₙ(w, a)` with `w = v + a / v`, monic of degree `n`; it vanishes at the
`n` distinct elements `ζʲ v + ζ⁻ʲ a / v` by the functional equation
`Dₙ(u + a / u, a) = uⁿ + (a / u)ⁿ`, and so does the right side, which is also monic of degree
`n`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.5, Lemma 1, p. 52.

The definition and the proofs are adapted from `POLY/Composition/DicksonFactor.lean` and
`POLY/Composition/SeparatedDifference.lean` in B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>.
-/

public section

namespace Polynomial

variable {K : Type*} [Field K]

/-- The quadratic `x² - (c + c⁻¹) x y + y² + (c - c⁻¹)² a` in `K[x, y]`, with `x = X 0` and
`y = X 1`. -/
noncomputable def dicksonQuadratic (a c : K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.C (c + c⁻¹) * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 1 ^ 2 + MvPolynomial.C ((c - c⁻¹) ^ 2 * a)

/-- The defining formula of `dicksonQuadratic`. -/
theorem dicksonQuadratic_def (a c : K) :
    dicksonQuadratic a c =
      MvPolynomial.X 0 ^ 2 - MvPolynomial.C (c + c⁻¹) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 1 ^ 2 + MvPolynomial.C ((c - c⁻¹) ^ 2 * a) := by
  rw [dicksonQuadratic]

/-- For `v ≠ 0` and `c ≠ 0`, substituting `y = v + a / v` splits `dicksonQuadratic a c` into
linear factors in `x`, with roots `c v + c⁻¹ a / v` and `c⁻¹ v + c a / v`. -/
theorem aeval_dicksonQuadratic {E : Type*} [Field E] [Algebra K E] {v : E} (hv : v ≠ 0) (a : K)
    {c : K} (hc : c ≠ 0) :
    MvPolynomial.aeval ![(X : E[X]), C (v + algebraMap K E a * v⁻¹)] (dicksonQuadratic a c) =
      (X - C (algebraMap K E c * v + algebraMap K E (c⁻¹ * a) * v⁻¹)) *
        (X - C (algebraMap K E c⁻¹ * v + algebraMap K E (c * a) * v⁻¹)) := by
  have hc' : algebraMap K E c ≠ 0 := (_root_.map_ne_zero _).2 hc
  -- The sum and the product of the two roots.
  have e1 : algebraMap K E c * v + algebraMap K E (c⁻¹ * a) * v⁻¹ +
      (algebraMap K E c⁻¹ * v + algebraMap K E (c * a) * v⁻¹) =
      algebraMap K E (c + c⁻¹) * (v + algebraMap K E a * v⁻¹) := by
    simp only [map_add, map_mul, map_inv₀]
    ring
  have e2 : (algebraMap K E c * v + algebraMap K E (c⁻¹ * a) * v⁻¹) *
      (algebraMap K E c⁻¹ * v + algebraMap K E (c * a) * v⁻¹) =
      (v + algebraMap K E a * v⁻¹) ^ 2 + algebraMap K E ((c - c⁻¹) ^ 2 * a) := by
    simp only [map_mul, map_inv₀, map_sub, map_pow]
    field_simp
    ring
  have e1' := congrArg C e1
  have e2' := congrArg C e2
  simp only [map_add, map_sub, map_mul, map_pow] at e1' e2'
  simp only [dicksonQuadratic_def, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, algebraMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination X * e1' - e2'

/-! ### The factorization after the substitution `y = v + a / v` -/

section Substitution

/-- The element `c v + c⁻¹ a / v` of `K(v)`. -/
private noncomputable def root (a c : K) : RatFunc K :=
  algebraMap K _ c * RatFunc.X + algebraMap K _ (c⁻¹ * a) * RatFunc.X⁻¹

/-- For `c = 1` the element `c v + c⁻¹ a / v` is `v + a / v`. -/
private theorem root_one (a : K) : root a 1 = RatFunc.X + algebraMap K _ a * RatFunc.X⁻¹ := by
  rw [root, map_one, one_mul, inv_one, one_mul]

/-- Distinct `c` give distinct `c v + c⁻¹ a / v`. -/
private theorem root_injective (a : K) : Function.Injective (root a) := fun c d h ↦ by
  refine sub_eq_zero.1 ((TauCeti.RatFunc.C_mul_X_add_C_mul_X_inv_eq_C_iff
    (d := c⁻¹ * a - d⁻¹ * a) (e := 0)).1 ?_).1
  rw [root, root, RatFunc.algebraMap_eq_C] at h
  rw [map_sub, map_sub, map_zero]
  linear_combination h

/-- The element `v + a / v` of `K(v)` is transcendental over `K`. -/
private theorem transcendental_root_one (a : K) : Transcendental K (root a 1) := by
  refine RatFunc.transcendental_of_ne_C _ fun ⟨e, he⟩ ↦ one_ne_zero
    ((TauCeti.RatFunc.C_mul_X_add_C_mul_X_inv_eq_C_iff (d := a) (e := e)).1 ?_).1
  rw [← he, root_one, RatFunc.algebraMap_eq_C, map_one, one_mul]

/-- Every `n`-th root of unity `c` gives the same value of `Dₙ` at `c v + c⁻¹ a / v`. -/
private theorem eval_dickson_root {a c : K} {n : ℕ} (hcn : c ^ n = 1) :
    (dickson 1 (algebraMap K (RatFunc K) a) n).eval (root a c) =
      (dickson 1 (algebraMap K (RatFunc K) a) n).eval (root a 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dickson_zero]
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hcn
    exact zero_ne_one hcn
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h (c : K) (hc : c ≠ 0) : algebraMap K (RatFunc K) c * RatFunc.X *
      (algebraMap K _ (c⁻¹ * a) * RatFunc.X⁻¹) = algebraMap K _ a := by
    have : algebraMap K (RatFunc K) c ≠ 0 := (_root_.map_ne_zero _).2 hc
    rw [map_mul, map_inv₀]
    field_simp
  rw [root, root, dickson_one_eval_add (h c hc), dickson_one_eval_add (h 1 one_ne_zero)]
  simp only [mul_pow, ← map_pow, inv_pow, hcn, inv_one, map_one, one_pow]

/-- The product `∏ (x - c v - c⁻¹ a / v)` over the `n = 2m + 1` powers `c = ζʲ`, grouped as
`j = 0` and the pairs `ζᵏ`, `ζ⁻ᵏ` for `1 ≤ k ≤ m`. -/
private noncomputable def rootProd (a ζ : K) (m : ℕ) : (RatFunc K)[X] :=
  (X - C (root a 1)) * ∏ k ∈ Finset.Icc 1 m, (X - C (root a (ζ ^ k))) * (X - C (root a (ζ ^ k)⁻¹))

/-- `rootProd a ζ m` is monic of degree `2m + 1`. -/
private theorem isMonicOfDegree_rootProd (a ζ : K) (m : ℕ) :
    IsMonicOfDegree (rootProd a ζ m) (2 * m + 1) := by
  have hq (k : ℕ) : IsMonicOfDegree ((X - C (root a (ζ ^ k))) * (X - C (root a (ζ ^ k)⁻¹))) 2 :=
    (isMonicOfDegree_X_sub_one _).mul (isMonicOfDegree_X_sub_one _)
  rw [rootProd, add_comm]
  refine (isMonicOfDegree_X_sub_one _).mul ⟨?_, monic_prod_of_monic _ _ fun k _ ↦ (hq k).monic⟩
  rw [natDegree_prod_of_monic _ _ fun k _ ↦ (hq k).monic]
  simp only [(hq _).natDegree_eq, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  omega

/-- If `ζ ^ (2m + 1) = 1`, then `rootProd a ζ m` vanishes at `ζʲ v + ζ⁻ʲ a / v` for
`j < 2m + 1`. -/
private theorem eval_rootProd {a ζ : K} {m j : ℕ} (hζ : ζ ^ (2 * m + 1) = 1)
    (hj : j < 2 * m + 1) : (rootProd a ζ m).eval (root a (ζ ^ j)) = 0 := by
  rw [rootProd, eval_mul, eval_prod]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [pow_zero, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  refine mul_eq_zero_of_right _ ?_
  rcases le_or_gt j m with hjm | hjm
  · refine Finset.prod_eq_zero (i := j) (Finset.mem_Icc.2 ⟨hj0, hjm⟩) ?_
    rw [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  · -- For `j > m`, `ζʲ` is the inverse of `ζ ^ (2m + 1 - j)`, with `1 ≤ 2m + 1 - j ≤ m`.
    have h : ζ ^ j * ζ ^ (2 * m + 1 - j) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hj.le, hζ]
    rw [eq_inv_of_mul_eq_one_left h]
    refine Finset.prod_eq_zero (i := 2 * m + 1 - j) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ?_
    rw [eval_mul, eval_sub (X : (RatFunc K)[X]) (C (root a (ζ ^ (2 * m + 1 - j))⁻¹)), eval_X,
      eval_C, sub_self, mul_zero]

/-- After `y = v + a / v`, the difference `Dₙ(x, a) - Dₙ(y, a)` is `rootProd a ζ m`. -/
private theorem dickson_sub_C_eval_eq_rootProd {ζ : K} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) (a : K) :
    dickson 1 (algebraMap K (RatFunc K) a) (2 * m + 1) -
        C ((dickson 1 (algebraMap K (RatFunc K) a) (2 * m + 1)).eval (root a 1)) =
      rootProd a ζ m := by
  -- Both sides are monic of degree `2m + 1` and vanish at the `2m + 1` distinct roots.
  rw [← sub_eq_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun j : Fin (2 * m + 1) ↦ root a (ζ ^ (j : ℕ)))
    (fun i j hij ↦ Fin.ext (hζ.pow_inj i.isLt j.isLt (root_injective a hij))) (fun j ↦ ?_) ?_
  · rw [eval_sub, eval_rootProd hζ.pow_eq_one j.isLt, eval_sub, eval_C, sub_zero,
      eval_dickson_root (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]), sub_self]
  · rw [Fintype.card_fin]
    exact ((isMonicOfDegree_dickson _ _ (by omega)).sub
      ((natDegree_C _).trans_lt (by omega))).natDegree_sub_lt (by omega)
      (isMonicOfDegree_rootProd a ζ m)

end Substitution

/-- **Factorization of `Dₙ(x, a) - Dₙ(y, a)`** for odd `n = 2m + 1`: if `ζ` is a primitive
`n`-th root of unity in `K`, then
`Dₙ(x, a) - Dₙ(y, a) = (x - y) ∏_{k=1}^{m} (x² - (ζᵏ + ζ⁻ᵏ) x y + y² + (ζᵏ - ζ⁻ᵏ)² a)`. -/
theorem dickson_one_sub_dickson_one_eq_prod {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ (2 * m + 1))
    (a : K) :
    (dickson 1 a (2 * m + 1)).eval₂ MvPolynomial.C (MvPolynomial.X 0) -
        (dickson 1 a (2 * m + 1)).eval₂ MvPolynomial.C (MvPolynomial.X 1) =
      (MvPolynomial.X 0 - MvPolynomial.X 1) *
        ∏ k ∈ Finset.Icc 1 m, dicksonQuadratic a (ζ ^ k) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  -- Substitute `x ↦ X`, `y ↦ v + a / v` with values in `K(v)[X]`; this is injective.
  refine algebraicIndependent_iff_injective_aeval.1
    (transcendental_root_one a).algebraicIndependent_X_C ?_
  -- The left side becomes `Dₙ(X, a) - Dₙ(v + a / v, a)`.
  have hL : MvPolynomial.aeval ![(X : (RatFunc K)[X]), C (root a 1)]
      ((dickson 1 a (2 * m + 1)).eval₂ MvPolynomial.C (MvPolynomial.X 0) -
        (dickson 1 a (2 * m + 1)).eval₂ MvPolynomial.C (MvPolynomial.X 1)) =
      dickson 1 (algebraMap K (RatFunc K) a) (2 * m + 1) -
        C ((dickson 1 (algebraMap K (RatFunc K) a) (2 * m + 1)).eval (root a 1)) := by
    have e (x : MvPolynomial (Fin 2) K) :
        (dickson 1 a (2 * m + 1)).eval₂ MvPolynomial.C x = aeval x (dickson 1 a (2 * m + 1)) := by
      rw [aeval_def, MvPolynomial.algebraMap_eq]
    rw [map_sub, e, e, ← aeval_algHom_apply, ← aeval_algHom_apply, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      aeval_X_left_eq_map, map_dickson, ← algebraMap_eq, aeval_algebraMap_apply, algebraMap_eq,
      aeval_def, ← eval_map, map_dickson]
  -- The right side becomes `rootProd a ζ m`, by `aeval_dicksonQuadratic`.
  have hR : MvPolynomial.aeval ![(X : (RatFunc K)[X]), C (root a 1)]
      ((MvPolynomial.X 0 - MvPolynomial.X 1) *
        ∏ k ∈ Finset.Icc 1 m, dicksonQuadratic a (ζ ^ k)) = rootProd a ζ m := by
    rw [rootProd, map_mul, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_prod,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
    rw [root_one, aeval_dicksonQuadratic RatFunc.X_ne_zero a (pow_ne_zero k hζ0), root,
      root, inv_inv]
  rw [hL, hR, dickson_sub_C_eval_eq_rootProd hζ]

/-- The separated difference of the Dickson polynomial `Dₙ(x, a)`, `n = 2m + 1`, is the product
of the quadratics `dicksonQuadratic a (ζᵏ)`, `1 ≤ k ≤ m`, for a primitive `n`-th root of unity
`ζ` in `K`. -/
theorem separatedDifference_dickson_one {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ (2 * m + 1))
    (a : K) :
    separatedDifference (dickson 1 a (2 * m + 1)) =
      ∏ k ∈ Finset.Icc 1 m, dicksonQuadratic a (ζ ^ k) := by
  rw [separatedDifference_eq_iff, mul_comm]
  exact (dickson_one_sub_dickson_one_eq_prod hζ a).symm

end Polynomial
