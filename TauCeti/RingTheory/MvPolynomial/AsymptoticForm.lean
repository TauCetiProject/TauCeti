/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.RingTheory.MvPolynomial.FlatnessVector
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor
public import TauCeti.RingTheory.MvPolynomial.SecondFundamentalForm
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Matrix.CrossProduct
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
import TauCeti.RingTheory.MvPolynomial.ZeroLocus

/-!
# Asymptotic forms of a polynomial in three variables

Let `P` be a polynomial in three variables with gradient `N = ∇P` and Hessian matrix `H`. For an
index `i` let `j < k` be the two other indices; in Lean they are `i.succAbove 0` and
`i.succAbove 1`. At a point `p` where `Nᵢ(p) ≠ 0`, the vectors `eⱼ ⨯₃ N(p)` and `eₖ ⨯₃ N(p)` form a
basis of the tangent space of `P` at `p` (`MvPolynomial.tangentSpaceBasis`). The vector fields
`uⱼ = eⱼ ⨯₃ N` and `uₖ = eₖ ⨯₃ N` have polynomial components, so they describe the tangent
directions at all these points at once.

The *asymptotic form* `gₛ` of order `s` in the chart `i` is the Taylor form of order `s` of `P` in
the direction `α₀ uⱼ + α₁ uₖ`: a binary form of degree `s` in `α₀, α₁` whose coefficients are
polynomials in the point. Here `g₀ = P` and `g₁ = 0`, and `2 g₂` is the second fundamental form of
`P` in the basis `uⱼ, uₖ`. The *asymptotic discriminant* `Δᵢ` is the discriminant `b² - a c` of
`2 g₂ = a α₀² + 2 b α₀ α₁ + c α₁²`, and it detects the degeneracy of the second fundamental form.
The line through `p` in the direction `α₀ uⱼ(p) + α₁ uₖ(p)` lies in the zero set of `P` exactly when
all the forms `gₛ` vanish at `(p, α)`. So the asymptotic forms reduce the search for lines in a
surface to common zeros of binary forms.

For an irreducible `P` over an algebraically closed field with `2 ≠ 0`, the polynomial `Nᵢ Δᵢ` is
not divisible by `P` exactly when the second fundamental form is nondegenerate at some point of the
zero set with `Nᵢ ≠ 0`. This fails for a cylinder: if a constant vector `u ≠ 0` is orthogonal to the
gradient, then `Δᵢ = 0`.

## Main definitions

* `MvPolynomial.asymptoticForm P i s`: the asymptotic form `gₛ` of order `s` in the chart `i`.
* `MvPolynomial.asymptoticCoeff P m n`: the polynomial `(eₘ ⨯₃ N) ⬝ᵥ H *ᵥ (eₙ ⨯₃ N)`.
* `MvPolynomial.asymptoticDiscriminant P i`: the discriminant `Δᵢ`.

## Main results

* `MvPolynomial.asymptoticForm_zero`, `MvPolynomial.asymptoticForm_one`,
  `MvPolynomial.two_smul_asymptoticForm_two`: the asymptotic forms of order at most two.
* `MvPolynomial.asymptoticCoeff_eq_neg_flatnessVector`: the coefficients of `2 g₂` are, up to sign,
  flatness polynomials of `P`.
* `MvPolynomial.totalDegree_asymptoticCoeff_le`,
  `MvPolynomial.totalDegree_asymptoticDiscriminant_le`:
  the coefficients of `2 g₂` have total degree at most `3 deg P - 4`, and `Δᵢ` has total degree at
  most `6 deg P - 8`.
* `MvPolynomial.secondFundamentalForm_sum_smul_tangentSpaceBasis`,
  `MvPolynomial.radical_secondFundamentalForm_eq_bot_iff`: at a point `p` with `Nᵢ(p) ≠ 0`, the
  second fundamental form in the basis `uⱼ(p), uₖ(p)` is the value of `2 g₂` at `p`, and if `2 ≠ 0`
  it is nondegenerate exactly when `Δᵢ(p) ≠ 0`.
* `MvPolynomial.isAsymptotic_iff_exists_asymptoticForm_two`: at such a point the asymptotic vectors
  are the vectors `α₀ uⱼ(p) + α₁ uₖ(p)` with `α ≠ 0` a zero of `2 g₂` at `p`.
* `MvPolynomial.line_subset_zeroLocus_iff_forall_asymptoticForm`: over an infinite field, the line
  through `p` in the direction `α₀ uⱼ(p) + α₁ uₖ(p)` lies in the zero set of `P` exactly when every
  asymptotic form vanishes at `(p, α)`.
* `MvPolynomial.asymptoticDiscriminant_eq_neg_mul`: `Δᵢ = -(Nᵢ² (N ⬝ᵥ adj H *ᵥ N))`.
* `MvPolynomial.asymptoticDiscriminant_eq_zero_of_dotProduct_eq_zero`: `Δᵢ = 0` if some nonzero
  constant vector is orthogonal to the gradient of `P`.

## References

* L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*, Ann. of Math.
  181 (2015), 155–190, arXiv:1011.4105, §4.
* L. Guth, *The Polynomial Method*, lecture notes for MIT course 18.S997 (2012), lecture *From local
  to global*.
-/

public section

open Matrix Module TauCeti

namespace MvPolynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- The asymptotic form of order `s` of `P` in the chart `i`: the Taylor form of order `s` of `P` in
the direction `α₀ (eⱼ ⨯₃ ∇P) + α₁ (eₖ ⨯₃ ∇P)`, where `j < k` are the indices other than `i` and
`α₀, α₁` are the two variables. Its coefficients are polynomials in the point. -/
noncomputable def asymptoticForm (P : MvPolynomial (Fin 3) R) (i : Fin 3) (s : ℕ) :
    MvPolynomial (Fin 2) (MvPolynomial (Fin 3) R) :=
  aeval (fun m ↦ ∑ a, C ((Pi.single (i.succAbove a) 1 ⨯₃ polyGradient P) m) * X a) (taylorForm P s)

/-- The defining formula of the asymptotic forms. -/
theorem asymptoticForm_def (P : MvPolynomial (Fin 3) R) (i : Fin 3) (s : ℕ) :
    asymptoticForm P i s =
      aeval (fun m ↦ ∑ a, C ((Pi.single (i.succAbove a) 1 ⨯₃ polyGradient P) m) * X a)
        (taylorForm P s) := (rfl)

/-- The coefficient `(eₘ ⨯₃ N) ⬝ᵥ H *ᵥ (eₙ ⨯₃ N)` of the second fundamental form of `P` in the
vector fields `eₘ ⨯₃ N`, where `N` is the gradient and `H` the Hessian matrix of `P`. -/
noncomputable def asymptoticCoeff (P : MvPolynomial (Fin 3) R) (m n : Fin 3) :
    MvPolynomial (Fin 3) R :=
  (Pi.single m 1 ⨯₃ polyGradient P) ⬝ᵥ hessian pderiv P *ᵥ (Pi.single n 1 ⨯₃ polyGradient P)

/-- The defining formula of the coefficients of the second fundamental form. -/
theorem asymptoticCoeff_def (P : MvPolynomial (Fin 3) R) (m n : Fin 3) :
    asymptoticCoeff P m n =
      (Pi.single m 1 ⨯₃ polyGradient P) ⬝ᵥ hessian pderiv P *ᵥ (Pi.single n 1 ⨯₃ polyGradient P) :=
  (rfl)

/-- The coefficients of the second fundamental form are, up to sign, the flatness polynomials of
`P`, the components of `MvPolynomial.flatnessVector`. -/
theorem asymptoticCoeff_eq_neg_flatnessVector (P : MvPolynomial (Fin 3) R) (m n : Fin 3) :
    asymptoticCoeff P m n = -flatnessVector P n m := by
  rw [asymptoticCoeff_def, dotProduct_comm, dotProduct_cross_eq_neg, single_one_dotProduct,
    flatnessVector_def]

/-- The discriminant `b² - a c` of the second fundamental form `a α₀² + 2 b α₀ α₁ + c α₁²` of `P` in
the chart `i`. -/
noncomputable def asymptoticDiscriminant (P : MvPolynomial (Fin 3) R) (i : Fin 3) :
    MvPolynomial (Fin 3) R :=
  asymptoticCoeff P (i.succAbove 0) (i.succAbove 1) ^ 2 -
    asymptoticCoeff P (i.succAbove 0) (i.succAbove 0) *
      asymptoticCoeff P (i.succAbove 1) (i.succAbove 1)

/-- The defining formula of the asymptotic discriminant. -/
theorem asymptoticDiscriminant_def (P : MvPolynomial (Fin 3) R) (i : Fin 3) :
    asymptoticDiscriminant P i =
      asymptoticCoeff P (i.succAbove 0) (i.succAbove 1) ^ 2 -
        asymptoticCoeff P (i.succAbove 0) (i.succAbove 0) *
          asymptoticCoeff P (i.succAbove 1) (i.succAbove 1) := (rfl)

/-- The asymptotic form of order `s` is homogeneous of degree `s`. -/
theorem isHomogeneous_asymptoticForm (P : MvPolynomial (Fin 3) R) (i : Fin 3) (s : ℕ) :
    (asymptoticForm P i s).IsHomogeneous s := by
  simpa [asymptoticForm_def] using (isHomogeneous_taylorForm P s).aeval
    (fun m ↦ ∑ a, C ((Pi.single (i.succAbove a) 1 ⨯₃ polyGradient P) m) * X a)
    fun m ↦ IsHomogeneous.sum _ _ _ fun a _ ↦ (isHomogeneous_X _ a).C_mul _

/-- The asymptotic forms of order above the total degree vanish. -/
theorem asymptoticForm_eq_zero_of_totalDegree_lt {P : MvPolynomial (Fin 3) R} {s : ℕ}
    (h : P.totalDegree < s) (i : Fin 3) : asymptoticForm P i s = 0 := by
  rw [asymptoticForm_def, taylorForm_eq_zero_of_totalDegree_lt h, map_zero]

/-- The asymptotic form of order `0` is `P`. -/
@[simp]
theorem asymptoticForm_zero (P : MvPolynomial (Fin 3) R) (i : Fin 3) :
    asymptoticForm P i 0 = C P := by
  simp [asymptoticForm_def]

/-- The asymptotic form of order `1` vanishes, since the vectors `eⱼ ⨯₃ ∇P` are orthogonal to the
gradient. -/
@[simp]
theorem asymptoticForm_one (P : MvPolynomial (Fin 3) R) (i : Fin 3) :
    asymptoticForm P i 1 = 0 := by
  have h (a : Fin 2) : ∑ m, pderiv m P * (Pi.single (i.succAbove a) 1 ⨯₃ polyGradient P) m = 0 := by
    simpa [dotProduct] using dot_cross_self (Pi.single (i.succAbove a) 1) (polyGradient P)
  simp only [asymptoticForm_def, taylorForm_one, map_sum, map_mul, aeval_X, algHom_C,
    algebraMap_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← C_mul, ← Finset.sum_mul, ← map_sum, h, map_zero, zero_mul,
    Finset.sum_const_zero]

/-- The coefficients of the second fundamental form are symmetric. -/
theorem asymptoticCoeff_comm (P : MvPolynomial (Fin 3) R) (m n : Fin 3) :
    asymptoticCoeff P m n = asymptoticCoeff P n m := by
  rw [asymptoticCoeff_def, asymptoticCoeff_def, (isSymm_hessian_pderiv P).dotProduct_mulVec_comm]

/-- Twice the asymptotic form of order `2` is the binary quadratic form `a α₀² + 2 b α₀ α₁ + c α₁²`
with the coefficients `MvPolynomial.asymptoticCoeff`. -/
theorem two_smul_asymptoticForm_two (P : MvPolynomial (Fin 3) R) (i : Fin 3) :
    2 • asymptoticForm P i 2 =
      C (asymptoticCoeff P (i.succAbove 0) (i.succAbove 0)) * X 0 ^ 2 +
        2 * C (asymptoticCoeff P (i.succAbove 0) (i.succAbove 1)) * X 0 * X 1 +
        C (asymptoticCoeff P (i.succAbove 1) (i.succAbove 1)) * X 1 ^ 2 := by
  have h : 2 • asymptoticForm P i 2 = ∑ a, ∑ b,
      C (asymptoticCoeff P (i.succAbove a) (i.succAbove b)) * (X a * X b) := by
    rw [asymptoticForm_def, ← map_nsmul, two_smul_taylorForm_two]
    simp only [asymptoticCoeff_def, ← hessian_apply, dotProduct, mulVec, map_mul, aeval_X,
      algHom_C, algebraMap_eq, Fin.sum_univ_two, Fin.sum_univ_three, map_add]
    ring
  rw [h, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    asymptoticCoeff_comm P (i.succAbove 1) (i.succAbove 0)]
  ring

/-- The value of the asymptotic form of order `s` at `α`, with the coefficients mapped by a ring
homomorphism `f`, is the value of the Taylor form of order `s` in the direction
`α₀ (eⱼ ⨯₃ f(∇P)) + α₁ (eₖ ⨯₃ f(∇P))`. For `f = eval p` this is the value at the point `p`. -/
@[simp]
theorem eval₂_asymptoticForm {S : Type*} [CommRing S] (f : MvPolynomial (Fin 3) R →+* S)
    (P : MvPolynomial (Fin 3) R) (i : Fin 3) (s : ℕ) (α : Fin 2 → S) :
    eval₂ f α (asymptoticForm P i s) =
      eval₂ f (∑ a, α a • (Pi.single (i.succAbove a) 1 ⨯₃ (f ∘ polyGradient P)))
        (taylorForm P s) := by
  have h (a : Fin 2) (m : Fin 3) :
      f ((Pi.single (i.succAbove a) 1 ⨯₃ polyGradient P) m) =
        (Pi.single (i.succAbove a) 1 ⨯₃ (f ∘ polyGradient P)) m := by
    rw [← RingHom.map_single_cross, Function.comp_apply]
  rw [asymptoticForm_def, ← coe_eval₂Hom, map_aeval, algebraMap_eq, eval₂Hom_comp_C, coe_eval₂Hom]
  congr 1
  ext1 m
  simp [h, Finset.sum_apply, mul_comm]

/-- The image of a coefficient of the second fundamental form under a ring homomorphism `f`, such as
the evaluation at a point, is given by the same formula in the images under `f` of the gradient and
the Hessian matrix. -/
theorem map_asymptoticCoeff {S : Type*} [CommRing S] (f : MvPolynomial (Fin 3) R →+* S)
    (P : MvPolynomial (Fin 3) R) (m n : Fin 3) :
    f (asymptoticCoeff P m n) =
      (Pi.single m 1 ⨯₃ (f ∘ polyGradient P)) ⬝ᵥ
        (hessian pderiv P).map f *ᵥ (Pi.single n 1 ⨯₃ (f ∘ polyGradient P)) := by
  rw [asymptoticCoeff_def, RingHom.map_dotProduct, ← RingHom.map_single_cross,
    ← RingHom.map_single_cross]
  congr 1
  exact funext (RingHom.map_mulVec _ _ _)

/-- The coefficients of the second fundamental form have total degree at most `3 deg P - 4`. -/
theorem totalDegree_asymptoticCoeff_le (P : MvPolynomial (Fin 3) R) (m n : Fin 3) :
    (asymptoticCoeff P m n).totalDegree ≤ 3 * P.totalDegree - 4 := by
  rw [asymptoticCoeff_eq_neg_flatnessVector, totalDegree_neg]
  exact totalDegree_flatnessVector_apply_le P n m

/-- The asymptotic discriminant has total degree at most `6 deg P - 8`. -/
theorem totalDegree_asymptoticDiscriminant_le (P : MvPolynomial (Fin 3) R) (i : Fin 3) :
    (asymptoticDiscriminant P i).totalDegree ≤ 6 * P.totalDegree - 8 := by
  have h (m n m' n' : Fin 3) : (asymptoticCoeff P m n * asymptoticCoeff P m' n').totalDegree ≤
      6 * P.totalDegree - 8 := by
    have h₁ := totalDegree_asymptoticCoeff_le P m n
    have h₂ := totalDegree_asymptoticCoeff_le P m' n'
    have := totalDegree_mul (asymptoticCoeff P m n) (asymptoticCoeff P m' n')
    omega
  rw [asymptoticDiscriminant_def, sq]
  exact (totalDegree_sub _ _).trans (max_le (h _ _ _ _) (h _ _ _ _))

/-- The asymptotic discriminant in the chart `i` is `-(Nᵢ² (N ⬝ᵥ adj H *ᵥ N))`, for `N` the gradient
and `H` the Hessian matrix of `P`: up to the factor `-Nᵢ²`, it does not depend on the chart. -/
theorem asymptoticDiscriminant_eq_neg_mul (P : MvPolynomial (Fin 3) R) (i : Fin 3) :
    asymptoticDiscriminant P i =
      -(pderiv i P ^ 2 * (polyGradient P ⬝ᵥ (hessian pderiv P).adjugate *ᵥ polyGradient P)) := by
  have h : (Pi.single (i.succAbove 0) 1 ⬝ᵥ Pi.single (i.succAbove 1) 1 ⨯₃ polyGradient P) ^ 2 =
      pderiv i P ^ 2 := by
    rw [single_one_dotProduct, ← polyGradient_apply]
    fin_cases i <;> simp [cross_apply, Fin.succAbove]
  rw [asymptoticDiscriminant_def, sq]
  nth_rw 2 [asymptoticCoeff_comm]
  rw [← h, ← cross_dotProduct_mulVec_cross_mul_sub_mul, neg_sub]
  simp only [asymptoticCoeff_def]

/-- If a nonzero constant vector `u` is orthogonal to the gradient of `P`, as for a cylinder in the
direction `u`, then every asymptotic discriminant of `P` vanishes. -/
theorem asymptoticDiscriminant_eq_zero_of_dotProduct_eq_zero [IsDomain R]
    {P : MvPolynomial (Fin 3) R} {u : Fin 3 → R} (hu : u ≠ 0)
    (h : (C ∘ u) ⬝ᵥ polyGradient P = 0) (i : Fin 3) : asymptoticDiscriminant P i = 0 := by
  have hu' : (C ∘ u : Fin 3 → MvPolynomial (Fin 3) R) ≠ 0 := by
    simpa [Function.comp_def, funext_iff] using (C_injective (Fin 3) R).comp_left.ne hu
  -- Differentiating `u ⬝ᵥ ∇P = 0` shows that `u` lies in the kernel of the Hessian matrix.
  have hH : hessian pderiv P *ᵥ (C ∘ u) = 0 := by
    ext1 a
    have := congrArg (pderiv a) h
    simpa [dotProduct, mulVec, mul_comm] using this
  -- So `u` lies in the kernel of `H + N Nᵀ`, and both matrices have determinant `0`.
  have h₁ := exists_mulVec_eq_zero_iff.1 ⟨_, hu', hH⟩
  have h₂ : (hessian pderiv P + vecMulVec (polyGradient P) (polyGradient P)).det = 0 :=
    exists_mulVec_eq_zero_iff.1 ⟨_, hu', by
      rw [add_mulVec, hH, vecMulVec_mulVec, dotProduct_comm, h]; simp⟩
  rw [det_add_vecMulVec, h₁, zero_add] at h₂
  rw [asymptoticDiscriminant_eq_neg_mul, h₂, mul_zero, neg_zero]

end CommRing

section Field

variable {K : Type*} [Field K] {P : MvPolynomial (Fin 3) K} {p : Fin 3 → K} {i : Fin 3}

/-- The second fundamental form at `p`, in the basis `eⱼ ⨯₃ ∇P(p), eₖ ⨯₃ ∇P(p)` of the tangent
space, is the value at `p` of twice the asymptotic form of order `2`. -/
theorem secondFundamentalForm_sum_smul_tangentSpaceBasis (hp : eval p (pderiv i P) ≠ 0)
    (α : Fin 2 → K) :
    secondFundamentalForm P p (∑ a, α a • tangentSpaceBasis hp a) =
      eval₂ (eval p) α (2 • asymptoticForm P i 2) := by
  rw [two_nsmul, eval₂_add, eval₂_asymptoticForm, ← eval₂_add, ← two_nsmul, two_smul_taylorForm_two,
    secondFundamentalForm_apply_eq_sum_sum]
  simp [eval₂_sum]

/-- If `2 ≠ 0` in `K`, the second fundamental form of `P` at a point `p` where the component `i` of
the gradient is nonzero is nondegenerate exactly when the asymptotic discriminant in the chart `i`
does not vanish at `p`. -/
theorem radical_secondFundamentalForm_eq_bot_iff [NeZero (2 : K)]
    (hp : eval p (pderiv i P) ≠ 0) :
    (secondFundamentalForm P p).radical = ⊥ ↔ eval p (asymptoticDiscriminant P i) ≠ 0 := by
  let := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  let b := tangentSpaceBasis hp
  have hQ (x y : K) : secondFundamentalForm P p (x • b 0 + y • b 1) =
      eval p (asymptoticCoeff P (i.succAbove 0) (i.succAbove 0)) * x ^ 2 +
        2 * eval p (asymptoticCoeff P (i.succAbove 0) (i.succAbove 1)) * x * y +
        eval p (asymptoticCoeff P (i.succAbove 1) (i.succAbove 1)) * y ^ 2 := by
    have := secondFundamentalForm_sum_smul_tangentSpaceBasis hp ![x, y]
    rw [two_smul_asymptoticForm_two] at this
    simpa only [Fin.sum_univ_two, cons_val_zero, cons_val_one, eval₂_add, eval₂_mul, eval₂_pow,
      eval₂_C, eval₂_X, eval₂_ofNat] using this
  have h₀ : secondFundamentalForm P p (b 0) =
      eval p (asymptoticCoeff P (i.succAbove 0) (i.succAbove 0)) := by simpa using hQ 1 0
  have h₁ : secondFundamentalForm P p (b 1) =
      eval p (asymptoticCoeff P (i.succAbove 1) (i.succAbove 1)) := by simpa using hQ 0 1
  have h₀₁ : QuadraticMap.polar (secondFundamentalForm P p) (b 0) (b 1) =
      2 * eval p (asymptoticCoeff P (i.succAbove 0) (i.succAbove 1)) := by
    have := hQ 1 1
    rw [one_smul, one_smul] at this
    rw [QuadraticMap.polar, this, h₀, h₁]
    ring
  -- In this basis the polar form has the matrix `!![2 a, 2 b; 2 b, 2 c]`, of determinant `-4 Δᵢ`.
  have hdet : QuadraticForm.polarDiscr (secondFundamentalForm P p) b =
      -(2 * 2 * eval p (asymptoticDiscriminant P i)) := by
    rw [QuadraticForm.polarDiscr_fin_two, h₀, h₁, h₀₁, discrim, asymptoticDiscriminant_def, map_sub,
      map_mul, map_pow]
    ring
  rw [← QuadraticMap.nondegenerate_iff_radical_eq_bot, ← QuadraticMap.nondegenerate_polar_iff]
  refine (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).trans ?_
  rw [← QuadraticForm.polarDiscr_def, hdet, neg_ne_zero, mul_ne_zero_iff_left]
  exact mul_ne_zero two_ne_zero two_ne_zero

/-- At a point `p` where the component `i` of the gradient is nonzero, the asymptotic vectors are
the vectors `α₀ (eⱼ ⨯₃ ∇P(p)) + α₁ (eₖ ⨯₃ ∇P(p))` for the nonzero zeros `α` of twice the asymptotic
form of order `2` at `p`. -/
theorem isAsymptotic_iff_exists_asymptoticForm_two (hp : eval p (pderiv i P) ≠ 0) {v : Fin 3 → K} :
    IsAsymptotic P p v ↔ ∃ α : Fin 2 → K, α ≠ 0 ∧
      eval₂ (eval p) α (2 • asymptoticForm P i 2) = 0 ∧
        ∑ a, α a • (Pi.single (i.succAbove a) 1 ⨯₃ (eval p ∘ polyGradient P)) = v := by
  have hcoe (α : Fin 2 → K) : ((∑ a, α a • tangentSpaceBasis hp a : tangentSpace P p) : Fin 3 → K) =
      ∑ a, α a • (Pi.single (i.succAbove a) 1 ⨯₃ (eval p ∘ polyGradient P)) := by simp
  constructor
  · rintro ⟨hv, hvT, hII⟩
    have hsum := (tangentSpaceBasis hp).sum_equivFun ⟨v, hvT⟩
    refine ⟨(tangentSpaceBasis hp).equivFun ⟨v, hvT⟩, ?_, ?_, ?_⟩
    · simpa [← Subtype.coe_ne_coe] using hv
    · rw [← secondFundamentalForm_sum_smul_tangentSpaceBasis hp, hsum, hII]
    · rw [← hcoe, hsum]
  · rintro ⟨α, hα, hII, rfl⟩
    rw [← hcoe]
    refine ⟨?_, Subtype.property _, ?_⟩
    · rwa [Ne, ZeroMemClass.coe_eq_zero, ← (tangentSpaceBasis hp).equivFun_symm_apply,
        LinearEquiv.map_eq_zero_iff]
    · rwa [Subtype.coe_eta, secondFundamentalForm_sum_smul_tangentSpaceBasis]

/-- Over an infinite field, the line through `p` in the direction
`α₀ (eⱼ ⨯₃ ∇P(p)) + α₁ (eₖ ⨯₃ ∇P(p))` lies in the zero set of `P` exactly when every asymptotic form
of `P` vanishes at `(p, α)`. -/
theorem line_subset_zeroLocus_iff_forall_asymptoticForm [Infinite K] (P : MvPolynomial (Fin 3) K)
    (i : Fin 3) (p : Fin 3 → K) (α : Fin 2 → K) :
    (AffineSubspace.mk' p
        (K ∙ ∑ a, α a • (Pi.single (i.succAbove a) 1 ⨯₃ (eval p ∘ polyGradient P))) :
      Set (Fin 3 → K)) ⊆ zeroLocus K (Ideal.span {P}) ↔
      ∀ s, eval₂ (eval p) α (asymptoticForm P i s) = 0 := by
  simp only [line_subset_zeroLocus_iff, aeval_C_add_C_mul_X_eq_zero_iff_forall_taylorForm,
    eval₂_asymptoticForm]

end Field

end MvPolynomial
