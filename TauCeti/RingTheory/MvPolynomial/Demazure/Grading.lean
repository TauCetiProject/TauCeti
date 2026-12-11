/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Basic
public import TauCeti.RingTheory.MvPolynomial.Demazure.Perm
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Degrees of polynomial Demazure operators

Divided differences are homogeneous operators of degree minus the common weight of the two
transposed variables. In particular, when every variable has degree two, they have degree
minus two, as required for the graded polynomial action of the nilHecke algebra.

`TauCeti.weightedHomogeneousComponent_demazure` describes this degree shift on every polynomial,
not just on homogeneous inputs. The weights may lie in any cancellative commutative additive
monoid, including the integers; the transposed variables must have equal weight. The ordinary
homogeneous-component formula also gives a bound on total degree.

The divided difference `∂_w` of a permutation lowers degree by the Coxeter length of `w`
(`TauCeti.homogeneousComponent_demazurePerm`). Consequently, it maps the `(k + ℓ(w))`-th power of
the ideal of the variables into the `k`-th power (`TauCeti.demazurePerm_mem_pow_idealOfVars`).

All results hold over arbitrary commutative rings, including rings with zero divisors.
Cancellation uses regularity of the difference of distinct variables, following the argument
for `SymmetricAlgebra.dividedDifference_mem_homogeneousSubmodule` with weighted gradings.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the grading of the nilHecke polynomial action.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R σ : Type*} [CommRing R] [DecidableEq σ] {i j : σ}

section Weighted

variable {Γ : Type*} [AddCancelCommMonoid Γ] {w : σ → Γ}

/-- A divided difference lowers weight by the common weight of the transposed variables. -/
theorem demazure_isWeightedHomogeneous (h : i ≠ j) (hw : w i = w j) {d : Γ}
    {f : MvPolynomial σ R} (hf : f.IsWeightedHomogeneous w (w i + d)) :
    (demazure R h f).IsWeightedHomogeneous w d := by
  classical
  let := weightedGradedAlgebra R w
  have hX : (X i - X j : MvPolynomial σ R).IsWeightedHomogeneous w (w i) :=
    (isWeightedHomogeneous_X R w i).sub (hw ▸ isWeightedHomogeneous_X R w j)
  apply GradedAlgebra.mem_of_mul_mem_add_of_mem_nonZeroDivisorsLeft
    (weightedHomogeneousSubmodule R w) hX
    (isRegular_X_sub_X (R := R) h).left.mem_nonZeroDivisorsLeft
  rw [X_sub_X_mul_demazure, rename_eq_aeval]
  exact hf.sub (hf.aeval fun t ↦ by
    simpa only [Function.comp_apply, Equiv.apply_swap_eq_self hw t] using
      isWeightedHomogeneous_X R w (Equiv.swap i j t))

/-- Taking a homogeneous component after a divided difference is the divided difference of
the component one variable-weight higher. This also applies to integer gradings. -/
theorem weightedHomogeneousComponent_demazure (h : i ≠ j) (hw : w i = w j)
    (d : Γ) (f : MvPolynomial σ R) :
    weightedHomogeneousComponent w d (demazure R h f) =
      demazure R h (weightedHomogeneousComponent w (w i + d) f) := by
  classical
  let := weightedGradedAlgebra R w
  have hX : (X i - X j : MvPolynomial σ R).IsWeightedHomogeneous w (w i) :=
    (isWeightedHomogeneous_X R w i).sub (hw ▸ isWeightedHomogeneous_X R w j)
  have hmul := DirectSum.coe_decompose_mul_add_of_left_mem
    (weightedHomogeneousSubmodule R w) (b := demazure R h f) (j := d) hX
  simp only [coe_decompose_weightedHomogeneousSubmodule] at hmul
  have hrename := weightedHomogeneousComponent_aeval (w := w)
    (g := (X ∘ Equiv.swap i j : σ → MvPolynomial σ R))
    (fun t ↦ by simpa only [Function.comp_apply, Equiv.apply_swap_eq_self hw t] using
      isWeightedHomogeneous_X R w (Equiv.swap i j t)) f (w i + d)
  simp only [← rename_eq_aeval] at hrename
  apply (isRegular_X_sub_X (R := R) h).left
  dsimp only
  rw [← hmul, X_sub_X_mul_demazure, map_sub, hrename, X_sub_X_mul_demazure]

end Weighted

/-- For the ordinary total-degree grading, divided differences lower components by one. -/
theorem homogeneousComponent_demazure (h : i ≠ j) (d : ℕ) (f : MvPolynomial σ R) :
    homogeneousComponent d (demazure R h f) =
      demazure R h (homogeneousComponent (d + 1) f) := by
  simpa only [homogeneousComponent, Pi.one_apply, add_comm 1 d] using
    weightedHomogeneousComponent_demazure h (w := (1 : σ → ℕ)) rfl d f

/-- A divided difference of a homogeneous polynomial of degree `d + 1` is homogeneous of
degree `d`. -/
theorem demazure_isHomogeneous (h : i ≠ j) {d : ℕ} {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous (d + 1)) : (demazure R h f).IsHomogeneous d := by
  simpa only [homogeneousComponent_demazure, homogeneousComponent_eq_self hf] using
    homogeneousComponent_isHomogeneous d (demazure R h f)

/-- A nonzero divided difference has strictly smaller total degree than its input. -/
theorem totalDegree_demazure_lt (h : i ≠ j) {f : MvPolynomial σ R}
    (hf : demazure R h f ≠ 0) : (demazure R h f).totalDegree < f.totalDegree := by
  by_contra! hle
  have he := homogeneousComponent_demazure h (demazure R h f).totalDegree f
  rw [homogeneousComponent_eq_zero (φ := f)
    (n := (demazure R h f).totalDegree + 1) (by omega), map_zero] at he
  exact homogeneousComponent_totalDegree_ne_zero _ hf he

/-- Divided differences lower total degree by at least one, with truncated subtraction
accounting for constants and zero outputs. -/
theorem totalDegree_demazure_le (h : i ≠ j) (f : MvPolynomial σ R) :
    (demazure R h f).totalDegree ≤ f.totalDegree - 1 := by
  by_cases hf : demazure R h f = 0
  · simp [hf]
  · have := totalDegree_demazure_lt h hf
    omega

section Perm

open BraidGroup

variable {n : ℕ}

variable (R) in
/-- Along any word in the adjacent divided differences, the homogeneous component of degree `d`
of the output is the word applied to the component of degree `d` plus the word length. -/
private theorem homogeneousComponent_list_prod_map_demazureSymmetric (ω : List (Fin (n - 1)))
    (d : ℕ) (f : MvPolynomial (Fin n) R) :
    homogeneousComponent d
        ((ω.map fun t ↦ demazureSymmetric R (strand_ne_strandSucc t)).prod f) =
      (ω.map fun t ↦ demazureSymmetric R (strand_ne_strandSucc t)).prod
        (homogeneousComponent (d + ω.length) f) := by
  induction ω generalizing d with
  | nil => simp
  | cons t ω ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, demazureSymmetric_apply,
      homogeneousComponent_demazure, ih, List.length_cons]
    rw [add_right_comm, add_assoc]

/-- **Divided differences of permutations are homogeneous of degree minus the length.** The
homogeneous component of degree `d` of `∂_w f` is `∂_w` applied to the component of `f` of degree
`d + ℓ(w)`. -/
theorem homogeneousComponent_demazurePerm (w : Equiv.Perm (Fin n)) (d : ℕ)
    (f : MvPolynomial (Fin n) R) :
    homogeneousComponent d (demazurePerm R w f) =
      demazurePerm R w (homogeneousComponent (d + (permCoxeterSystem n).length w) f) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [demazurePerm_wordProd R hω, hω.eq]
  exact homogeneousComponent_list_prod_map_demazureSymmetric R ω d f

/-- The divided difference `∂_w` of a permutation maps the `(k + ℓ(w))`-th power of the ideal of
the variables into its `k`-th power. In particular, for `k = 1`, `∂_w f` has zero constant
coefficient whenever every monomial of `f` has degree greater than `ℓ(w)`. -/
theorem demazurePerm_mem_pow_idealOfVars (w : Equiv.Perm (Fin n)) {k : ℕ}
    {f : MvPolynomial (Fin n) R}
    (hf : f ∈ idealOfVars (Fin n) R ^ (k + (permCoxeterSystem n).length w)) :
    demazurePerm R w f ∈ idealOfVars (Fin n) R ^ k := by
  rw [mem_pow_idealOfVars_iff'] at hf ⊢
  intro x hx
  have hzero : homogeneousComponent (x.degree + (permCoxeterSystem n).length w) f = 0 :=
    homogeneousComponent_eq_zero' _ _ fun y hy hdeg ↦
      (mem_support_iff.mp hy) (hf y (by omega))
  have hcoeff := coeff_homogeneousComponent x.degree (demazurePerm R w f) x
  rw [ite_eq_left rfl, homogeneousComponent_demazurePerm, hzero, map_zero] at hcoeff
  simpa using hcoeff.symm

end Perm

end TauCeti
