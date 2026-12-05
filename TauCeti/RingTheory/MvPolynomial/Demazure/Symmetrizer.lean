/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Perm
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Symmetrizer
import TauCeti.GroupTheory.Perm.LongestElement
import TauCeti.RingTheory.MvPolynomial.DifferenceLocalization
import Mathlib.Tactic.LinearCombination

/-!
# The longest divided difference is the symmetrizer

The divided difference `∂_(w₀)` of the longest permutation `w₀ = Fin.revPerm` of `Fin n` is the
polynomial symmetrizer `f ↦ (∑_w sign(w) w(f)) / ∏_(i < j) (X i - X j)`. Over an arbitrary
commutative ring this is stated without division,

`∏_(i < j) (X i - X j) * ∂_(w₀) f = ∑_w sign(w) w(f)`,

in `TauCeti.alternant_mul_demazurePerm_revPerm`, and as the equality of `∂_(w₀)` with
`TauCeti.symmetrizer` in `TauCeti.demazurePerm_revPerm_apply`. Thus the symmetrizer is computed
by any reduced word of adjacent divided differences, and the properties of `TauCeti.symmetrizer`
proved in its own module (antisymmetry in the input, symmetric values) apply to `∂_(w₀)`.

The proof expands a product of adjacent divided differences in the localization at the variable
differences as a combination `∑_v c_v v` of variable permutations, where the permutations are
linearly independent. Composing `∂_(w₀)` with a simple transposition negates it, so `c_v` is
`sign(v) c_1`. The coefficient of the top permutation of a reduced word is, up to sign, the
inverse of the product of the positive roots `X (w b) - X (w a)` over the inversions `a < b` of
`w`, and for `w₀` this product is the Vandermonde product. No domain, characteristic or
nontriviality hypothesis on the coefficient ring is needed. The analogous formula for the
isobaric Demazure operators on the group algebra of a weight lattice is
`RootPairing.weylDenominator_mul_prod_map_demazureOperator`; it concerns different operators and is
proved there over the integers by cancelling a factor `2`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the longest divided difference.
* I. G. Macdonald, *Notes on Schubert polynomials*, Publications du LACIM 6 (1991), Chapter II,
  for the formula `∂_(w₀) = Δ⁻¹ ∑_w sign(w) w` in terms of the Vandermonde product `Δ`.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial BraidGroup Finset

variable (R : Type*) [CommRing R] {n : ℕ}

/-- The product of the positive roots inverted by `w`: one factor `X (w b) - X (w a)` for each
inversion `a < b`, `w b < w a`. -/
private def invertedRootProduct (w : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) R :=
  ∏ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1),
    (X (w p.2) - X (w p.1))

/-- Right multiplication by a simple transposition without a descent adds one root factor. -/
private theorem invertedRootProduct_mul_transposition {w : Equiv.Perm (Fin n)} {r : Fin (n - 1)}
    (h : w (strand r) < w (strandSucc r)) :
    invertedRootProduct R (w * transposition r) =
      (X (w (strand r)) - X (w (strandSucc r))) * invertedRootProduct R w := by
  rw [invertedRootProduct, filter_inversion_mul_transposition h,
    prod_insert (strand_pair_notMem_map_filter_inversion w r), prod_map]
  simp [invertedRootProduct, transposition_eq_swap, Equiv.swap_apply_self]

private theorem invertedRootProduct_one : invertedRootProduct R (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [invertedRootProduct, filter_false_of_mem fun p _ h ↦ lt_asymm h.1 h.2, prod_empty]

/-- For the longest permutation, the root product is the descending-staircase alternant, that is
the Vandermonde product `∏_(i < j) (X i - X j)`. -/
private theorem invertedRootProduct_revPerm :
    invertedRootProduct R (Fin.revPerm : Equiv.Perm (Fin n)) =
      alternant (Fin n) R (fun i => (Fin.rev i).val) := by
  have hU : (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2.rev < p.1.rev) =
      univ.filter fun p : Fin n × Fin n => p.1 < p.2 :=
    filter_congr fun p _ ↦ by simp
  rw [invertedRootProduct, alternant_rev_fin_val_eq_vandermonde]
  simp only [Fin.revPerm_apply]
  rw [hU, ← prod_finset_product' (univ.filter fun q : Fin n × Fin n => q.1 < q.2) univ Ioi
    (by simp)]
  refine prod_nbij' (fun p ↦ (p.2.rev, p.1.rev)) (fun p ↦ (p.2.rev, p.1.rev)) ?_ ?_ ?_ ?_ ?_ <;>
    simp

/-- The value at `v` of the inverse of the difference of the adjacent strands of `r`. -/
private def stepCoeff (r : Fin (n - 1)) (v : Equiv.Perm (Fin n)) :
    DifferenceLocalization R (Fin n) :=
  ↑(DifferenceLocalization.differenceUnit (R := R)
    (v.injective.ne (strand_ne_strandSucc r)))⁻¹

private theorem stepCoeff_mul (r : Fin (n - 1)) (v : Equiv.Perm (Fin n)) :
    stepCoeff R r v * algebraMap (MvPolynomial (Fin n) R) (DifferenceLocalization R (Fin n))
      (X (v (strand r)) - X (v (strandSucc r))) = 1 := by
  rw [stepCoeff, ← DifferenceLocalization.coe_differenceUnit
    (v.injective.ne (strand_ne_strandSucc r)), Units.inv_mul]

/-- Moving the transposition into the permutation negates the step coefficient. -/
private theorem stepCoeff_mul_transposition (r : Fin (n - 1)) (v : Equiv.Perm (Fin n)) :
    stepCoeff R r (v * transposition r) = -stepCoeff R r v := by
  have h₁ := stepCoeff_mul R r (v * transposition r)
  have h₂ := stepCoeff_mul R r v
  simp only [Equiv.Perm.mul_apply, transposition_apply_strand,
    transposition_apply_strandSucc, map_sub] at h₁ h₂
  linear_combination -stepCoeff R r v * h₁ - stepCoeff R r (v * transposition r) * h₂

/-- A permuted divided difference, in the localization: the first step of the expansion. -/
private theorem algebraMap_rename_demazure (r : Fin (n - 1)) (v : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) R) :
    algebraMap (MvPolynomial (Fin n) R) (DifferenceLocalization R (Fin n))
        (rename v (demazure R (strand_ne_strandSucc r) p)) =
      stepCoeff R r v *
        (algebraMap _ _ (rename v p) - algebraMap _ _ (rename (v * transposition r) p)) := by
  have h := congrArg (fun q ↦ algebraMap (MvPolynomial (Fin n) R)
    (DifferenceLocalization R (Fin n)) (rename v q)) (X_sub_X_mul_demazure
      (strand_ne_strandSucc r) p)
  simp only [map_mul, map_sub, rename_X, rename_rename] at h
  rw [← transposition_eq_swap, ← Equiv.Perm.coe_mul] at h
  rw [← one_mul (algebraMap _ _ (rename v (demazure R _ p))), ← stepCoeff_mul R r v, mul_assoc,
    map_sub (algebraMap _ _) (X _) (X _), h]

/-- Composing a permutation expansion with an adjacent divided difference. -/
private theorem sum_mul_algebraMap_rename_demazure (r : Fin (n - 1))
    (c : Equiv.Perm (Fin n) → DifferenceLocalization R (Fin n)) (p : MvPolynomial (Fin n) R) :
    ∑ v, c v * algebraMap (MvPolynomial (Fin n) R) (DifferenceLocalization R (Fin n))
        (rename v (demazure R (strand_ne_strandSucc r) p)) =
      ∑ v, stepCoeff R r v * (c v + c (v * transposition r)) *
        algebraMap _ _ (rename v p) := by
  set A := fun v : Equiv.Perm (Fin n) ↦
    algebraMap (MvPolynomial (Fin n) R) (DifferenceLocalization R (Fin n)) (rename v p)
  have hshift : ∑ v, c v * stepCoeff R r v * A (v * transposition r) =
      -∑ v, c (v * transposition r) * stepCoeff R r v * A v := by
    rw [← Equiv.sum_comp (Equiv.mulRight (transposition r))
      (fun v ↦ c v * stepCoeff R r v * A (v * transposition r)), ← sum_neg_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [Equiv.coe_mulRight, mul_transposition_mul_self, stepCoeff_mul_transposition]
    ring
  calc ∑ v, c v * algebraMap _ _ (rename v (demazure R (strand_ne_strandSucc r) p))
      = ∑ v, c v * stepCoeff R r v * A v -
          ∑ v, c v * stepCoeff R r v * A (v * transposition r) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun v _ ↦ by rw [algebraMap_rename_demazure]; ring
    _ = _ := by
        rw [hshift, sub_neg_eq_add, ← sum_add_distrib]
        exact sum_congr rfl fun v _ ↦ by ring

/-- A word in adjacent divided differences expands in the localization as a combination of
variable permutations of length at most the length of the word; for a reduced word the top
coefficient is the inverse root product, up to the sign `(-1) ^ length`. -/
private theorem exists_expansion (ω : List (Fin (n - 1))) :
    ∃ c : Equiv.Perm (Fin n) → DifferenceLocalization R (Fin n),
      (∀ p, algebraMap (MvPolynomial (Fin n) R) (DifferenceLocalization R (Fin n))
          ((ω.map fun t ↦ demazureSymmetric R (strand_ne_strandSucc t)).prod p) =
        ∑ v, c v * algebraMap _ _ (rename v p)) ∧
      (∀ v, c v ≠ 0 → (permCoxeterSystem n).length v ≤ ω.length) ∧
      ((permCoxeterSystem n).IsReduced ω →
        algebraMap _ _ (invertedRootProduct R ((permCoxeterSystem n).wordProd ω)) *
          c ((permCoxeterSystem n).wordProd ω) = (-1) ^ ω.length) := by
  induction ω using List.reverseRecOn with
  | nil =>
    refine ⟨Pi.single 1 1, fun p ↦ ?_, fun v hv ↦ ?_, fun _ ↦ ?_⟩
    · simp [Pi.single_apply]
    · rw [Pi.single_apply] at hv
      simp [show v = 1 by by_contra h; simp [h] at hv]
    · simp [invertedRootProduct_one]
  | append_singleton ω r ih =>
    obtain ⟨c, hexp, hsupp, htop⟩ := ih
    refine ⟨fun v ↦ stepCoeff R r v * (c v + c (v * transposition r)), fun p ↦ ?_,
      fun v hv ↦ ?_, fun hω ↦ ?_⟩
    · simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        mul_apply_eq_comp, demazureSymmetric_apply, hexp]
      exact sum_mul_algebraMap_rename_demazure R r c p
    · have hor : c v ≠ 0 ∨ c (v * transposition r) ≠ 0 := by
        by_contra! h
        simp [h] at hv
      have hlen := (permCoxeterSystem n).length_mul_simple v r
      rw [permCoxeterSystem_simple] at hlen
      rw [List.length_append, List.length_singleton]
      rcases hor with h | h
      · have := hsupp v h
        omega
      · have := hsupp _ h
        omega
    · set w := (permCoxeterSystem n).wordProd ω
      have hred : (permCoxeterSystem n).IsReduced ω := by
        simpa using hω.take ω.length
      have hw : (permCoxeterSystem n).wordProd (ω ++ [r]) = w * transposition r := by
        simp [w, CoxeterSystem.wordProd_append]
      have hlen : (permCoxeterSystem n).length (w * transposition r) = ω.length + 1 := by
        rw [← hw, hω.eq, List.length_append, List.length_singleton]
      have hlt : w (strand r) < w (strandSucc r) := by
        rcases (w.injective.ne (strand_ne_strandSucc r)).lt_or_gt with h | h
        · exact h
        · have hd := (isRightDescent_permCoxeterSystem_iff (σ := w) (i := r)).mpr h
          rw [CoxeterSystem.IsRightDescent, permCoxeterSystem_simple, hlen, hred.eq] at hd
          omega
      have hzero : c (w * transposition r) = 0 := by
        by_contra h
        have := hsupp _ h
        omega
      have hstep := stepCoeff_mul R r w
      beta_reduce
      rw [hw, invertedRootProduct_mul_transposition R hlt, hzero, mul_transposition_mul_self,
        stepCoeff_mul_transposition, List.length_append, List.length_singleton, pow_succ,
        ← htop hred, map_mul]
      linear_combination (-(algebraMap _ _ (invertedRootProduct R w) * c w)) * hstep

/-- Precomposing the longest divided difference with a simple transposition negates it. -/
private theorem demazurePerm_revPerm_rename_transposition (r : Fin (n - 1))
    (p : MvPolynomial (Fin n) R) :
    demazurePerm R Fin.revPerm (rename (transposition r) p) =
      -demazurePerm R Fin.revPerm p := by
  have hdesc : (permCoxeterSystem n).IsRightDescent Fin.revPerm r :=
    isRightDescent_permCoxeterSystem_iff.mpr (Fin.rev_lt_rev.mpr (Fin.lt_def.mpr (by simp)))
  have hlen := (permCoxeterSystem n).length_mul_simple (Fin.revPerm : Equiv.Perm (Fin n)) r
  rw [CoxeterSystem.IsRightDescent] at hdesc
  rw [permCoxeterSystem_simple] at hdesc hlen
  have hmul := demazurePerm_mul R (Fin.revPerm * transposition r) (transposition r)
  have hs : (permCoxeterSystem n).length (transposition r) = 1 := by
    simpa using (permCoxeterSystem n).length_simple r
  have hcond : (permCoxeterSystem n).length Fin.revPerm =
      (permCoxeterSystem n).length (Fin.revPerm * transposition r) + 1 := by
    omega
  rw [mul_transposition_mul_self, hs] at hmul
  simp only [hcond, ↓reduceIte] at hmul
  rw [← hmul, mul_apply_eq_comp, mul_apply_eq_comp, demazurePerm_transposition,
    demazureSymmetric_apply, demazureSymmetric_apply, transposition_eq_swap,
    demazure_rename_swap, map_neg]

/-- In a permutation expansion of `∂_(w₀)`, the coefficients alternate: composing with a simple
transposition negates `∂_(w₀)`, and the permutations are independent over the localization. -/
private theorem eq_sign_mul_of_expansion
    {c : Equiv.Perm (Fin n) → DifferenceLocalization R (Fin n)}
    (hD : ∀ q, algebraMap (MvPolynomial (Fin n) R) (DifferenceLocalization R (Fin n))
        (demazurePerm R Fin.revPerm q) = ∑ v, c v * algebraMap _ _ (rename v q))
    (v : Equiv.Perm (Fin n)) :
    c v = (Equiv.Perm.sign v : DifferenceLocalization R (Fin n)) * c 1 := by
  have hsign (r : Fin (n - 1)) (v : Equiv.Perm (Fin n)) : c (v * transposition r) = -c v := by
    refine eq_neg_of_add_eq_zero_left (Fintype.linearIndependent_iff.mp
      DifferenceLocalization.linearIndependent_rename
      (fun v ↦ c (v * transposition r) + c v) (funext fun q ↦ ?_) v)
    have h := congrArg (algebraMap (MvPolynomial (Fin n) R) (DifferenceLocalization R (Fin n)))
      (demazurePerm_revPerm_rename_transposition R r q)
    rw [map_neg, hD, hD, ← Equiv.sum_comp (Equiv.mulRight (transposition r))] at h
    simp only [Equiv.coe_mulRight, rename_rename, ← Equiv.Perm.coe_mul,
      mul_transposition_mul_self] at h
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, add_mul,
      sum_add_distrib, Pi.zero_apply]
    rw [h, neg_add_cancel]
  refine (permCoxeterSystem n).simple_induction_right
    (p := fun v ↦ c v = (Equiv.Perm.sign v : DifferenceLocalization R (Fin n)) * c 1) v
    (by simp) fun w r ih ↦ ?_
  rw [permCoxeterSystem_simple, hsign, ih, Equiv.Perm.sign_mul, transposition_eq_swap,
    Equiv.Perm.sign_swap (strand_ne_strandSucc r)]
  push_cast
  ring

/-- **The longest divided difference is the symmetrizer**, in division-free form: multiplying
`∂_(w₀) f` by the descending-staircase alternant `∏_(i < j) (X i - X j)` gives the signed sum
`∑_w sign(w) w(f)` of the permutations of `f`. -/
theorem alternant_mul_demazurePerm_revPerm (p : MvPolynomial (Fin n) R) :
    alternant (Fin n) R (fun i => (Fin.rev i).val) * demazurePerm R Fin.revPerm p =
      antisymmetrization (Fin n) R p := by
  obtain ⟨ω, hω, hw⟩ := (permCoxeterSystem n).exists_isReduced Fin.revPerm
  obtain ⟨c, hexp, -, htop⟩ := exists_expansion R ω
  set alg := algebraMap (MvPolynomial (Fin n) R) (DifferenceLocalization R (Fin n))
  have hD (q : MvPolynomial (Fin n) R) :
      alg (demazurePerm R Fin.revPerm q) = ∑ v, c v * alg (rename v q) := by
    rw [hw, demazurePerm_wordProd R hω]
    exact hexp q
  have hc := eq_sign_mul_of_expansion R hD
  -- The top coefficient normalizes `c 1` against the Vandermonde product.
  have hone : alg (alternant (Fin n) R (fun i => (Fin.rev i).val)) * c 1 = 1 := by
    have h := htop hω
    rw [← hw, invertedRootProduct_revPerm, hc, ← hω.eq, ← hw,
      Equiv.Perm.neg_one_pow_length_permCoxeterSystem] at h
    have hsq : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) :
        DifferenceLocalization R (Fin n)) ^ 2 = 1 := by
      rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
    linear_combination
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) :
        DifferenceLocalization R (Fin n)) * h +
        (1 - alg (alternant (Fin n) R (fun i => (Fin.rev i).val)) * c 1) * hsq
  apply DifferenceLocalization.algebraMap_injective R (Fin n)
  rw [map_mul, hD, mul_sum, antisymmetrization_apply, map_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [hc, Units.smul_def, map_zsmul, zsmul_eq_mul]
  linear_combination ((Equiv.Perm.sign v : ℤ) : DifferenceLocalization R (Fin n)) *
    alg (rename v p) * hone

/-- **The longest divided difference is the symmetrizer**: `∂_(w₀) f` is the exact quotient of
`∑_w sign(w) w(f)` by the descending-staircase alternant. -/
theorem demazurePerm_revPerm_apply (p : MvPolynomial (Fin n) R) :
    demazurePerm R Fin.revPerm p = symmetrizer n R p :=
  (symmetrizer_eq_iff.mpr (alternant_mul_demazurePerm_revPerm R p)).symm

/-- The longest divided difference and the symmetrizer agree as linear maps over the coefficient
ring. -/
theorem restrictScalars_demazurePerm_revPerm :
    (demazurePerm R (Fin.revPerm : Equiv.Perm (Fin n))).restrictScalars R = symmetrizer n R :=
  LinearMap.ext (demazurePerm_revPerm_apply R)

end TauCeti
