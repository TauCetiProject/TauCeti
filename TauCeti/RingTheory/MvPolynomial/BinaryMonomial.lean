/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Binary monomials

In two variables, with `x = X 0` and `y = X 1`, the monomials `x ^ (d - i) * y ^ i` for
`0 ≤ i ≤ d` form a basis of the forms of degree `d`; `TauCeti.polynomialMonomial R d i` denotes
them, extended by zero for `i > d`. A diagonal matrix `diag(t₀, t₁)` acting by the substitution of
standard vectors `TauCeti.polynomialAction` scales `x ^ (d - i) * y ^ i` by
`t₀ ^ (d - i) * t₁ ^ i`, so it has weight `(d - i, i)`.

## Main definitions

* `TauCeti.polynomialMonomial`: the binary monomial `x ^ (d - i) * y ^ i`, zero for `i > d`.
* `TauCeti.binaryFormMonomialBasis R w`: the monomial basis `Xʲ Yʷ⁻ʲ`, `0 ≤ j ≤ w`.
* `TauCeti.binaryFormCoeffEquiv R w`: the coordinates of a binary form at the binary monomials
  `x ^ (w - i) * y ^ i`, as an isomorphism with `Fin (w + 1) → R`.
* `TauCeti.binaryFormToPolynomial`: dehomogenization of a binary form of fixed degree by setting
  the first variable to `1`.

## Main results

* `TauCeti.coeff_polynomialMonomial`: the binary monomial has coefficient `1` at the exponent
  `(d - i, i)` when `i ≤ d`, and `0` elsewhere.
* `TauCeti.sum_coeff_smul_polynomialMonomial`: a form of degree `d` is the combination of the
  binary monomials with its coefficients.
* `TauCeti.polynomialAction_diagonal_polynomialMonomial`: the binary monomial has weight
  `(d - i, i)`.
* `TauCeti.binaryFormToPolynomial_polynomialMonomial`: dehomogenizing the binary monomial
  `x^(k-i) y^i` gives `X^i`; `TauCeti.binaryFormToPolynomial_coeff` is the coefficient formula,
  `TauCeti.natDegree_binaryFormToPolynomial_le` the degree bound, and
  `TauCeti.binaryFormToPolynomial_injective` its injectivity.

## References

* P. Etingof, *Lie Groups and Lie Algebras*, arXiv:2201.09397v5, §11.4, p. 63: the
  representations of `SL₂` on homogeneous polynomials in two variables.
-/

public section

open MvPolynomial Matrix

namespace TauCeti

section Monomial

variable (R : Type*) [CommSemiring R] (d i : ℕ)

/-- The binary monomial `e_i^d = x ^ (d - i) * y ^ i` of degree `d`, where `x = X 0` and
`y = X 1`, for `i ≤ d`; it is zero for `i > d`. -/
noncomputable def polynomialMonomial : MvPolynomial (Fin 2) R :=
  if i ≤ d then X 0 ^ (d - i) * X 1 ^ i else 0

theorem polynomialMonomial_def :
    polynomialMonomial R d i = if i ≤ d then X 0 ^ (d - i) * X 1 ^ i else 0 :=
  (rfl)

variable {R d i}

theorem polynomialMonomial_of_le (h : i ≤ d) :
    polynomialMonomial R d i = X 0 ^ (d - i) * X 1 ^ i := by
  simp [polynomialMonomial, h]

@[simp]
theorem polynomialMonomial_of_lt (h : d < i) : polynomialMonomial R d i = 0 := by
  simp [polynomialMonomial, h.not_ge]

/-- For `i ≤ d`, the binary monomial `e_i^d` is the monomial with exponent `(d - i, i)` and
coefficient `1`. -/
theorem polynomialMonomial_eq_monomial (h : i ≤ d) :
    polynomialMonomial R d i =
      monomial (Finsupp.single 0 (d - i) + Finsupp.single 1 i) 1 := by
  rw [polynomialMonomial_of_le h, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
    one_mul]

variable (R) in
@[simp]
theorem polynomialMonomial_zero_zero : polynomialMonomial R 0 0 = 1 := by
  simp [polynomialMonomial]

variable (R d) in
theorem polynomialMonomial_zero_right : polynomialMonomial R d 0 = X 0 ^ d := by
  simp [polynomialMonomial]

variable (R d) in
theorem polynomialMonomial_self : polynomialMonomial R d d = X 1 ^ d := by
  simp [polynomialMonomial]

variable (R d i) in
/-- The binary monomial `e_i^d` is homogeneous of degree `d`, also when it vanishes. -/
theorem isHomogeneous_polynomialMonomial : (polynomialMonomial R d i).IsHomogeneous d := by
  by_cases h : i ≤ d
  · rw [polynomialMonomial_of_le h]
    simpa only [Nat.sub_add_cancel h] using (isHomogeneous_X_pow 0 (d - i)).mul
      (isHomogeneous_X_pow 1 i)
  · rw [polynomialMonomial_of_lt (not_le.mp h)]
    exact isHomogeneous_zero _ _ _

variable (R d i) in
theorem polynomialMonomial_mem_homogeneousSubmodule :
    polynomialMonomial R d i ∈ homogeneousSubmodule (Fin 2) R d :=
  isHomogeneous_polynomialMonomial R d i

variable (R d i) in
/-- The coefficients of the binary monomial `e_i^d`: `1` at the exponent `(d - i, i)` when
`i ≤ d`, and `0` otherwise. -/
@[simp]
theorem coeff_polynomialMonomial (s : Fin 2 →₀ ℕ) :
    (polynomialMonomial R d i).coeff s =
      if i ≤ d ∧ Finsupp.single 0 (d - i) + Finsupp.single 1 i = s then 1 else 0 := by
  by_cases h : i ≤ d
  · simp [polynomialMonomial_eq_monomial h, coeff_monomial, h, eq_comm]
  · simp [polynomialMonomial_of_lt (not_le.mp h), h]

/-- For `i ≤ d`, the binary monomial `e_i^d` has coefficient `1` at the exponent `(d - i, i)`. -/
theorem coeff_polynomialMonomial_self (h : i ≤ d) :
    (polynomialMonomial R d i).coeff (Finsupp.single 0 (d - i) + Finsupp.single 1 i) = 1 := by
  simp [h]

/-- The binary monomial `e_i^d` has coefficient `0` away from the exponent `(d - i, i)`. -/
theorem coeff_polynomialMonomial_of_ne {s : Fin 2 →₀ ℕ}
    (hs : s ≠ Finsupp.single 0 (d - i) + Finsupp.single 1 i) :
    (polynomialMonomial R d i).coeff s = 0 := by
  rw [coeff_polynomialMonomial, ite_eq_right_iff]
  exact fun h ↦ (hs h.2.symm).elim

/-- **A form is the combination of the binary monomials with its coefficients**: a homogeneous
polynomial `f` of degree `d` in two variables is `∑_{i ≤ d} f_(d - i, i) e_i^d`, where
`f_(d - i, i)` is its coefficient at the exponent `(d - i, i)`. -/
theorem sum_coeff_smul_polynomialMonomial {f : MvPolynomial (Fin 2) R} (hf : f.IsHomogeneous d) :
    ∑ i ∈ Finset.range (d + 1),
      f.coeff (Finsupp.single 0 (d - i) + Finsupp.single 1 i) • polynomialMonomial R d i = f := by
  -- Expand `f` in the monomial basis, reindexed by the exponent of `y` through
  -- `finsuppDegreeFinTwoEquiv` composed with `Fin.revPerm`.
  refine Eq.trans ?_ (congrArg Subtype.val (((homogeneousMonomialBasis (R := R) d).reindex
    ((finsuppDegreeFinTwoEquiv d).trans Fin.revPerm)).sum_repr ⟨f, hf⟩))
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    f.coeff (Finsupp.single 0 (d - i) + Finsupp.single 1 i) • polynomialMonomial R d i),
    Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [polynomialMonomial_eq_monomial i.is_le, Nat.sub_sub_self i.is_le]

variable (R d i) in
/-- **The weight of `e_i^d` is `(d - i, i)`**: the diagonal matrix `diag(t₀, t₁)` scales the
binary monomial `e_i^d` by `t₀ ^ (d - i) * t₁ ^ i`. -/
@[simp]
theorem polynomialAction_diagonal_polynomialMonomial (t : Fin 2 → R) :
    polynomialAction (diagonal t) (polynomialMonomial R d i) =
      (t 0 ^ (d - i) * t 1 ^ i) • polynomialMonomial R d i := by
  by_cases h : i ≤ d
  · rw [polynomialMonomial_of_le h, polynomialAction_diagonal, map_mul, map_pow, map_pow,
      rescale_X, rescale_X, smul_eq_C_mul, mul_pow, mul_pow, map_mul, map_pow, map_pow]
    ring
  · rw [polynomialMonomial_of_lt (not_le.mp h), map_zero, smul_zero]

/-- The monomial basis `Xʲ Yʷ⁻ʲ`, `0 ≤ j ≤ w`, of the binary forms of degree `w`. -/
noncomputable def binaryFormMonomialBasis (R : Type*) [CommSemiring R] (w : ℕ) :
    Module.Basis (Fin (w + 1)) R (homogeneousSubmodule (Fin 2) R w) :=
  (homogeneousMonomialBasis w).reindex (finsuppDegreeFinTwoEquiv w)

@[simp] theorem coe_binaryFormMonomialBasis {R : Type*} [CommSemiring R] {w : ℕ} (j : Fin (w + 1)) :
    (binaryFormMonomialBasis R w j : MvPolynomial (Fin 2) R) = X 0 ^ (j : ℕ) * X 1 ^ (w - j) := by
  simp [binaryFormMonomialBasis, X_pow_eq_monomial, monomial_mul_monomial]

/-- The coordinate of a binary form on `Xʲ Yʷ⁻ʲ` in the monomial basis is its coefficient. -/
theorem binaryFormMonomialBasis_repr_apply {R : Type*} [CommSemiring R] {w : ℕ}
    (P : homogeneousSubmodule (Fin 2) R w) (j : Fin (w + 1)) :
    (binaryFormMonomialBasis R w).repr P j =
      (P : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (j : ℕ) + Finsupp.single 1 (w - j)) := by
  simp [binaryFormMonomialBasis]

/-- The coordinates of a binary form of degree `w` at the binary monomials
`e_i^w = x ^ (w - i) * y ^ i`, `0 ≤ i ≤ w`: the monomial basis `binaryFormMonomialBasis` in
reverse order, as an isomorphism with `Fin (w + 1) → R`. -/
noncomputable def binaryFormCoeffEquiv (R : Type*) [CommSemiring R] (w : ℕ) :
    homogeneousSubmodule (Fin 2) R w ≃ₗ[R] (Fin (w + 1) → R) :=
  ((binaryFormMonomialBasis R w).reindex Fin.revPerm).equivFun

/-- The coordinate `i` of a binary form of degree `w` is its coefficient of
`x ^ (w - i) * y ^ i`. -/
@[simp]
theorem binaryFormCoeffEquiv_apply {R : Type*} [CommSemiring R] {w : ℕ}
    (P : homogeneousSubmodule (Fin 2) R w) (i : Fin (w + 1)) :
    binaryFormCoeffEquiv R w P i =
      (P : MvPolynomial (Fin 2) R).coeff
        (Finsupp.single 0 (w - i : ℕ) + Finsupp.single 1 (i : ℕ)) := by
  simp [binaryFormCoeffEquiv, binaryFormMonomialBasis_repr_apply, Fin.val_rev,
    Nat.sub_sub_self i.is_le]

/-- The binary form with coordinates `v` is `∑ᵢ vᵢ e_i^w`. -/
theorem coe_binaryFormCoeffEquiv_symm_apply {R : Type*} [CommSemiring R] {w : ℕ}
    (v : Fin (w + 1) → R) :
    ((binaryFormCoeffEquiv R w).symm v : MvPolynomial (Fin 2) R) =
      ∑ i : Fin (w + 1), v i • polynomialMonomial R w i := by
  rw [binaryFormCoeffEquiv, Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [polynomialMonomial_of_le i.is_le, Fin.val_rev, Nat.sub_sub_self i.is_le]

/-- The standard basis vector `i` has the binary monomial `e_i^w` as its binary form. -/
@[simp]
theorem coe_binaryFormCoeffEquiv_symm_single {R : Type*} [CommSemiring R] {w : ℕ}
    (i : Fin (w + 1)) :
    ((binaryFormCoeffEquiv R w).symm (Pi.single i 1) : MvPolynomial (Fin 2) R) =
      polynomialMonomial R w i := by
  rw [coe_binaryFormCoeffEquiv_symm_apply, Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl])
    (by simp), Pi.single_eq_same, one_smul]

end Monomial


end TauCeti

open TauCeti in
/-- Evaluate a homogeneous binary form of degree `d` at `(x, y)` by summing the coefficients
of `X₀^i X₁^(d-i)` times `x^i y^(d-i)`. -/
theorem MvPolynomial.IsHomogeneous.aeval_vecCons_eq_sum_range {R A : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] {d : ℕ} {p : MvPolynomial (Fin 2) R}
    (hp : p.IsHomogeneous d) (x y : A) :
    MvPolynomial.aeval ![x, y] p = ∑ i ∈ Finset.range (d + 1),
      algebraMap R A (p.coeff (Finsupp.single 0 i + Finsupp.single 1 (d - i))) * x ^ i *
        y ^ (d - i) := by
  have h := congrArg Subtype.val ((binaryFormMonomialBasis R d).sum_repr ⟨p, hp⟩)
  rw [Submodule.coe_sum] at h
  refine (congrArg (MvPolynomial.aeval ![x, y]) h.symm).trans ?_
  rw [map_sum, ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    algebraMap R A (p.coeff (Finsupp.single 0 i + Finsupp.single 1 (d - i))) * x ^ i *
      y ^ (d - i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [binaryFormMonomialBasis_repr_apply, Algebra.smul_def, mul_assoc]

namespace TauCeti

section BinaryForm

variable {E : Type*} [CommSemiring E]

/-- Dehomogenize a binary form of degree `k` by setting the first variable to `1`, giving a
polynomial of degree at most `k`. -/
noncomputable def binaryFormToPolynomial (k : ℕ) :
    homogeneousSubmodule (Fin 2) E k →ₗ[E] Polynomial E :=
  (MvPolynomial.aeval (![1, Polynomial.X] : Fin 2 → Polynomial E)).toLinearMap.domRestrict
    (homogeneousSubmodule (Fin 2) E k)

/-- The defining equation of `TauCeti.binaryFormToPolynomial`. -/
theorem binaryFormToPolynomial_apply (k : ℕ) (P : homogeneousSubmodule (Fin 2) E k) :
    binaryFormToPolynomial (E := E) k P =
      MvPolynomial.aeval (![1, Polynomial.X] : Fin 2 → Polynomial E)
        (P : MvPolynomial (Fin 2) E) := by
  rw [binaryFormToPolynomial, LinearMap.domRestrict_apply]
  rfl

/-- Dehomogenizing the binary monomial `x^(k-i) y^i` gives `X^i`. -/
@[simp]
theorem binaryFormToPolynomial_polynomialMonomial (k i : ℕ) (hi : i ≤ k) :
    binaryFormToPolynomial (E := E) k
      ⟨polynomialMonomial E k i, polynomialMonomial_mem_homogeneousSubmodule E k i⟩ =
        Polynomial.X ^ i := by
  rw [binaryFormToPolynomial_apply]
  dsimp only
  rw [polynomialMonomial_of_le hi]
  simp

/-- The coefficient at `X^i` of the dehomogenization is the coefficient of the binary form at
`x^(k-i) y^i`, and vanishes for `i > k`. -/
theorem binaryFormToPolynomial_coeff (k : ℕ) (P : homogeneousSubmodule (Fin 2) E k) (i : ℕ) :
    (binaryFormToPolynomial (E := E) k P).coeff i =
      if i ≤ k then
        (P : MvPolynomial (Fin 2) E).coeff
          (Finsupp.single 0 (k - i) + Finsupp.single 1 i)
      else 0 := by
  classical
  rw [binaryFormToPolynomial_apply]
  have hp : (P : MvPolynomial (Fin 2) E).IsHomogeneous k :=
    (mem_homogeneousSubmodule k _).1 P.property
  rw [hp.aeval_vecCons_eq_sum_range 1 Polynomial.X]
  simp only [one_pow, mul_one, Polynomial.algebraMap_eq]
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i ≤ k
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single (k - i)]
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · congr 1
        rw [Nat.sub_sub_self hi]
      · have hik : i = k - (k - i) := (Nat.sub_sub_self hi).symm
        exact absurd hik h
    · intro j hj hne
      rw [Polynomial.coeff_C_mul_X_pow]
      have hij : i ≠ k - j := by
        intro h
        have hjle : j < k + 1 := Finset.mem_range.1 hj
        have : j = k - i := by omega
        exact hne this
      simp only [hij, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.sub_le k i))) h
  · simp only [hi, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j _
    rw [Polynomial.coeff_C_mul_X_pow]
    have hij : i ≠ k - j := by
      intro h
      have hle : i ≤ k := by omega
      exact hi hle
    simp only [hij, ↓reduceIte]

/-- Dehomogenization lowers the degree to at most `k`. -/
theorem natDegree_binaryFormToPolynomial_le (k : ℕ)
    (P : homogeneousSubmodule (Fin 2) E k) :
    (binaryFormToPolynomial (E := E) k P).natDegree ≤ k := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [binaryFormToPolynomial_coeff]
  simp only [not_le_of_gt hi, ↓reduceIte]

/-- Dehomogenization is injective on binary forms of fixed degree. -/
theorem binaryFormToPolynomial_injective (k : ℕ) :
    Function.Injective (binaryFormToPolynomial (E := E) k) := by
  classical
  intro P Q h
  apply Subtype.ext
  ext d
  by_cases hd : d.degree = k
  · let i : ℕ := d 1
    have hd0 : d 0 + d 1 = k := by
      rw [Finsupp.degree_eq_sum] at hd
      simpa [Fin.sum_univ_two] using hd
    have hd_eq : d = Finsupp.single 0 (k - i) + Finsupp.single 1 i := by
      ext j
      fin_cases j <;> simp [i, show k - d 1 = d 0 by omega]
    have hi : i ≤ k := by omega
    have hc := congrArg (fun p : Polynomial E => p.coeff i) h
    simp only [binaryFormToPolynomial_coeff, hi, ↓reduceIte] at hc
    rw [hd_eq]
    exact hc
  · have hP : (P : MvPolynomial (Fin 2) E).IsHomogeneous k :=
      (mem_homogeneousSubmodule k _).1 P.property
    have hQ : (Q : MvPolynomial (Fin 2) E).IsHomogeneous k :=
      (mem_homogeneousSubmodule k _).1 Q.property
    rw [hP.coeff_eq_zero hd, hQ.coeff_eq_zero hd]

end BinaryForm

end TauCeti
