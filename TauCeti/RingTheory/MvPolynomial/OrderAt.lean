/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Tower
public import TauCeti.Algebra.MvPolynomial.AffineMap
public import TauCeti.Algebra.MvPolynomial.Equiv
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
public import TauCeti.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Derivative
public import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.Algebra.MvPolynomial.Additive
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Data.Finsupp.Weight

/-!
# The order of vanishing of a multivariate polynomial at a point

`MvPolynomial.taylor a` is the Taylor shift `p ↦ p(X + a)`, which substitutes `Xᵢ + aᵢ` for
each variable `Xᵢ`; the coefficients of `taylor a p` are the Taylor coefficients of `p` at `a`.
The order of vanishing `p.orderAt a : ℕ∞` is the least total degree of a nonzero Taylor
coefficient of `p` at `a`, and `⊤` when `p = 0`. It is the order of `taylor a p` viewed as a
multivariate power series, so it is positive exactly at the zeros of `p`, and over a domain it
is additive on products.

This is the ambient order of `p` at `a`, computed in all variables at once. It is the invariant
of order-invariant cylindrical algebraic decompositions in McCallum's projection theory: there
each polynomial is required to have constant order on each cell, which is stronger than constant
sign.

Over a commutative semiring without additive torsion, the order is detected by partial derivatives:
`p` has order at least `n` at `a` exactly when every iterated partial derivative of `p` of order
less than `n` vanishes at `a`. Over a commutative semiring, a nonzero polynomial vanishes to
order at most its total degree, so finitely many derivatives suffice. Over a ring, substituting
polynomials into `p` can only increase the order at corresponding points. Renaming the variables
along an injective map does not change it.
The Taylor shift itself preserves the degree in each variable (`MvPolynomial.degreeOf_taylor`),
and changes a polynomial of total degree at most one by a constant
(`MvPolynomial.exists_taylor_eq_add_C`).
Over a commutative ring and a finite type `σ`, the Taylor shift at `a` is the action of the
translation by `-a` of the affine group of `σ → R` (`MvPolynomial.constVAdd_smul_eq_taylor`).

## Main definitions

* `MvPolynomial.taylor`: the Taylor shift `p ↦ p(X + a)`.
* `MvPolynomial.taylorEquiv`: over a commutative ring, the Taylor shift as an algebra
  automorphism, with inverse the Taylor shift at `-a`.
* `MvPolynomial.orderAt`: the order of vanishing of `p` at `a`.

## Main results

* `MvPolynomial.taylor_eq_zero`: Taylor shifts reflect zero over commutative semirings.
* `MvPolynomial.orderAt_eq_top_iff`: the order is `⊤` exactly for the zero polynomial.
* `MvPolynomial.orderAt_eq_zero_iff`, `MvPolynomial.orderAt_pos_iff`: the order is positive
  exactly at the zeros of `p`.
* `MvPolynomial.succ_le_orderAt_iff_le_orderAt_and_homogeneousComponent_eq_zero`: the order is at
  least `n + 1` exactly when it is at least `n` and the degree-`n` part of the Taylor shift is zero.
* `MvPolynomial.homogeneousComponent_mul_of_le_order`: if `p` and `q` have orders at least `m` and
  `n`, the degree-`(m + n)` component of `p * q` is the product of the degree-`m` component of `p`
  and the degree-`n` component of `q`.
* `MvPolynomial.orderAt_mul`: over a domain, the order of a product is the sum of the orders.
* `MvPolynomial.orderAt_eq_of_associated`: associated polynomials have the same order.
* `MvPolynomial.orderAt_monomial`: over a domain, a monomial with nonzero coefficient vanishes at
  `a` to order the sum of its exponents of the variables vanishing at `a`.
* `MvPolynomial.le_orderAt_pderiv`, `MvPolynomial.le_orderAt_iterate_pderiv`: a partial
  derivative lowers the order at a point by at most one, over any commutative semiring.
* `MvPolynomial.eval_iterate_pderiv_eq_zero_of_lt_orderAt`: an iterated partial derivative of
  length less than the order of `p` at `a` vanishes at `a`.
* `MvPolynomial.orderAt_eq_of_eval_iterate_pderiv_ne_zero`: if `p` has order at least `k` at
  `a` and `∂ᵏp/∂Xᵢᵏ` does not vanish there, then `p` has order exactly `k`.
* `MvPolynomial.orderAt_iterate_pderiv_eq_one`: if `p` has order at least `k + 1` at `a` and
  `∂ᵏ⁺¹p/∂Xᵢᵏ⁺¹` does not vanish there, then `∂ᵏp/∂Xᵢᵏ` has order exactly one at `a`.
* `MvPolynomial.succ_le_orderAt_iff`: `p` has order at least `n + 1` at `a` if and only if
  `p` vanishes at `a` and every partial derivative of `p` has order at least `n` there.
* `MvPolynomial.le_orderAt_iff_eval_foldl_pderiv`: the order is at least `n` if and only if
  every iterated partial derivative of order less than `n` vanishes at `a`.
* `MvPolynomial.orderAt_le_totalDegree`: a nonzero polynomial vanishes to order at most its
  total degree.
* `MvPolynomial.orderAt_eq_of_forall_eval_foldl_pderiv_eq_zero_iff`: the order at a point is
  determined by which iterated partial derivatives, up to the total degree, vanish there.
* `MvPolynomial.orderAt_le_orderAt_aeval`: substitution does not decrease the order.
* `MvPolynomial.homogeneousComponent_aeval_of_le_order`: if `q` has no terms of degree below `n`
  and the `h i` have no constant terms, the degree-`n` component of `q(h)` is the degree-`n`
  component of `q` evaluated at the linear parts of the `h i`.
* `MvPolynomial.orderAt_taylor`, `MvPolynomial.orderAt_map`: the order is unchanged by Taylor
  shifts, after translating the point, and by injective coefficient maps.
* `Polynomial.orderAt_comp_X_add_C`: translating the distinguished variable of a polynomial
  family translates its ambient order.
* `MvPolynomial.coeff_single_one_taylor`, `MvPolynomial.homogeneousComponent_one_taylor`: the
  linear Taylor coefficients of `p` at `a` are the values `(∂p/∂Xᵢ)(a)` of its partial
  derivatives, so the linear part of `p(a + Y)` is the differential `∑ᵢ (∂p/∂Xᵢ)(a) Yᵢ`.
* `MvPolynomial.aeval_comp_taylor`, `MvPolynomial.aeval_taylor`: evaluating `taylor a p` at `x`
  evaluates `p` at the shifted point `x + a`.
* `MvPolynomial.taylor_rename`: Taylor shifts commute with renaming the variables.
* `MvPolynomial.taylor_aeval`: the Taylor shift of a substitution `p(g)` at `b` substitutes the
  Taylor shifts of the `g i` at `b`, without their constant terms, into the Taylor shift of `p`
  at the image point `(g i (b))ᵢ`.
* `MvPolynomial.order_coe_rename`, `MvPolynomial.orderAt_rename`: renaming along an injective map
  preserves the order, as a power series and at a point.
* `MvPolynomial.finSuccEquiv_taylor`, `MvPolynomial.coeff_taylor_cons`: singling out the
  variable `X₀` turns the Taylor shift at `a` into the univariate Taylor shift at `a₀` followed by
  the Taylor shift at the remaining coordinates.
* `MvPolynomial.optionEquivRight_rename_finSuccEquivLast_taylor`,
  `MvPolynomial.coeff_taylor_snoc`: moving the last variable `Xₙ` into the coefficients turns the
  Taylor shift at `Fin.snoc α β` into the Taylor shift at the first coordinates `α`, followed by
  the univariate Taylor shift at `β` of each coefficient.
* `MvPolynomial.optionEquivLeft_taylor_elim_zero`, `MvPolynomial.coeff_taylor_elim_zero_optionElim`:
  moving the variable `X none` into the coefficients turns the Taylor shift at a point of the
  hypersurface `X none = 0` into the coefficientwise Taylor shift.
* `MvPolynomial.orderAt_elim_zero`, `MvPolynomial.natCast_le_orderAt_elim_zero_iff`: on the
  hypersurface `X none = 0`, the order of `p` is the least value of `q` plus the order of the
  coefficient of `X none ^ q`.

## References

* S. McCallum, *An improved projection operation for cylindrical algebraic decomposition*,
  in *Quantifier Elimination and Cylindrical Algebraic Decomposition*, Springer (1998),
  pp. 242–268, Section 2 (order of a polynomial at a point, order-invariance).
-/

public section

namespace MvPolynomial

open Finsupp

variable {σ τ R : Type*}

section Taylor

variable [CommSemiring R]

/-- The Taylor shift of a multivariate polynomial at `a`: the substitution `p ↦ p(X + a)` of
`Xᵢ + aᵢ` for each variable `Xᵢ`. The coefficients of `taylor a p` are the Taylor coefficients
of `p` at `a`. -/
noncomputable def taylor (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i ↦ X i + C (a i)

theorem taylor_apply (a : σ → R) (p : MvPolynomial σ R) :
    taylor a p = aeval (fun i ↦ X i + C (a i)) p :=
  (rfl)

@[simp]
theorem taylor_X (a : σ → R) (i : σ) : taylor a (X i) = X i + C (a i) :=
  aeval_X _ _

theorem taylor_C (a : σ → R) (r : R) : taylor a (C r) = C r :=
  aeval_C _ _

/-- Evaluating a Taylor shift at `x` is evaluating at the shifted point `x + a`. -/
theorem aeval_comp_taylor {S : Type*} [CommSemiring S] [Algebra R S] (x : σ → S) (a : σ → R) :
    (aeval x).comp (taylor a) = aeval fun i ↦ x i + algebraMap R S (a i) :=
  algHom_ext fun i ↦ by simp

@[simp]
theorem aeval_taylor {S : Type*} [CommSemiring S] [Algebra R S] (x : σ → S) (a : σ → R)
    (p : MvPolynomial σ R) :
    aeval x (taylor a p) = aeval (fun i ↦ x i + algebraMap R S (a i)) p := by
  rw [← AlgHom.comp_apply, aeval_comp_taylor]

/-- Taylor shifts commute with coefficient maps, with the center mapped along the same
homomorphism. -/
@[simp]
theorem map_taylor {S : Type*} [CommSemiring S] (p : MvPolynomial σ R) (a : σ → R)
    (f : R →+* S) :
    map f (taylor a p) = taylor (fun i ↦ f (a i)) (map f p) := by
  induction p using MvPolynomial.induction_on <;> simp_all

/-- Taylor coefficients depend polynomially on the center. Evaluate the formal center in
`taylor X (map C p)` at `a` to recover each coefficient of `taylor a p`. -/
@[simp]
theorem eval_coeff_taylor_map_C (p : MvPolynomial σ R) (a : σ → R) (v : σ →₀ ℕ) :
    eval a ((taylor (X : σ → MvPolynomial σ R) (map C p)).coeff v) =
      (taylor a p).coeff v := by
  rw [← coeff_map, map_taylor, map_map]
  have h : (eval a).comp (C : R →+* MvPolynomial σ R) = RingHom.id R := by
    ext r
    simp
  simp [h, map_id]

@[simp]
theorem eval_taylor (a x : σ → R) (p : MvPolynomial σ R) :
    eval x (taylor a p) = eval (x + a) p := by
  induction p using MvPolynomial.induction_on <;> simp_all

/-- The constant Taylor coefficient of `p` at `a` is the value of `p` at `a`. -/
@[simp]
theorem constantCoeff_taylor (a : σ → R) (p : MvPolynomial σ R) :
    constantCoeff (taylor a p) = eval a p := by
  rw [← eval_zero, eval_taylor, zero_add]

@[simp]
theorem taylor_zero (p : MvPolynomial σ R) : taylor 0 p = p := by
  induction p using MvPolynomial.induction_on <;> simp_all

theorem taylor_taylor (a b : σ → R) (p : MvPolynomial σ R) :
    taylor a (taylor b p) = taylor (a + b) p := by
  induction p using MvPolynomial.induction_on <;> simp_all [add_assoc]

/-- Renaming the variables commutes with Taylor shifts, with the center pulled back along the
renaming. -/
theorem taylor_rename (f : σ → τ) (b : τ → R) (p : MvPolynomial σ R) :
    taylor b (rename f p) = rename f (taylor (b ∘ f) p) := by
  induction p using MvPolynomial.induction_on <;> simp_all

/-- The Taylor shift does not increase the total degree. -/
theorem totalDegree_taylor_le (a : σ → R) (p : MvPolynomial σ R) :
    (taylor a p).totalDegree ≤ p.totalDegree := by
  rw [taylor_apply]
  refine (totalDegree_aeval_le p fun i _ ↦ ?_).trans_eq (mul_one _)
  exact (totalDegree_add _ _).trans (max_le (TauCeti.totalDegree_X_le i) (by simp))

/-- A Taylor shift changes a polynomial of total degree at most one by a constant. -/
theorem exists_taylor_eq_add_C (v : σ → R) {p : MvPolynomial σ R}
    (hp : p.totalDegree ≤ 1) : ∃ r, taylor v p = p + C r := by
  -- The linear part `ℓ` of `p` is additive, so its Taylor shift is `ℓ + C (ℓ v)`.
  set ℓ := homogeneousComponent 1 p with hℓ
  have hmem : ℓ ∈ homogeneousSubmodule σ R 1 :=
    (mem_homogeneousSubmodule _ _).2 (homogeneousComponent_isHomogeneous 1 p)
  rw [homogeneousSubmodule_one_eq_span_X] at hmem
  have hadd : ℓ.IsAdditive :=
    isAdditive_of_mem_span (by rintro _ ⟨i, rfl⟩; exact isAdditive_X i) hmem
  have htaylor : taylor v ℓ = ℓ + C (aeval v ℓ) := by
    rw [taylor_apply]
    exact (hadd.aeval_add X (C ∘ v)).trans (by rw [aeval_X_left_apply, aeval_C_comp_left])
  have hsum := sum_homogeneousComponent_of_totalDegree_le hp
  rw [Finset.sum_range_succ, Finset.sum_range_one, homogeneousComponent_zero, ← hℓ] at hsum
  refine ⟨aeval v ℓ, ?_⟩
  rw [← hsum, map_add, taylor_C, htaylor, add_assoc]

/-- Partial differentiation commutes with the Taylor shift. -/
@[simp]
theorem pderiv_taylor (a : σ → R) (i : σ) (p : MvPolynomial σ R) :
    pderiv i (taylor a p) = taylor a (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    obtain rfl | hj := eq_or_ne j i
    · simp [hp]
    · simp [hp, pderiv_X_of_ne hj]

/-- The linear Taylor coefficients of `p` at `a` are the values of its partial derivatives:
`[Yᵢ] p(a + Y) = (∂p/∂Xᵢ)(a)`. -/
@[simp]
theorem coeff_single_one_taylor (a : σ → R) (i : σ) (p : MvPolynomial σ R) :
    (taylor a p).coeff (Finsupp.single i 1) = eval a (pderiv i p) := by
  classical
  rw [← constantCoeff_taylor, ← pderiv_taylor, constantCoeff_eq, coeff_pderiv]
  simp

/-- The linear part of the Taylor shift of `p` at `a` is the differential of `p` at `a`: the
degree-one component of `p(a + Y)` is `∑ᵢ (∂p/∂Xᵢ)(a) Yᵢ`. -/
theorem homogeneousComponent_one_taylor [Fintype σ] (a : σ → R) (p : MvPolynomial σ R) :
    homogeneousComponent 1 (taylor a p) = ∑ i, eval a (pderiv i p) • X i := by
  simp [homogeneousComponent_one_eq_sum]

/-- The Taylor shift does not increase the degree in any variable. -/
theorem degreeOf_taylor_le (a : σ → R) (i : σ) (p : MvPolynomial σ R) :
    (taylor a p).degreeOf i ≤ p.degreeOf i := by
  classical
  cases subsingleton_or_nontrivial R
  · simp [Subsingleton.elim (taylor a p) 0]
  conv_lhs => rw [p.as_sum, map_sum]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [taylor_apply, aeval_monomial, algebraMap_eq]
  refine (degreeOf_C_mul_le _ i _).trans ((degreeOf_prod_le i _ _).trans ?_)
  calc ∑ j ∈ m.support, ((X j + C (a j)) ^ m j).degreeOf i
      ≤ ∑ j ∈ m.support, if i = j then m j else 0 := by
        refine Finset.sum_le_sum fun j _ ↦ (degreeOf_pow_le i _ _).trans ?_
        have : (X j + C (a j) : MvPolynomial σ R).degreeOf i ≤ if i = j then 1 else 0 :=
          (degreeOf_add_le i _ _).trans (by simp [degreeOf_X, degreeOf_C])
        split_ifs at this ⊢ <;> simpa using Nat.mul_le_mul_left (m j) this
    _ ≤ m i := by rw [Finset.sum_ite_eq]; split_ifs <;> simp
    _ ≤ p.degreeOf i := monomial_le_degreeOf i hm

/-- Singling out the variable `X₀` commutes with the Taylor shift: shifting `X₀` by `a₀` is the
Taylor shift of the resulting univariate polynomial at `a₀`, and the remaining variables are
shifted coefficientwise. -/
theorem finSuccEquiv_taylor {n : ℕ} (a : Fin (n + 1) → R) (p : MvPolynomial (Fin (n + 1)) R) :
    finSuccEquiv R n (taylor a p) =
      (Polynomial.taylor (C (a 0)) (finSuccEquiv R n p)).map
        (taylor (Fin.tail a) : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R) := by
  have hC (r : R) : finSuccEquiv R n (C r) = Polynomial.C (C r) := by simp [finSuccEquiv_apply]
  induction p using MvPolynomial.induction_on with
  | C r => simp [hC]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i using Fin.cases with
    | zero => simp [hp, hC, finSuccEquiv_X_zero, Polynomial.taylor_mul, Polynomial.map_mul]
    | succ j =>
      simp [hp, hC, finSuccEquiv_X_succ, Polynomial.taylor_mul, Polynomial.map_mul, Fin.tail]

/-- The Taylor coefficients of `p` at `a`, read off after singling out the variable `X₀`: the
coefficient of `X₀ ^ i * Xᵘ` is the coefficient of `Xᵘ` in the Taylor shift at `Fin.tail a` of
the `i`-th coefficient of the univariate Taylor expansion at `a₀`. -/
theorem coeff_taylor_cons {n : ℕ} (a : Fin (n + 1) → R) (p : MvPolynomial (Fin (n + 1)) R)
    (i : ℕ) (u : Fin n →₀ ℕ) :
    (taylor a p).coeff (u.cons i) =
      (taylor (Fin.tail a)
        ((Polynomial.taylor (C (a 0)) (finSuccEquiv R n p)).coeff i)).coeff u := by
  rw [← finSuccEquiv_coeff_coeff, finSuccEquiv_taylor, Polynomial.coeff_map]
  rfl

/-- Moving the last variable `Xₙ` into the coefficients commutes with the Taylor shift: shifting
at `Fin.snoc α β` becomes the Taylor shift at the constant polynomials `α`, followed by the
univariate Taylor shift at `β` of every coefficient. -/
theorem optionEquivRight_rename_finSuccEquivLast_taylor {n : ℕ} (α : Fin n → R) (β : R)
    (f : MvPolynomial (Fin (n + 1)) R) :
    optionEquivRight R (Fin n) (rename finSuccEquivLast (taylor (Fin.snoc α β) f)) =
      map (Polynomial.taylorAlgHom β : Polynomial R →+* Polynomial R)
        (taylor (Polynomial.C ∘ α) (optionEquivRight R (Fin n) (rename finSuccEquivLast f))) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, taylor_X, rename_X]
    congr 1
    cases i using Fin.lastCases with
    | last => simp [Polynomial.taylor_X]
    | cast j => simp

/-- The Taylor coefficients of `f` at `Fin.snoc α β`, read off after moving the last variable
`Xₙ` into the coefficients: the coefficient of `Xᵘ * Xₙ ^ k` is the coefficient of `Xₙ ^ k` in
the univariate Taylor expansion at `β` of the coefficient of `Xᵘ` in the Taylor shift at `α`. -/
theorem coeff_taylor_snoc {n : ℕ} (α : Fin n → R) (β : R) (f : MvPolynomial (Fin (n + 1)) R)
    (u : Fin n →₀ ℕ) (k : ℕ) :
    (taylor (Fin.snoc α β) f).coeff (u.snoc k) =
      (Polynomial.taylor β ((taylor (Polynomial.C ∘ α)
        (optionEquivRight R (Fin n) (rename finSuccEquivLast f))).coeff u)).coeff k := by
  rw [← optionEquivRight_rename_finSuccEquivLast_coeff_coeff,
    optionEquivRight_rename_finSuccEquivLast_taylor, coeff_map]
  simp

/-- Moving the variable `X none` into the coefficients commutes with the Taylor shift at a point
whose `none`-coordinate is zero: the remaining variables are shifted coefficientwise. -/
theorem optionEquivLeft_taylor_elim_zero (a : σ → R) (p : MvPolynomial (Option σ) R) :
    optionEquivLeft R σ (taylor (fun x ↦ x.elim 0 a) p) =
      (optionEquivLeft R σ p).map (taylor a : MvPolynomial σ R →+* MvPolynomial σ R) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, Polynomial.map_mul]

/-- The Taylor coefficients of `p` at a point with `none`-coordinate zero, read off after moving
`X none` into the coefficients: the coefficient of `X none ^ q * Xᵘ` is the coefficient of `Xᵘ`
in the Taylor shift of the `q`-th coefficient of `p` in `X none`. -/
theorem coeff_taylor_elim_zero_optionElim (a : σ → R) (p : MvPolynomial (Option σ) R)
    (u : σ →₀ ℕ) (q : ℕ) :
    (taylor (fun x ↦ x.elim 0 a) p).coeff (u.optionElim q) =
      (taylor a ((optionEquivLeft R σ p).coeff q)).coeff u := by
  rw [← optionEquivLeft_coeff_coeff, optionEquivLeft_taylor_elim_zero, Polynomial.coeff_map,
    AlgHom.coe_toRingHom]

/-- A Taylor shift over a commutative semiring is zero exactly when the original polynomial
is zero. -/
@[simp]
theorem taylor_eq_zero {a : σ → R} {p : MvPolynomial σ R} : taylor a p = 0 ↔ p = 0 := by
  classical
  -- Separate one variable at a time to use univariate Taylor zero reflection.
  have hfin (n : ℕ) : ∀ (q : MvPolynomial (Fin n) R) (b : Fin n → R),
      taylor b q = 0 → q = 0 := by
    induction n with
    | zero =>
      intro q b hq
      obtain ⟨c, rfl⟩ := C_surjective (Fin 0) q
      simpa only [taylor_C] using hq
    | succ n ih =>
      intro q b hq
      apply (finSuccEquiv R n).injective
      rw [map_zero, ← Polynomial.taylor_eq_zero (C (b 0))]
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro k
      rw [Polynomial.coeff_zero]
      apply ih _ (Fin.tail b)
      have h := congrArg (fun f ↦ (finSuccEquiv R n f).coeff k) hq
      simpa only [finSuccEquiv_taylor, Polynomial.coeff_map, map_zero,
        Polynomial.coeff_zero, AlgHom.coe_toRingHom] using h
  constructor
  · intro hp
    -- Every polynomial uses only finitely many of the ambient variables.
    obtain ⟨n, f, hf, q, rfl⟩ := exists_fin_rename p
    rw [taylor_rename, rename_eq_zero_iff_of_injective _ hf] at hp
    rw [hfin _ q _ hp, map_zero]
  · rintro rfl
    exact map_zero _

end Taylor

section TaylorRing

variable [CommRing R]

@[simp]
theorem taylor_neg_taylor (a : σ → R) (p : MvPolynomial σ R) : taylor (-a) (taylor a p) = p := by
  rw [taylor_taylor, neg_add_cancel, taylor_zero]

/-- The Taylor shift at `a` undoes the Taylor shift at `-a`. -/
@[simp]
theorem taylor_taylor_neg (a : σ → R) (p : MvPolynomial σ R) : taylor a (taylor (-a) p) = p := by
  rw [taylor_taylor, add_neg_cancel, taylor_zero]

/-- The Taylor shift `p ↦ p(X + a)` as an algebra automorphism, with inverse the Taylor shift
at `-a`. -/
noncomputable def taylorEquiv (a : σ → R) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (taylor a) (taylor (-a))
    (AlgHom.ext fun _ ↦ taylor_taylor_neg a _) (AlgHom.ext fun _ ↦ taylor_neg_taylor a _)

/-- The automorphism `taylorEquiv a` acts as the Taylor shift `taylor a`. -/
@[simp]
theorem coe_taylorEquiv (a : σ → R) : ⇑(taylorEquiv a) = taylor a :=
  (rfl)

/-- The inverse of `taylorEquiv a` is the Taylor shift at `-a`. -/
@[simp]
theorem taylorEquiv_symm (a : σ → R) : (taylorEquiv a).symm = taylorEquiv (-a) :=
  AlgEquiv.ext fun _ ↦ rfl

/-- Taylor shifts preserve and reflect irreducibility. -/
@[simp]
theorem irreducible_taylor_iff {a : σ → R} {p : MvPolynomial σ R} :
    Irreducible (taylor a p) ↔ Irreducible p :=
  MulEquiv.irreducible_iff (taylorEquiv a)

/-- The Taylor shift preserves the total degree. -/
@[simp]
theorem totalDegree_taylor (a : σ → R) (p : MvPolynomial σ R) :
    (taylor a p).totalDegree = p.totalDegree :=
  (totalDegree_taylor_le a p).antisymm <| by simpa using totalDegree_taylor_le (-a) (taylor a p)

theorem taylor_injective (a : σ → R) : Function.Injective (taylor a) :=
  Function.LeftInverse.injective (taylor_neg_taylor a)

/-- The Taylor shift preserves the degree in each variable. -/
@[simp]
theorem degreeOf_taylor (a : σ → R) (i : σ) (p : MvPolynomial σ R) :
    (taylor a p).degreeOf i = p.degreeOf i :=
  (degreeOf_taylor_le a i p).antisymm <| by
    simpa using degreeOf_taylor_le (-a) i (taylor a p)

/-- **The Taylor shift of a substitution.** Writing `a i = g i (b)` for the image point, the Taylor
shift of `p(g)` at `b` is obtained by substituting `g i (X + b) - a i`, polynomials without
constant term, into the Taylor shift of `p` at `a`: in Taylor coordinates the substitution fixes
the origin. -/
theorem taylor_aeval (g : σ → MvPolynomial τ R) (b : τ → R) (p : MvPolynomial σ R) :
    taylor b (aeval g p) =
      aeval (fun i ↦ taylor b (g i) - C (eval b (g i))) (taylor (fun i ↦ eval b (g i)) p) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  ext i : 1
  simp [taylor]

/-- The translation by `t` acts on polynomials as the Taylor shift at `-t`. -/
theorem constVAdd_smul_eq_taylor [Fintype σ] [DecidableEq σ] (t : σ → R) (p : MvPolynomial σ R) :
    AffineEquiv.constVAdd R (σ → R) t • p = taylor (-t) p := by
  rw [affineEquiv_smul_def]
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) p
  rw [← affineEquiv_smul_def, constVAdd_smul_X, taylor_X, Pi.neg_apply, map_neg, sub_eq_add_neg]

end TaylorRing

section Substitution

variable [CommSemiring R]

/-- Substituting polynomials without constant terms into a polynomial does not decrease its
order. -/
theorem order_coe_le_order_coe_aeval {h : σ → MvPolynomial τ R}
    (hh : ∀ i, constantCoeff (h i) = 0) (q : MvPolynomial σ R) :
    (q : MvPowerSeries σ R).order ≤ (aeval h q : MvPowerSeries τ R).order := by
  conv_rhs => rw [q.as_sum, map_sum, ← coeToMvPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_induction _
    (fun f : MvPowerSeries τ R ↦ (q : MvPowerSeries σ R).order ≤ f.order)
    (fun f g hf hg ↦ (le_min hf hg).trans (MvPowerSeries.min_order_le_add ..)) (by simp)
    fun d hd ↦ ?_
  refine (MvPowerSeries.order_le (d := d) (by simpa using hd)).trans ?_
  rw [aeval_monomial, map_mul, Finsupp.prod, map_prod, coeToMvPowerSeries.ringHom_apply]
  refine le_trans ?_ (le_add_self.trans (MvPowerSeries.le_order_mul ..))
  refine le_trans ?_ (MvPowerSeries.le_order_prod ..)
  rw [degree_apply, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [map_pow, coeToMvPowerSeries.ringHom_apply]
  refine MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _ ?_
  rw [constantCoeff_coe, hh i]

/-- The homogeneous components of a polynomial are those of the power series it defines. -/
@[simp]
theorem coe_homogeneousComponent (n : ℕ) (q : MvPolynomial σ R) :
    ((homogeneousComponent n q : MvPolynomial σ R) : MvPowerSeries σ R) =
      MvPowerSeries.homogeneousComponent n (q : MvPowerSeries σ R) := by
  ext d
  simp [MvPowerSeries.coeff_homogeneousComponent, coeff_homogeneousComponent]

/-- If the polynomials `p` and `q` have orders at least `m` and `n` as power series, the
degree-`(m + n)` component of `p * q` is the product of the degree-`m` component of `p` and the
degree-`n` component of `q`. -/
theorem homogeneousComponent_mul_of_le_order {p q : MvPolynomial σ R} {m n : ℕ}
    (hp : m ≤ (p : MvPowerSeries σ R).order) (hq : n ≤ (q : MvPowerSeries σ R).order) :
    homogeneousComponent (m + n) (p * q) =
      homogeneousComponent m p * homogeneousComponent n q := by
  rw [← coe_inj, coe_homogeneousComponent, coe_mul, coe_mul, coe_homogeneousComponent,
    coe_homogeneousComponent, MvPowerSeries.homogeneousComponent_mul_of_le_order hp hq]

/-- Renaming the variables of a polynomial along an injective map does not change its order as a
power series. -/
theorem order_coe_rename {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    ((rename f p : MvPolynomial τ R) : MvPowerSeries τ R).order =
      (p : MvPowerSeries σ R).order := by
  refine eq_of_forall_le_iff fun n ↦ ?_
  rw [MvPowerSeries.le_order_iff, MvPowerSeries.le_order_iff]
  refine ⟨fun h d hd ↦ ?_, fun h d hd ↦ ?_⟩
  · simpa only [coeff_coe, coeff_rename_mapDomain f hf] using
      h (d.mapDomain f) (by simpa only [degree_mapDomain] using hd)
  · simp only [coeff_coe]
    exact coeff_rename_eq_zero f _ d fun u hu ↦ by
      simpa only [coeff_coe] using h u (by simpa only [← hu, degree_mapDomain] using hd)

end Substitution

section SubstitutionRing

variable [CommRing R]

/-- Substituting polynomials into a polynomial and viewing the result as a power series is the
power-series substitution of the corresponding power series. -/
theorem coe_aeval_eq_subst (h : σ → MvPolynomial τ R) (q : MvPolynomial σ R) :
    ((aeval h q : MvPolynomial τ R) : MvPowerSeries τ R) =
      MvPowerSeries.subst (fun i ↦ (h i : MvPowerSeries τ R)) (q : MvPowerSeries σ R) := by
  rw [MvPowerSeries.subst_coe]
  simpa using comp_aeval_apply (coeToMvPowerSeries.algHom R) q (f := h)

/-- The case of finitely many variables of `homogeneousComponent_aeval_of_le_order`, by power-series
substitution. -/
private theorem homogeneousComponent_aeval_of_le_order_of_finite [Finite σ] {q : MvPolynomial σ R}
    {n : ℕ} (hq : n ≤ (q : MvPowerSeries σ R).order) {h : σ → MvPolynomial τ R}
    (hh : ∀ i, constantCoeff (h i) = 0) :
    homogeneousComponent n (aeval h q) =
      aeval (fun i ↦ homogeneousComponent 1 (h i)) (homogeneousComponent n q) := by
  rw [← coe_inj, coe_homogeneousComponent, coe_aeval_eq_subst, coe_aeval_eq_subst,
    coe_homogeneousComponent,
    MvPowerSeries.homogeneousComponent_subst_of_le_order hq
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp [hh i]) fun i ↦ by simp [hh i]]
  simp only [coe_homogeneousComponent]

/-- **The lowest-degree component of a substitution.** If `q` has order at least `n` and the
polynomials `h i` have no constant terms, the degree-`n` component of `q(h)` is the degree-`n`
component of `q` evaluated at the linear parts of the `h i`. -/
theorem homogeneousComponent_aeval_of_le_order {q : MvPolynomial σ R} {n : ℕ}
    (hq : n ≤ (q : MvPowerSeries σ R).order) {h : σ → MvPolynomial τ R}
    (hh : ∀ i, constantCoeff (h i) = 0) :
    homogeneousComponent n (aeval h q) =
      aeval (fun i ↦ homogeneousComponent 1 (h i)) (homogeneousComponent n q) := by
  -- `q` involves only finitely many variables: reduce to the finite case by renaming.
  obtain ⟨s, q, rfl⟩ := exists_finset_rename q
  have hq' : n ≤ (q : MvPowerSeries s R).order := by
    rwa [order_coe_rename Subtype.val_injective] at hq
  rw [aeval_rename, ← rename_homogeneousComponent, aeval_rename]
  exact homogeneousComponent_aeval_of_le_order_of_finite hq' fun i ↦ hh i

end SubstitutionRing

section OrderAt

section CommSemiring

variable [CommSemiring R] {p q : MvPolynomial σ R} {a : σ → R}

/-- The order of vanishing of `p` at `a`: the least total degree of a nonzero Taylor coefficient
of `p` at `a`, and `⊤` if there is none. -/
noncomputable def orderAt (p : MvPolynomial σ R) (a : σ → R) : ℕ∞ :=
  (taylor a p : MvPowerSeries σ R).order

theorem orderAt_def (p : MvPolynomial σ R) (a : σ → R) :
    p.orderAt a = (taylor a p : MvPowerSeries σ R).order :=
  (rfl)

/-- `p` has order at least `n` at `a` exactly when every Taylor coefficient of `p` at `a` of
total degree less than `n` vanishes. -/
theorem le_orderAt_iff {n : ℕ∞} :
    n ≤ p.orderAt a ↔ ∀ d : σ →₀ ℕ, (d.degree : ℕ∞) < n → (taylor a p).coeff d = 0 := by
  simp only [orderAt_def, MvPowerSeries.le_order_iff, coeff_coe]

theorem orderAt_le {d : σ →₀ ℕ} (h : (taylor a p).coeff d ≠ 0) : p.orderAt a ≤ d.degree :=
  MvPowerSeries.order_le (by simpa using h)

/-- `p` has order at least `n + 1` at `a` exactly when it has order at least `n` there and the
degree-`n` homogeneous component of its Taylor shift is zero. -/
theorem succ_le_orderAt_iff_le_orderAt_and_homogeneousComponent_eq_zero {n : ℕ} :
    ((n + 1 : ℕ) : ℕ∞) ≤ p.orderAt a ↔
      n ≤ p.orderAt a ∧ homogeneousComponent n (taylor a p) = 0 := by
  rw [orderAt_def, ← coe_eq_zero_iff, coe_homogeneousComponent]
  refine ⟨fun h ↦ ?_, fun h ↦ MvPowerSeries.succ_le_order_of_homogeneousComponent_eq_zero h.1 h.2⟩
  have hn := (Nat.cast_lt.mpr n.lt_succ_self).trans_le h
  exact ⟨hn.le, MvPowerSeries.homogeneousComponent_of_lt_order_eq_zero hn⟩

/-- `p` has order exactly `n` at `a` when `n` is the least total degree of a nonzero Taylor
coefficient of `p` at `a`: some Taylor coefficient of total degree `n` is nonzero, and every
Taylor coefficient of smaller total degree vanishes. -/
theorem orderAt_eq_coe_iff {n : ℕ} :
    p.orderAt a = n ↔ (∃ d, (taylor a p).coeff d ≠ 0 ∧ d.degree = n) ∧
      ∀ d : σ →₀ ℕ, d.degree < n → (taylor a p).coeff d = 0 := by
  simp [orderAt_def, MvPowerSeries.order_eq_nat]

@[simp]
theorem orderAt_zero (a : σ → R) : (0 : MvPolynomial σ R).orderAt a = ⊤ := by
  simp [orderAt_def]

/-- The order of `p` at `a` is zero exactly when `p` does not vanish at `a`. -/
theorem orderAt_eq_zero_iff : p.orderAt a = 0 ↔ eval a p ≠ 0 := by
  rw [← not_iff_not, not_not, ← Ne, orderAt_def,
    MvPowerSeries.order_ne_zero_iff_constCoeff_eq_zero, constantCoeff_coe, constantCoeff_taylor]

/-- The order of `p` at `a` is positive exactly when `p` vanishes at `a`. -/
theorem orderAt_pos_iff : 0 < p.orderAt a ↔ eval a p = 0 := by
  rw [pos_iff_ne_zero, Ne, orderAt_eq_zero_iff, not_not]

/-- Equal orders of vanishing give the same zero pattern at the two points. -/
theorem _root_.TauCeti.eval_eq_zero_iff_of_orderAt_eq {x y : σ → R}
    (h : p.orderAt x = p.orderAt y) : eval x p = 0 ↔ eval y p = 0 := by
  rw [← orderAt_pos_iff, h, orderAt_pos_iff]

theorem orderAt_C_of_ne_zero {r : R} (hr : r ≠ 0) (a : σ → R) : (C r).orderAt a = 0 :=
  orderAt_eq_zero_iff.mpr (by simpa using hr)

@[simp]
theorem orderAt_one [Nontrivial R] (a : σ → R) : (1 : MvPolynomial σ R).orderAt a = 0 := by
  simpa using orderAt_C_of_ne_zero (one_ne_zero (α := R)) a

/-- The coordinate function `Xᵢ` vanishes to order one at a point with `aᵢ = 0`, and does not
vanish at any other point. -/
@[simp]
theorem orderAt_X [Nontrivial R] (a : σ → R) (i : σ) [Decidable (a i = 0)] :
    (X i : MvPolynomial σ R).orderAt a = if a i = 0 then 1 else 0 := by
  split_ifs with h
  · simp [orderAt_def, taylor_X, h]
  · exact orderAt_eq_zero_iff.mpr (by simpa using h)

theorem min_orderAt_le_orderAt_add (p q : MvPolynomial σ R) (a : σ → R) :
    min (p.orderAt a) (q.orderAt a) ≤ (p + q).orderAt a := by
  simpa [orderAt_def] using MvPowerSeries.min_order_le_add

theorem le_orderAt_mul (p q : MvPolynomial σ R) (a : σ → R) :
    p.orderAt a + q.orderAt a ≤ (p * q).orderAt a := by
  simpa [orderAt_def] using MvPowerSeries.le_order_mul

/-- The order of `p ^ n` at `a` is at least `n` times the order of `p` at `a`, over any
commutative semiring. -/
theorem le_orderAt_pow (p : MvPolynomial σ R) (a : σ → R) (n : ℕ) :
    n • p.orderAt a ≤ (p ^ n).orderAt a := by
  simpa [orderAt_def] using MvPowerSeries.le_order_pow n

/-- The order of a finite product at `a` is at least the sum of the orders of its factors, over
any commutative semiring. -/
theorem le_orderAt_prod {ι : Type*} (p : ι → MvPolynomial σ R) (s : Finset ι) (a : σ → R) :
    ∑ i ∈ s, (p i).orderAt a ≤ (∏ i ∈ s, p i).orderAt a := by
  simpa only [orderAt_def, ← coeToMvPowerSeries.ringHom_apply, map_prod] using
    MvPowerSeries.le_order_prod (fun i ↦ (taylor a (p i) : MvPowerSeries σ R)) s

/-- A monomial vanishes at `a` to order at least the sum of its exponents along any set of
variables vanishing at `a`. -/
theorem sum_le_orderAt_monomial (e : σ →₀ ℕ) (c : R) {a : σ → R} {s : Finset σ}
    (hs : ∀ i ∈ s, a i = 0) :
    ((∑ i ∈ s, e i : ℕ) : ℕ∞) ≤ (monomial e c).orderAt a := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim (monomial e c) 0]
  calc ((∑ i ∈ s, e i : ℕ) : ℕ∞) = ∑ i ∈ s ∩ e.support, (e i : ℕ∞) := by
        rw [Nat.cast_sum]
        exact (Finset.sum_subset Finset.inter_subset_left fun i hi hi' ↦ by
          simp_all [Finsupp.mem_support_iff]).symm
    _ ≤ ∑ i ∈ s ∩ e.support, (X i ^ e i : MvPolynomial σ R).orderAt a :=
        Finset.sum_le_sum fun i hi ↦ (le_orderAt_pow _ a _).trans' <| by
          simp [hs i (Finset.mem_inter.mp hi).1]
    _ ≤ ∑ i ∈ e.support, (X i ^ e i : MvPolynomial σ R).orderAt a :=
        Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ ≤ (∏ i ∈ e.support, X i ^ e i : MvPolynomial σ R).orderAt a := le_orderAt_prod _ _ a
    _ ≤ (monomial e c).orderAt a := by
        rw [monomial_eq, Finsupp.prod]
        exact le_add_self.trans (le_orderAt_mul _ _ a)

/-- Associated polynomials have the same order at every point. -/
theorem orderAt_eq_of_associated (h : Associated p q) (a : σ → R) :
    p.orderAt a = q.orderAt a := by
  obtain ⟨u, rfl⟩ := h
  refine le_antisymm (le_self_add.trans (le_orderAt_mul _ _ _)) ?_
  calc (p * u).orderAt a ≤ (p * u).orderAt a + (↑u⁻¹ : MvPolynomial σ R).orderAt a := le_self_add
    _ ≤ (p * u * ↑u⁻¹).orderAt a := le_orderAt_mul _ _ _
    _ = p.orderAt a := by rw [Units.mul_inv_cancel_right]

/-- The order of the Taylor shift of `p` at `a` is the order of `p` at the translated point. -/
@[simp]
theorem orderAt_taylor (a b : σ → R) (p : MvPolynomial σ R) :
    (taylor a p).orderAt b = p.orderAt (b + a) := by
  rw [orderAt_def, orderAt_def, taylor_taylor]

/-- Mapping the coefficients along an injective ring homomorphism does not change the order, at
the image of the point. -/
theorem orderAt_map {S : Type*} [CommSemiring S] {f : R →+* S} (hf : Function.Injective f)
    (p : MvPolynomial σ R) (a : σ → R) :
    (map f p).orderAt (fun i ↦ f (a i)) = p.orderAt a := by
  refine eq_of_forall_le_iff fun n ↦ ?_
  simp only [le_orderAt_iff, ← map_taylor, coeff_map, map_eq_zero_iff f hf]

/-- Translating the distinguished variable of a polynomial family by `r` translates its ambient
order: with the distinguished variable as the coordinate `0`, the order of `p(X + r)` at `(t, a)`
is the order of `p` at `(t + r, a)`. -/
@[simp]
theorem _root_.Polynomial.orderAt_comp_X_add_C {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) R))
    (r t : R) (a : Fin n → R) :
    ((finSuccEquiv R n).symm (p.comp (Polynomial.X + Polynomial.C (C r)))).orderAt
        (Fin.cons t a) =
      ((finSuccEquiv R n).symm p).orderAt (Fin.cons (t + r) a) := by
  have hid : (taylor (0 : Fin n → R) : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R) =
      RingHom.id _ :=
    RingHom.ext taylor_zero
  have hshift : (finSuccEquiv R n).symm (p.comp (Polynomial.X + Polynomial.C (C r))) =
      taylor (Fin.cons r 0) ((finSuccEquiv R n).symm p) := by
    apply (finSuccEquiv R n).injective
    rw [AlgEquiv.apply_symm_apply, finSuccEquiv_taylor, AlgEquiv.apply_symm_apply, Fin.cons_zero,
      Fin.tail_cons, hid, Polynomial.map_id, Polynomial.taylor_apply]
  rw [hshift, orderAt_taylor]
  congr 1
  ext i
  cases i using Fin.cases <;> simp

/-- Over a semiring without zero divisors, the order of a product is the sum of the orders. -/
theorem orderAt_mul [NoZeroDivisors R] (p q : MvPolynomial σ R) (a : σ → R) :
    (p * q).orderAt a = p.orderAt a + q.orderAt a := by
  simp [orderAt_def, MvPowerSeries.order_mul]

/-- Over a nontrivial semiring without zero divisors, the order of `p ^ n` at `a` is `n` times
its order at `a`. -/
theorem orderAt_pow [NoZeroDivisors R] [Nontrivial R] (p : MvPolynomial σ R) (a : σ → R)
    (n : ℕ) : (p ^ n).orderAt a = n • p.orderAt a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, orderAt_mul, ih, succ_nsmul]

/-- Over a nontrivial semiring without zero divisors, the order of a finite product is the sum of
the orders of its factors. -/
theorem orderAt_prod [NoZeroDivisors R] [Nontrivial R] {ι : Type*}
    (p : ι → MvPolynomial σ R) (s : Finset ι) (a : σ → R) :
    (∏ i ∈ s, p i).orderAt a = ∑ i ∈ s, (p i).orderAt a := by
  simpa only [orderAt_def, ← coeToMvPowerSeries.ringHom_apply, map_prod] using
    MvPowerSeries.order_prod (fun i ↦ (taylor a (p i) : MvPowerSeries σ R)) s

/-- Over a semiring without zero divisors, a monomial with nonzero coefficient vanishes at `a` to
order the sum of its exponents of the variables vanishing at `a`. -/
theorem orderAt_monomial [NoZeroDivisors R] (e : σ →₀ ℕ) {c : R} (hc : c ≠ 0) (a : σ → R)
    [DecidablePred fun i ↦ a i = 0] :
    (monomial e c).orderAt a = ((∑ i ∈ e.support with a i = 0, e i : ℕ) : ℕ∞) := by
  have : Nontrivial R := ⟨⟨c, 0, hc⟩⟩
  rw [monomial_eq, orderAt_mul, orderAt_C_of_ne_zero hc, zero_add, Finsupp.prod, orderAt_prod,
    Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [orderAt_pow, orderAt_X]
  split_ifs <;> simp

/-- Over a semiring without zero divisors, a monomial vanishes at a point `a` to at least the
order it has at a point `b` if every coordinate vanishing at `b` vanishes at `a`. -/
theorem orderAt_monomial_le_orderAt_monomial [NoZeroDivisors R] (e : σ →₀ ℕ) (c : R)
    {a b : σ → R} (h : ∀ i, b i = 0 → a i = 0) :
    (monomial e c).orderAt b ≤ (monomial e c).orderAt a := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [orderAt_monomial e hc, orderAt_monomial e hc, Nat.cast_le]
  exact Finset.sum_le_sum_of_subset (Finset.monotone_filter_right _ fun i _ ↦ h i)

/-- Renaming the variables along an injective map does not change the order. -/
theorem orderAt_rename {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R)
    (b : τ → R) : (rename f p).orderAt b = p.orderAt (b ∘ f) := by
  rw [orderAt_def, orderAt_def, taylor_rename]
  exact order_coe_rename hf _

/-- Substituting `aᵢ + X (f i)` for the variable `Xᵢ`, along an injective map `f`, preserves the
order: the order of the substituted polynomial at the origin is the order of `p` at `a`. -/
theorem orderAt_aeval_C_add_X {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R)
    (a : σ → R) : (aeval (fun i ↦ C (a i) + X (f i)) p).orderAt (0 : τ → R) = p.orderAt a := by
  have h : aeval (fun i ↦ C (a i) + X (f i)) p = rename f (taylor a p) := by
    rw [taylor_apply, ← AlgHom.comp_apply]
    congr 1
    ext i
    simp [add_comm]
  rw [h, orderAt_rename hf, orderAt_taylor]
  simp

/-- A zero at which some partial derivative is nonzero has ambient order one. -/
theorem orderAt_eq_one_of_eval_pderiv_ne_zero (hp : eval a p = 0) {i : σ}
    (hi : eval a (pderiv i p) ≠ 0) : p.orderAt a = 1 := by
  refine le_antisymm ?_ (by simpa only [Order.one_le_iff_pos, orderAt_pos_iff] using hp)
  simpa only [degree_single, Nat.cast_one] using
    orderAt_le (d := single i 1) (coeff_single_one_taylor a i p ▸ hi)

open Classical in
/-- If the fiber through a point is separable, its ambient order is one at a zero
and zero otherwise. No degree preservation in nearby fibers is needed. -/
@[simp]
theorem orderAt_eq_ite_of_separable_map_finSuccEquiv [Nontrivial R] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) R) (a : Fin (n + 1) → R)
    (hsep : ((finSuccEquiv R n p).map (eval (Fin.tail a))).Separable) :
    p.orderAt a = if eval a p = 0 then 1 else 0 := by
  classical
  split_ifs with hp
  · apply orderAt_eq_one_of_eval_pderiv_ne_zero hp (i := 0)
    rw [← Fin.cons_self_tail a, eval_eq_eval_mv_eval', ← finSuccEquiv'_zero,
      finSuccEquiv'_pderiv, finSuccEquiv'_zero, ← Polynomial.derivative_map]
    have hroot : ((finSuccEquiv R n p).map (eval (Fin.tail a))).eval (a 0) = 0 := by
      rwa [← eval_eq_eval_mv_eval', Fin.cons_self_tail]
    simpa using hsep.eval₂_derivative_ne_zero (RingHom.id R) hroot
  · exact orderAt_eq_zero_iff.mpr hp

/-- Only the zero polynomial has infinite order at a point. -/
@[simp]
theorem orderAt_eq_top_iff : p.orderAt a = ⊤ ↔ p = 0 := by
  simp [orderAt_def, MvPowerSeries.order_eq_top_iff, coe_eq_zero_iff]

/-- A nonzero polynomial vanishes at each point to order at most its total degree. -/
theorem orderAt_le_totalDegree (hp : p ≠ 0) (a : σ → R) : p.orderAt a ≤ p.totalDegree := by
  obtain ⟨d, hd⟩ := ne_zero_iff.1 (taylor_eq_zero.not.2 hp : taylor a p ≠ 0)
  calc p.orderAt a ≤ d.degree := orderAt_le hd
    _ ≤ p.totalDegree := by
      exact_mod_cast (le_totalDegree (mem_support_iff.2 hd)).trans (totalDegree_taylor_le a p)

/-- `p` has order at least `n` at the origin exactly when every exponent in the support of `p` has
total degree at least `n`. -/
theorem natCast_le_orderAt_zero_iff {n : ℕ} :
    (n : ℕ∞) ≤ p.orderAt 0 ↔ ∀ γ ∈ p.support, n ≤ γ.degree := by
  simp only [le_orderAt_iff, taylor_zero, Nat.cast_lt, mem_support_iff]
  exact forall_congr' fun γ ↦ by rw [← not_lt, not_imp_not]

/-- For a nonzero natural number `c`, `n ≤ c ord₀(p)` exactly when every exponent `γ` in the
support of `p` satisfies `n ≤ c |γ|`. -/
theorem natCast_le_mul_orderAt_zero_iff {c n : ℕ} (hc : c ≠ 0) :
    (n : ℕ∞) ≤ c * p.orderAt 0 ↔ ∀ γ ∈ p.support, n ≤ c * γ.degree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [ENat.mul_top (by exact_mod_cast hc : (c : ℕ∞) ≠ 0)]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (orderAt_eq_top_iff.not.mpr hp)
  obtain ⟨⟨γ₀, hγ₀, hdeg⟩, hmin⟩ := orderAt_eq_coe_iff.mp hm.symm
  rw [taylor_zero] at hγ₀ hmin
  rw [← hm, ← Nat.cast_mul, Nat.cast_le]
  refine ⟨fun h γ hγ ↦ h.trans (Nat.mul_le_mul_left c (not_lt.mp fun hlt ↦ ?_)),
    fun h ↦ hdeg ▸ h γ₀ (mem_support_iff.mpr hγ₀)⟩
  exact mem_support_iff.mp hγ (hmin γ hlt)

/-- The order of `p` at a point on the hypersurface `X none = 0` is the least value of `q` plus
the order of the coefficient of `X none ^ q`. -/
theorem orderAt_elim_zero (p : MvPolynomial (Option σ) R) (a : σ → R) :
    p.orderAt (fun x ↦ x.elim 0 a) =
      ⨅ q : ℕ, (q + ((optionEquivLeft R σ p).coeff q).orderAt a) := by
  -- For a fixed `q`, the bound `n ≤ q + ord(c)` tests the Taylor coefficients of `c` shifted
  -- by `q` in degree.
  have key (c : MvPolynomial σ R) (q : ℕ) (n : ℕ∞) :
      n ≤ q + c.orderAt a ↔ ∀ u : σ →₀ ℕ, (q + u.degree : ℕ∞) < n → (taylor a c).coeff u = 0 := by
    rw [← tsub_le_iff_left, le_orderAt_iff]
    exact forall_congr' fun u ↦ by rw [(ENat.addLECancellable_natCast q).lt_tsub_iff_left]
  refine eq_of_forall_le_iff fun n ↦ ?_
  simp only [le_iInf_iff, key, le_orderAt_iff]
  constructor
  · intro h q u hu
    rw [← coeff_taylor_elim_zero_optionElim]
    exact h _ (by rwa [degree_optionElim, Nat.cast_add])
  · intro h d hd
    rw [← optionElim_some d, coeff_taylor_elim_zero_optionElim]
    exact h _ _ (by rwa [← Nat.cast_add, ← degree_optionElim, optionElim_some])

/-- At a point on the hypersurface `X none = 0`, `p` has order at least `d` exactly when, for
each `q < d`, the coefficient of `X none ^ q` has order at least `d - q`. -/
theorem natCast_le_orderAt_elim_zero_iff (p : MvPolynomial (Option σ) R) (a : σ → R) (d : ℕ) :
    (d : ℕ∞) ≤ p.orderAt (fun x ↦ x.elim 0 a) ↔
      ∀ q < d, ((d - q : ℕ) : ℕ∞) ≤ ((optionEquivLeft R σ p).coeff q).orderAt a := by
  rw [orderAt_elim_zero, le_iInf_iff]
  refine forall_congr' fun q ↦ ?_
  rw [← tsub_le_iff_left, ← ENat.natCast_sub]
  refine ⟨fun h _ ↦ h, fun h ↦ ?_⟩
  by_cases hq : q < d
  · exact h hq
  · simp [Nat.sub_eq_zero_of_le (not_lt.mp hq)]

/-- A partial derivative lowers the order at a point by at most one. -/
theorem le_orderAt_pderiv {n : ℕ∞} (h : n + 1 ≤ p.orderAt a) (i : σ) :
    n ≤ (pderiv i p).orderAt a := by
  rw [orderAt_def] at h ⊢
  rw [← pderiv_taylor, ← MvPowerSeries.pderiv_coe]
  exact MvPowerSeries.le_order_pderiv h i

/-- The `k`-th iterated partial derivative along `Xᵢ` lowers the order at a point by at most
`k`. -/
theorem le_orderAt_iterate_pderiv {n : ℕ∞} (i : σ) (k : ℕ) (h : n + k ≤ p.orderAt a) :
    n ≤ ((pderiv i)^[k] p).orderAt a := by
  induction k generalizing n with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_orderAt_pderiv (ih (by rwa [Nat.cast_succ, ← add_assoc, add_right_comm] at h)) i

/-- An iterated partial derivative of length less than the order of `p` at `a` vanishes at `a`. -/
theorem eval_iterate_pderiv_eq_zero_of_lt_orderAt (i : σ) {k : ℕ} (h : (k : ℕ∞) < p.orderAt a) :
    eval a ((pderiv i)^[k] p) = 0 := by
  refine orderAt_pos_iff.mp (Order.one_le_iff_pos.mp (le_orderAt_iterate_pderiv i k ?_))
  rw [add_comm]
  exact Order.add_one_le_of_lt h

/-- If `p` has order at least `k` at `a` and its `k`-th partial derivative along `Xᵢ` does not
vanish there, then `p` has order exactly `k` at `a`. -/
theorem orderAt_eq_of_eval_iterate_pderiv_ne_zero {i : σ} {k : ℕ}
    (h : (k : ℕ∞) ≤ p.orderAt a) (hi : eval a ((pderiv i)^[k] p) ≠ 0) :
    p.orderAt a = k :=
  le_antisymm (not_lt.mp fun hlt ↦ hi (eval_iterate_pderiv_eq_zero_of_lt_orderAt i hlt)) h

/-- **Order one of the contact derivative.** If `p` has order at least `k + 1` at `a` and its
`(k + 1)`-st partial derivative along `Xᵢ` does not vanish there, then the `k`-th partial
derivative along `Xᵢ` has order exactly one at `a`: it vanishes at `a` and its derivative along
`Xᵢ` does not. Over a field this is the condition for `∂ᵏp/∂Xᵢᵏ = 0` to define a smooth
hypersurface at `a`. -/
theorem orderAt_iterate_pderiv_eq_one {i : σ} {k : ℕ} (h : ((k + 1 : ℕ) : ℕ∞) ≤ p.orderAt a)
    (hi : eval a ((pderiv i)^[k + 1] p) ≠ 0) : ((pderiv i)^[k] p).orderAt a = 1 := by
  refine orderAt_eq_one_of_eval_pderiv_ne_zero
    (eval_iterate_pderiv_eq_zero_of_lt_orderAt i (lt_of_lt_of_le ?_ h)) (i := i) ?_
  · exact_mod_cast k.lt_succ_self
  · rwa [← Function.iterate_succ_apply' (pderiv i)]

end CommSemiring

section CommRing

variable [CommRing R] {p q : MvPolynomial σ R} {a : σ → R}

@[simp]
theorem orderAt_neg (p : MvPolynomial σ R) (a : σ → R) : (-p).orderAt a = p.orderAt a := by
  simp only [orderAt_def, map_neg, ← coeToMvPowerSeries.ringHom_apply, MvPowerSeries.order_neg]

/-- The coordinate function `Xᵢ - aᵢ` vanishes to order one at `a`. -/
theorem orderAt_X_sub_C [Nontrivial R] (a : σ → R) (i : σ) : (X i - C (a i)).orderAt a = 1 := by
  simp [orderAt_def, taylor_X]

/-- Substitution does not decrease the order: if `g` maps the point `b` to `a`, that is,
`eval b (g i) = a i` for every `i`, then the order of `aeval g p` at `b` is at least the order
of `p` at `a`. -/
theorem orderAt_le_orderAt_aeval (g : σ → MvPolynomial τ R) (b : τ → R)
    (p : MvPolynomial σ R) : p.orderAt (fun i ↦ eval b (g i)) ≤ (aeval g p).orderAt b := by
  rw [orderAt_def, orderAt_def, taylor_aeval]
  exact order_coe_le_order_coe_aeval (fun i ↦ by simp) _

end CommRing

section Derivative

variable [CommSemiring R] [IsAddTorsionFree R] {p : MvPolynomial σ R} {a : σ → R}

/-- Over a commutative semiring without additive torsion, `p` has order at least `n + 1` at `a`,
for `n : ℕ∞`, if and only if `p` vanishes at `a` and every partial derivative has order at least
`n` there. -/
theorem succ_le_orderAt_iff {n : ℕ∞} :
    n + 1 ≤ p.orderAt a ↔
      eval a p = 0 ∧ ∀ i, n ≤ (pderiv i p).orderAt a := by
  rw [orderAt_def, MvPowerSeries.succ_le_order_iff, constantCoeff_coe, constantCoeff_taylor]
  simp only [orderAt_def, MvPowerSeries.pderiv_coe, pderiv_taylor]

/-- Over a commutative semiring without additive torsion, `p` has order at least `n` at `a` if and
only if, for every list `l` of fewer than `n` variables, the iterated partial derivative of `p`
along `l` vanishes at `a`. -/
theorem le_orderAt_iff_eval_foldl_pderiv {n : ℕ} :
    (n : ℕ∞) ≤ p.orderAt a ↔
      ∀ l : List σ, l.length < n → eval a (l.foldl (fun q i ↦ pderiv i q) p) = 0 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, succ_le_orderAt_iff, ih]
    refine ⟨fun ⟨h0, h⟩ l hl ↦ ?_, fun h ↦ ⟨h [] (by simp), fun i l hl ↦
      h (i :: l) (by simpa using hl)⟩⟩
    cases l with
    | nil => exact h0
    | cons i l => exact h i l (by simpa using hl)

/-- Over a commutative semiring without additive torsion, the order of `p` at a point is determined
by which iterated partial derivatives of `p`, of order at most its total degree, vanish there:
if the same ones vanish at `a` and at `b`, then `p` has the same order at `a` and at `b`. -/
theorem orderAt_eq_of_forall_eval_foldl_pderiv_eq_zero_iff {b : σ → R}
    (h : ∀ l : List σ, l.length ≤ p.totalDegree →
      (eval a (l.foldl (fun q i ↦ pderiv i q) p) = 0 ↔
        eval b (l.foldl (fun q i ↦ pderiv i q) p) = 0)) :
    p.orderAt a = p.orderAt b := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  -- Up to the total degree, the order is detected by the iterated derivatives in `h`, and the
  -- order of a nonzero polynomial never exceeds its total degree.
  have key {m : ℕ} (hm : m ≤ p.totalDegree) :
      (m : ℕ∞) ≤ p.orderAt a ↔ (m : ℕ∞) ≤ p.orderAt b := by
    simp only [le_orderAt_iff_eval_foldl_pderiv]
    exact forall_congr' fun l ↦ forall_congr' fun hl ↦ h l (by omega)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (orderAt_eq_top_iff.not.2 hp : p.orderAt a ≠ ⊤)
  obtain ⟨k', hk'⟩ := ENat.ne_top_iff_exists.1 (orderAt_eq_top_iff.not.2 hp : p.orderAt b ≠ ⊤)
  have hka : k ≤ p.totalDegree := by exact_mod_cast hk ▸ orderAt_le_totalDegree hp a
  have hkb : k' ≤ p.totalDegree := by exact_mod_cast hk' ▸ orderAt_le_totalDegree hp b
  rw [← hk, ← hk'] at key ⊢
  exact le_antisymm ((key hka).1 le_rfl) ((key hkb).2 le_rfl)

end Derivative

end OrderAt

end MvPolynomial
