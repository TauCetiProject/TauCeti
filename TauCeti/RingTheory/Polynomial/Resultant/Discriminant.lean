/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Localization
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.PowerBasis
public import TauCeti.RingTheory.Polynomial.RootEnumeration

/-!
# The discriminant of a polynomial as a product over pairs of roots

Mathlib defines `Polynomial.discr f` as the determinant of `f.sylvesterDeriv`, corrected by the
sign `(-1) ^ (n * (n - 1) / 2)` with `n = f.natDegree`. The division-free relation is that the
resultant of `f` and `f.derivative` equals this sign times `f.leadingCoeff * f.discr`
(`Polynomial.resultant_deriv`). What that definition does not say is what the discriminant
measures. This file proves the classical root-product formula

`(∏ i, (X - C (r i))).discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2`

for a finite ordered family of roots `r : ι → R` over an arbitrary commutative ring, together with
the consequences that read the formula: base change, and the criterion for a monic polynomial to be
separable. It also gives the coefficient formula for the discriminant of a quartic. The
depressed specialization of that formula is used to compare a quartic with its cubic resolvent.

## Main results

* `Polynomial.discr_one`: the discriminant of `1` is `1`.
* `Polynomial.discr_prod_X_sub_C`, `Polynomial.discr_prod_X_sub_C_eq_sq`: the root-product
  formula, in its squared-product form and in the form `discr = δ ^ 2` for the Vandermonde-like
  product `δ = ∏_{i < j} (rᵢ - rⱼ)`. The second is the shape the discriminant test for
  containment in the alternating group is stated with, since a Galois automorphism permutes the
  roots and multiplies `δ` by the sign of that permutation.
* `Polynomial.discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq`: the formula for any
  full-degree root enumeration `r : ι → L`, retaining the leading-coefficient factor.
* `Polynomial.Monic.discr_eq_prod_roots_sub_sq`: the same formula for a monic polynomial,
  written against an enumeration `r : ι → L` of its root multiset over an extension.
* `TauCeti.discrSqrt`, `TauCeti.discrSqrt_ne_zero`, `Polynomial.Monic.discrSqrt_sq`: the product
  of the differences of a numbering of the distinct roots, its nonvanishing, and the fact that
  its square is the discriminant for a monic polynomial with such a numbering.
* `TauCeti.algebraMap_discr_eq_leadingCoeff_pow_mul_discrSqrt_sq`: for a degree-sized root
  numbering over a domain, the discriminant is the root-difference square times the indicated
  power of the leading coefficient, with an arbitrary commutative coefficient ring.
* `TauCeti.leadingCoeff_pow_mul_discrSqrt_sq`: the corresponding scaled root-difference product
  is a square root of the discriminant, including degree zero and annihilating base change.
* `Polynomial.Monic.discr_eq_neg_one_pow_mul_resultant_deriv`: for a monic polynomial, the
  discriminant is `(-1) ^ (n * (n - 1) / 2)` times the resultant of `f` and its derivative.
* `Polynomial.Monic.prod_roots_eval_derivative`: the product of the derivative over the root
  multiset, which is the discriminant up to the same sign. This is the shape in which the
  discriminant of a minimal polynomial is a norm. For a non-monic polynomial of positive degree,
  `Polynomial.leadingCoeff_pow_mul_prod_roots_eval_derivative` keeps track of the leading
  coefficient.
* `Polynomial.Monic.discr_mul`: the product formula for discriminants, with the square of the
  resultant as its cross term.
* `Polynomial.discr_prod_of_monic`: the same formula for a finite product of monic polynomials,
  with the pairwise resultants as cross terms.
* `Polynomial.discr_X_pow_sub_C`: the discriminant of a binomial `X ^ n - C a`.
* `TauCeti.not_isSquare_discr_X_pow_five_sub_C`: the discriminant `3125a⁴` of a pure quintic
  `X ^ 5 - C a` over `ℚ` with `a ≠ 0` is not a square.
* `Polynomial.discr_C_mul_of_natDegree_eq`, `Polynomial.discr_C_mul`,
  `TauCeti.isSquare_discr_iff_mem_range`: the scaling law and square-root criterion for a
  not-necessarily-monic polynomial. Scaling holds over any commutative ring when the degree is
  preserved, in particular for a nonzero scalar without zero divisors; the square-root criterion
  uses a base field and a domain containing the roots.
* `Polynomial.discr_map_of_natDegree_eq`, `Polynomial.Monic.discr_map`: base change whenever the
  degree is preserved, with monicity as a convenient sufficient condition.
* `Polynomial.Monic.isUnit_discr_iff`, `Polynomial.Monic.discr_ne_zero_iff`,
  `Polynomial.Monic.discr_ne_zero_iff_separable_map`: a monic polynomial is separable exactly
  when its discriminant is a unit; over a field that reads `discr f ≠ 0`, and over a ring
  embedding into a field `K` (such as a domain into its fraction field) the criterion passes to `K`.
* `Polynomial.Monic.squarefree_of_discr_ne_zero`: over a domain, a monic polynomial with nonzero
  discriminant is squarefree.
* `Polynomial.discr_ne_zero_iff`: over a field, a nonzero polynomial that need not be monic is
  separable exactly when its discriminant is nonzero.
* `Multiset.prod_map_prod_map_sub_erase_eq_neg_one_pow_mul_discr`: for a multiset `R` over a
  commutative ring, the discriminant of `∏_{w ∈ R} (X - w)` is up to sign the product
  `∏_{w ∈ R} ∏_{u ∈ R ∖ w} (w - u)` of the differences.
* `Multiset.discr_prod_X_sub_C_eq_zero_of_not_nodup`: over a commutative ring, that discriminant
  vanishes when `R` has a repeated element.
* `Multiset.discr_prod_X_sub_C_ne_zero_iff`: over an integral domain, that discriminant vanishes
  exactly when `R` has a repeated element.
* `Finset.prod_prod_erase_sub_eq_neg_one_pow_mul_discr`: the same product formula for
  `∏_{w ∈ s} (X - g w)`, indexed by a finite set.
* `Squarefree.discr_ne_zero`, `Squarefree.resultant_derivative_ne_zero`: a squarefree polynomial
  over a domain whose polynomials form a decomposition monoid and whose fraction field is perfect
  (such as a GCD domain of characteristic zero) has nonzero discriminant, and nonzero resultant with
  its derivative.
* `Polynomial.separable_map_iff_map_discr_ne_zero`,
  `Polynomial.separable_map_zmod_iff_not_dvd_discr`,
  `Polynomial.Monic.separable_map_zmod_iff_not_dvd_discr`: the same criterion read along a ring
  homomorphism into a field, and its specialization to reduction of an integral polynomial modulo
  a prime not dividing the leading coefficient, in particular of a monic one.
* `Polynomial.Monic.resultant_deriv_eq_zero_iff`: over a field, the resultant of a monic
  polynomial and its derivative vanishes exactly when the polynomial is not separable.
* `Polynomial.discr_eq_discrim_of_degree_eq_two`: the discriminant of a quadratic is Mathlib's
  `discrim` of its coefficients, `b ^ 2 - 4ac`, and
  `Polynomial.Monic.discr_eq_discrim_of_natDegree_eq_two` is its monic case `b ^ 2 - 4c`.
* `Cubic.toPoly_discr`: the two discriminants of a cubic with nonzero leading coefficient agree,
  so that `Cubic.discr` and `Polynomial.discr` may be used interchangeably in degree three.
* `Polynomial.discr_of_natDegree_eq_four`, `Polynomial.Monic.discr_of_natDegree_eq_four`,
  `TauCeti.discr_depressedQuartic`: the coefficient formula for a quartic, its monic case and
  its depressed specialization, used to compare quartic and resolvent discriminants and to
  identify the discriminant of a binary quartic form.
* `Algebra.discr_powerBasis_eq_minpoly_discr`: the algebra discriminant of a power basis agrees
  with the polynomial discriminant of the minimal polynomial of its generator.
## Implementation notes

The root-product formula for linear factors is deduced directly over an arbitrary commutative ring
from the iterated product formula `Polynomial.discr_prod_of_monic` together with
`Polynomial.resultant_X_sub_C_left`.

The separability criterion is *not* a universal identity, and the failure is recorded here:
`Polynomial.not_separable_X_pow_two_sub_one` shows that `X ^ 2 - 1` over `ℤ` has nonzero
discriminant `4` and is not `Polynomial.Separable`. Over a domain the criterion is therefore
formulated after passage to a field into which the ring embeds, in particular a fraction field.

## References

* H. Cohen, *A Course in Computational Algebraic Number Theory*, §3.3.2 and §6.3.
* S. Lang, *Algebra*, third edition, Chapter IV, §8.
-/

public section

open Finset Polynomial TauCeti

namespace Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The discriminant of `1` is `1`. -/
@[simp]
theorem discr_one : (1 : R[X]).discr = 1 := by
  simpa using discr_C (R := R) 1

namespace Monic

variable {R : Type*} [CommRing R]

/-- For a monic polynomial, the resultant of `f` and `f.derivative`, taken at the degree bounds
`f.natDegree` and `f.natDegree - 1` that the Sylvester matrix of the discriminant uses, is the
discriminant up to the sign `(-1) ^ (n * (n - 1) / 2)`.

This is the monic case of `Polynomial.resultant_deriv`: the leading coefficient of that lemma is
`1`, and its positive-degree hypothesis is unnecessary, the constant polynomial `1` being
covered. -/
theorem resultant_deriv {f : R[X]} (hf : f.Monic) :
    f.resultant f.derivative f.natDegree (f.natDegree - 1) =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr := by
  rcases Nat.eq_zero_or_pos f.natDegree with h | h
  · obtain rfl := eq_one_of_monic_natDegree_zero hf h
    simp
  · rw [Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp h), hf.leadingCoeff,
      mul_one]

/-- The discriminant of a monic polynomial is, up to the sign `(-1) ^ (n * (n - 1) / 2)`, the
resultant of `f` and `f.derivative` at the degree bounds `f.natDegree` and `f.natDegree - 1`. -/
theorem discr_eq_neg_one_pow_mul_resultant_deriv {f : R[X]} (hf : f.Monic) :
    f.discr = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      f.resultant f.derivative f.natDegree (f.natDegree - 1) := by
  rw [hf.resultant_deriv, ← mul_assoc, ← mul_pow]
  simp

end Monic

/-- **The discriminant of a binomial.** Over any commutative ring,
`discr (X ^ n - C a) = (-1) ^ (n (n - 1) / 2) · nⁿ · (-a) ^ (n - 1)`; for `n = 0` both sides
are `1`. -/
@[simp] theorem discr_X_pow_sub_C (a : R) (n : ℕ) :
    (X ^ n - C a).discr = (-1) ^ (n * (n - 1) / 2) * (n : R) ^ n * (-a) ^ (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero, ← C_1, ← C_sub, discr_C]
    simp
  nontriviality R
  have hderiv : (X ^ n - C a).derivative = C (n : R) * X ^ (n - 1) := by
    simp [derivative_X_pow]
  have hcoeff : (X ^ n - C a).coeff 0 = -a := by
    simp [coeff_X_pow, Ne.symm hn]
  -- The extra sign `(-1) ^ (n * (n - 1))` from `resultant_X_pow_right` is `1` since `n * (n - 1)`
  -- is even.
  rw [(monic_X_pow_sub_C a hn).discr_eq_neg_one_pow_mul_resultant_deriv, natDegree_X_pow_sub_C,
    hderiv, resultant_C_mul_right, resultant_X_pow_right _ _ _ (natDegree_X_pow_sub_C a).le,
    hcoeff, (Nat.even_mul_pred_self n).neg_one_pow]
  ring

end Polynomial

namespace TauCeti

/-- The discriminant `3125a⁴` of a pure quintic `X⁵ - a` over `ℚ`, with `a ≠ 0`, is not a
square in `ℚ`. -/
theorem not_isSquare_discr_X_pow_five_sub_C {a : ℚ} (ha : a ≠ 0) :
    ¬ IsSquare (X ^ 5 - C a : ℚ[X]).discr := by
  rw [discr_X_pow_sub_C]
  rintro ⟨r, hr⟩
  have h5 : IsSquare (5 : ℚ) := ⟨r / (25 * a ^ 2), by
    rw [div_mul_div_comm, eq_div_iff (by positivity)]
    linear_combination hr⟩
  exact absurd h5 (by norm_num)

end TauCeti

namespace Polynomial

section Reindex

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Mapping coefficients preserves `sylvesterDeriv` after transporting its degree-dependent
indices. -/
theorem sylvesterDeriv_map {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) :
    Matrix.reindex (finCongr (by rw [hdeg])) (finCongr (by rw [hdeg]))
      (f.map φ).sylvesterDeriv = φ.mapMatrix f.sylvesterDeriv := by
  classical
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, sylvesterDeriv, hdeg]
  by_cases hzero : f.natDegree = 0
  · simp [hzero]
  · simp [hzero, hdeg, Matrix.updateRow_apply, Fin.ext_iff, sylvester, derivative_map,
      Fin.addCases, apply_ite φ]

/-- Scaling coefficients by `a` without changing the degree scales every row of `sylvesterDeriv`
except the last by `a`, after transporting its degree-dependent indices. -/
theorem sylvesterDeriv_C_mul {f : R[X]} (a : R)
    (hdeg : (C a * f).natDegree = f.natDegree) :
    Matrix.reindex (finCongr (by rw [hdeg])) (finCongr (by rw [hdeg]))
      (C a * f).sylvesterDeriv =
      Matrix.diagonal (fun i : Fin (f.natDegree - 1 + f.natDegree) ↦
        if (i : ℕ) = 2 * f.natDegree - 2 then 1 else a) * f.sylvesterDeriv := by
  by_cases hzero : f.natDegree = 0
  · ext i
    exact absurd i.isLt (by omega)
  have hsyl (m n : ℕ) (i j : Fin (m + n)) :
      sylvester (C a * f).derivative (C a * f) m n i j =
        a * sylvester f.derivative f m n i j := by
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, coeff_C_mul, mul_ite, mul_zero]
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right, derivative_C_mul, coeff_C_mul,
        mul_ite, mul_zero]
  have hcong : ∀ {m : ℕ} (hm : m = f.natDegree) (i j : Fin (f.natDegree - 1 + f.natDegree)),
      sylvester f.derivative f (m - 1) m (Fin.cast (by rw [hm]) i) (Fin.cast (by rw [hm]) j) =
        sylvester f.derivative f (f.natDegree - 1) f.natDegree i j := by
    rintro _ rfl _ _; rfl
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_mul, sylvesterDeriv,
    hdeg, hzero, ↓reduceDIte, Matrix.updateRow_apply, Fin.ext_iff, finCongr_symm, finCongr_apply,
    Fin.val_cast]
  by_cases hi : (i : ℕ) = 2 * f.natDegree - 2
  · simp only [hi, ↓reduceIte, one_mul]
  · simp only [hi, ↓reduceIte]
    rw [hsyl, hcong hdeg]

end Reindex

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Base change of the discriminant along a ring morphism that preserves the degree. -/
theorem discr_map_of_natDegree_eq {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) :
    (f.map φ).discr = φ f.discr := by
  classical
  simp only [discr, hdeg, map_mul, map_pow, map_neg, map_one]
  congr 1
  rw [RingHom.map_det]
  let e : Fin ((f.map φ).natDegree - 1 + (f.map φ).natDegree) ≃
      Fin (f.natDegree - 1 + f.natDegree) := finCongr (by rw [hdeg])
  rw [← Matrix.det_reindex_self e]
  congr 1
  exact sylvesterDeriv_map φ hdeg

/-- Scaling a polynomial of degree `n` by a constant `a` without changing its degree scales its
discriminant by `a ^ (2 * n - 2)`. -/
theorem discr_C_mul_of_natDegree_eq {f : R[X]} (a : R)
    (hdeg : (C a * f).natDegree = f.natDegree) :
    (C a * f).discr = a ^ (2 * f.natDegree - 2) * f.discr := by
  by_cases hzero : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hzero, ← C_mul, discr_C, discr_C]
    simp
  simp only [discr, hdeg]
  let e : Fin ((C a * f).natDegree - 1 + (C a * f).natDegree) ≃
      Fin (f.natDegree - 1 + f.natDegree) := finCongr (by rw [hdeg])
  rw [← Matrix.det_reindex_self e, sylvesterDeriv_C_mul a hdeg, Matrix.det_mul,
    Matrix.det_diagonal, mul_assoc]
  congr 2
  rw [Finset.prod_ite]
  simp only [prod_const_one, one_mul, prod_const]
  congr 1
  have hfilt : (univ.filter fun i : Fin (f.natDegree - 1 + f.natDegree) ↦
      ¬ (i : ℕ) = 2 * f.natDegree - 2) = univ.erase ⟨2 * f.natDegree - 2, by omega⟩ := by
    ext i; simp [Fin.ext_iff]
  simp only [hfilt, card_erase_of_mem, mem_univ, card_univ, Fintype.card_fin]
  omega

/-- Over a commutative ring without zero divisors, scaling a polynomial of degree `n` by a nonzero
constant `a` scales its discriminant by `a ^ (2 * n - 2)`. -/
theorem discr_C_mul [NoZeroDivisors R] {f : R[X]} (a : R) (ha : a ≠ 0) :
    (C a * f).discr = a ^ (2 * f.natDegree - 2) * f.discr :=
  discr_C_mul_of_natDegree_eq a (natDegree_C_mul ha)

namespace Monic

/-- Base change of the discriminant along a ring morphism, for a monic polynomial. Monicity
ensures that the degree is preserved. -/
@[simp]
theorem discr_map {f : R[X]} (hf : f.Monic) (φ : R →+* S) :
    (f.map φ).discr = φ f.discr := by
  nontriviality S
  exact discr_map_of_natDegree_eq φ (hf.natDegree_map φ)

/-- The resultant of `f * g` against its derivative, at the natural degree bounds, is the product of
the resultants `res(f, f')`, `res(f, g)`, `res(g, f)` and `res(g, g')` for monic `f` and `g` of
positive degree. -/
private theorem resultant_mul_derivative_eq {f g : R[X]} (hf : f.Monic) (hg : g.Monic)
    (hf0 : f.natDegree ≠ 0) (hg0 : g.natDegree ≠ 0) :
    (f * g).resultant (f * g).derivative (f.natDegree + g.natDegree)
        (f.natDegree + g.natDegree - 1) =
      f.resultant f.derivative * f.resultant g * (g.resultant f * g.resultant g.derivative) := by
  -- All resultants against `(f * g).derivative` are taken at the single degree bound `d`, which
  -- is the degree bound `Polynomial.discr` uses for `f * g`; the next block records that every
  -- polynomial the argument feeds to a resultant stays inside that bound.
  let d := f.natDegree + g.natDegree - 1
  have hdeg : (f * g).natDegree = f.natDegree + g.natDegree := hf.natDegree_mul hg
  have hderiv : (f * g).derivative.natDegree ≤ d := by
    dsimp only [d]
    rw [← hdeg]
    exact natDegree_derivative_le _
  have hpf : g.derivative.natDegree + f.natDegree ≤ d := by
    have := natDegree_derivative_le g
    dsimp only [d]
    omega
  have hpg : f.derivative.natDegree + g.natDegree ≤ d := by
    have := natDegree_derivative_le f
    dsimp only [d]
    omega
  have hpf' : f.natDegree + g.derivative.natDegree ≤ d := by omega
  have hmul_f : (f.derivative * g).natDegree ≤ d := natDegree_mul_le.trans hpg
  have hmul_g : (f * g.derivative).natDegree ≤ d := natDegree_mul_le.trans hpf'
  -- Step 1: expand `(f * g)' = f' * g + f * g'`. Against `f` the second summand is a multiple of
  -- `f`, so it drops out of the resultant, leaving `res(f, f') * res(f, g)`; against `g` the
  -- first summand drops out symmetrically.
  have hresf : f.resultant (f * g).derivative f.natDegree d =
      f.resultant f.derivative * f.resultant g := by
    rw [derivative_mul, resultant_add_mul_right _ _ _ _ _ hpf le_rfl,
      hf.resultant_of_le hmul_f,
      ← hf.resultant_of_le natDegree_mul_le,
      resultant_mul_right _ _ _ _ le_rfl]
  have hresg : g.resultant (f * g).derivative g.natDegree d =
      g.resultant f * g.resultant g.derivative := by
    rw [derivative_mul, mul_comm f.derivative g, add_comm,
      resultant_add_mul_right _ _ _ _ _ hpg le_rfl,
      hg.resultant_of_le hmul_g,
      ← hg.resultant_of_le natDegree_mul_le,
      resultant_mul_right _ _ _ _ le_rfl]
  -- Step 2: multiplicativity of the resultant in its left argument turns
  -- `res(f * g, (f * g)')` into the product of the two resultants just computed.
  have hmul := resultant_mul_left f g (f * g).derivative d hderiv
  rw [hresf, hresg] at hmul
  exact hmul

/-- The discriminant of a product of monic polynomials is the product of their discriminants and
the square of their resultant. -/
theorem discr_mul {f g : R[X]} (hf : f.Monic) (hg : g.Monic) :
    (f * g).discr = f.discr * g.discr * (f.resultant g) ^ 2 := by
  -- A monic factor of degree zero is `1`, and both sides are then the discriminant of the other
  -- factor; the argument below needs both degrees positive.
  by_cases hf0 : f.natDegree = 0
  · obtain rfl := eq_one_of_monic_natDegree_zero hf hf0
    simp
  by_cases hg0 : g.natDegree = 0
  · obtain rfl := eq_one_of_monic_natDegree_zero hg hg0
    simp
  have hdeg : (f * g).natDegree = f.natDegree + g.natDegree := hf.natDegree_mul hg
  have hmul := resultant_mul_derivative_eq hf hg hf0 hg0
  -- Step 3: read each resultant of a polynomial against its own derivative as a discriminant,
  -- and swap the arguments of the crossed resultant `res(g, f)`.
  have hfd : f.resultant f.derivative =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr := by
    rw [← hf.resultant_of_le (natDegree_derivative_le f),
      hf.resultant_deriv]
  have hgd : g.resultant g.derivative =
      (-1) ^ (g.natDegree * (g.natDegree - 1) / 2) * g.discr := by
    rw [← hg.resultant_of_le (natDegree_derivative_le g),
      hg.resultant_deriv]
  have hcomm : g.resultant f = (-1) ^ (g.natDegree * f.natDegree) * f.resultant g :=
    resultant_comm g f g.natDegree f.natDegree
  -- Step 4: the same reading on the left-hand side produces the sign
  -- `(-1) ^ ((m + n) * (m + n - 1) / 2)`. The triangular number of a sum splits as the two
  -- triangular numbers plus the cross term `m * n` — Vandermonde's identity `Nat.add_choose_eq`
  -- at `k = 2` — so that sign is the two signs collected in Step 3 together with `(-1) ^ (m * n)`
  -- from `hcomm`. All of them cancel, being units.
  have htriangle : ∀ m n : ℕ,
      (m + n) * (m + n - 1) / 2 = m * (m - 1) / 2 + n * (n - 1) / 2 + m * n := by
    intro m n
    have h := Nat.add_choose_eq m n 2
    simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Nat.choose_two_right] at h
    omega
  have hdisc := (hf.mul hg).resultant_deriv
  rw [hdeg] at hdisc
  rw [hmul, hfd, hgd, hcomm,
    htriangle, pow_add, pow_add] at hdisc
  ring_nf at hdisc
  have hu : IsUnit (((-1 : R) ^ (f.natDegree * g.natDegree)) *
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      (-1) ^ (g.natDegree * (g.natDegree - 1) / 2)) :=
    ((isUnit_one.neg.pow _).mul (isUnit_one.neg.pow _)).mul (isUnit_one.neg.pow _)
  apply hu.mul_right_injective
  ring_nf
  convert hdisc.symm using 1
  ring

end Monic

/-- The discriminant of a finite product of monic polynomials is the product of their
discriminants and the square of the product of their pairwise resultants. This is
`Polynomial.Monic.discr_mul` iterated; the pairs are taken once each, ordered by the index. -/
theorem discr_prod_of_monic {ι : Type*} [LinearOrder ι] (s : Finset ι) (f : ι → R[X])
    (hf : ∀ i ∈ s, (f i).Monic) :
    (∏ i ∈ s, f i).discr =
      (∏ i ∈ s, (f i).discr) * (∏ j ∈ s, ∏ i ∈ s with i < j, (f i).resultant (f j)) ^ 2 := by
  nontriviality R
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    -- Split off the largest index `m`: its resultants with the earlier factors are exactly the
    -- new pairs, and no earlier pair involves it.
    have hms : m ∉ s := fun h ↦ (hm m h).false
    have hf' : ∀ i ∈ s, (f i).Monic := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hP : (∏ i ∈ s, f i).Monic := monic_prod_of_monic _ _ hf'
    rw [prod_insert hms, mul_comm, hP.discr_mul (hf m (mem_insert_self m s)), ih hf',
      resultant_prod_left s f (f m) _
        (by rw [prod_eq_one fun i hi ↦ (hf' i hi).leadingCoeff]; exact one_ne_zero) le_rfl,
      prod_insert hms, prod_insert hms]
    have hnew : ∏ i ∈ insert m s with i < m, (f i).resultant (f m) =
        ∏ i ∈ s, (f i).resultant (f m) := by
      rw [filter_insert, filter_true_of_mem hm]
      simp
    have hold : ∀ j ∈ s, ∏ i ∈ insert m s with i < j, (f i).resultant (f j) =
        ∏ i ∈ s with i < j, (f i).resultant (f j) := fun j hj ↦ by
      rw [filter_insert]
      simp [not_lt.mpr (hm j hj).le]
    rw [hnew, prod_congr rfl hold]
    ring

/-! ### The root-product formula -/

/-- For a polynomial of positive degree `n` that splits, the product of the derivative over the
root multiset, scaled by `lc(f) ^ (n - 1)`, is `lc(f)` times the discriminant, up to the sign
`(-1) ^ (n * (n - 1) / 2)`. -/
theorem leadingCoeff_pow_mul_prod_roots_eval_derivative [IsDomain R] {f : R[X]}
    (hf : 0 < f.degree) (hs : f.Splits) :
    f.leadingCoeff ^ (f.natDegree - 1) * (f.roots.map fun a ↦ eval a f.derivative).prod =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.discr := by
  rw [← resultant_eq_prod_eval f f.derivative (f.natDegree - 1) (natDegree_derivative_le f) hs,
    resultant_deriv hf]

namespace Monic

/-- For a monic polynomial that splits, the product of the derivative over the root multiset is
the discriminant, up to the sign `(-1) ^ (n * (n - 1) / 2)`. This is the monic case of
`Polynomial.leadingCoeff_pow_mul_prod_roots_eval_derivative`, where the polynomial `1` of degree
zero is also covered. After base change and identification of the roots with conjugates, this
yields the corresponding norm formula. -/
theorem prod_roots_eval_derivative [IsDomain R] {f : R[X]} (hf : f.Monic)
    (hs : f.Splits) : (f.roots.map fun a ↦ eval a f.derivative).prod =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr := by
  rcases Nat.eq_zero_or_pos f.natDegree with h | h
  · obtain rfl := eq_one_of_monic_natDegree_zero hf h
    simp
  · simpa [hf.leadingCoeff] using
      leadingCoeff_pow_mul_prod_roots_eval_derivative (natDegree_pos_iff_degree_pos.mp h) hs

end Monic

/-- The root-product formula, in the form `discr f = δ ^ 2` for the product `δ` of the differences
of the roots taken over pairs `i < j`. This is the form the discriminant test for containment in
the alternating group reads: a permutation of the roots multiplies `δ` by its sign. -/
theorem discr_prod_X_sub_C_eq_sq {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] (r : ι → R) :
    (∏ i, (X - C (r i))).discr = (∏ i, ∏ j ∈ Ioi i, (r i - r j)) ^ 2 := by
  nontriviality R
  rw [discr_prod_of_monic univ _ fun i _ ↦ monic_X_sub_C (r i)]
  have h1 : ∀ i : ι, (X - C (r i)).discr = 1 :=
    fun i ↦ discr_of_degree_eq_one (degree_X_sub_C (r i))
  have hres : ∀ i j : ι, (X - C (r i)).resultant (X - C (r j)) = r i - r j := fun i j ↦ by
    simp
  simp only [h1, prod_const_one, one_mul, hres]
  congr 1
  refine Finset.prod_comm' (s := univ) (t := fun j ↦ univ.filter (· < j))
    (t' := univ) (s' := fun i ↦ Ioi i) ?_
  simp [mem_Ioi]

/-- **The root-product formula for the discriminant.** The discriminant of a product of linear
factors is the square of the Vandermonde-like product of the differences of the roots. This is a
universal polynomial identity, so it holds over any commutative ring, with the roots repeated
according to multiplicity. -/
theorem discr_prod_X_sub_C {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] (r : ι → R) :
    (∏ i, (X - C (r i))).discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  rw [discr_prod_X_sub_C_eq_sq, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_pow _ 2 _).symm

section RootEnumeration

variable {R L : Type*} [CommRing R] [CommRing L] [IsDomain L] [Algebra R L] {f : R[X]}

/-- The discriminant is the product of squared root differences, weighted by the leading
coefficient. A full-degree root enumeration may repeat roots and includes zero and annihilating
base change in degree zero. -/
theorem discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] {r : ι → L} (hr : IsRootEnumeration f r)
    (hdeg : f.natDegree ≤ Fintype.card ι) :
    algebraMap R L f.discr = algebraMap R L f.leadingCoeff ^ (2 * f.natDegree - 2) *
      ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  have hcard : Fintype.card ι = f.natDegree := le_antisymm hr.card_le_natDegree hdeg
  by_cases hzero : f.map (algebraMap R L) = 0
  · have hfdeg : f.natDegree = 0 := by simpa [hzero] using (hr.natDegree_map hdeg).symm
    have hdiscr : f.discr = 1 := by rw [eq_C_of_natDegree_eq_zero hfdeg, discr_C]
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (hcard.trans hfdeg)
    simp [hdiscr, hfdeg, Finset.prod_of_isEmpty]
  · have hnonzero : algebraMap R L f.leadingCoeff ≠ 0 := by
      rw [← hr.leadingCoeff_map hdeg]
      exact leadingCoeff_ne_zero.mpr hzero
    have hpdeg : (∏ i, (X - C (r i))).natDegree = f.natDegree := by simp [hcard]
    rw [← discr_map_of_natDegree_eq (algebraMap R L) (hr.natDegree_map hdeg),
      hr.map_eq_C_mul_prod_X_sub_C hdeg,
      discr_C_mul _ hnonzero, hpdeg, discr_prod_X_sub_C]

/-- For a full enumeration of the real roots, the product of pairwise distances is the
square root of the discriminant divided by the leading coefficient factor. -/
theorem prod_abs_roots_sub_eq_sqrt_discr_div {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] {f : ℝ[X]} {r : ι → ℝ} (hr : IsRootEnumeration f r)
    (hdeg : f.natDegree ≤ Fintype.card ι) :
    ∏ i, ∏ j ∈ Ioi i, |r i - r j| = √f.discr / |f.leadingCoeff| ^ (f.natDegree - 1) := by
  have hc : |f.leadingCoeff| ^ (f.natDegree - 1) ≠ 0 := by
    by_cases hf : f = 0
    · simp [hf]
    · exact pow_ne_zero _ (abs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf))
  have hd : f.discr = (f.leadingCoeff ^ (f.natDegree - 1) *
      ∏ i, ∏ j ∈ Ioi i, (r i - r j)) ^ 2 := by
    rw [mul_pow, ← pow_mul, show (f.natDegree - 1) * 2 = 2 * f.natDegree - 2 by omega]
    simpa only [Algebra.algebraMap_self_apply, Finset.prod_pow] using
      discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr hdeg
  rw [hd, Real.sqrt_sq_eq_abs, abs_mul, abs_pow, mul_div_cancel_left₀ _ hc]
  simp only [abs_prod]

end RootEnumeration

namespace Monic

variable {R : Type*} [CommRing R]

/-- **The root-product formula for a monic polynomial.** Enumerate the roots of a monic `f` over an
extension `L`, with multiplicity, as `r : ι → L` with at least `f.natDegree` entries. Then the
discriminant of `f` is the square of the Vandermonde-like product of the differences of the roots.
Having at least `f.natDegree` entries in the enumeration already says that `f` splits over `L`, so
no splitting hypothesis appears. -/
theorem discr_eq_prod_roots_sub_sq {L ι : Type*} [CommRing L] [IsDomain L]
    [Algebra R L] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderTop ι] {f : R[X]}
    (hf : f.Monic) {r : ι → L} (hr : IsRootEnumeration f r)
    (hdeg : f.natDegree ≤ Fintype.card ι) :
    algebraMap R L f.discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  simpa [hf.leadingCoeff] using
    discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr hdeg

end Monic

end Polynomial

/-! ### The square root of the discriminant -/

namespace TauCeti

section DiscrSqrt

section Domain

variable {F : Type*} [CommRing F] {E : Type*} [CommRing E] [IsDomain E] [Algebra F E] {f : F[X]}

/-- The product `∏_{i < j} (rᵢ - rⱼ)` of the differences of the roots of `f` in `E`, taken along a
numbering `e` of the root set.

For monic `f` this is a square root of the discriminant, by
`Polynomial.Monic.discrSqrt_sq`. In general, `TauCeti.leadingCoeff_pow_mul_discrSqrt_sq` gives a
square root after scaling by the indicated power of the leading coefficient. It is only *a*
square root: `TauCeti.discrSqrt_trans` shows that
changing the numbering by an odd permutation changes the sign. The root set carries no order, so
the numbering is an explicit argument and is never fixed globally. -/
def discrSqrt (e : Fin f.natDegree ≃ f.rootSet E) : E :=
  ∏ i, ∏ j ∈ Ioi i, ((e i : E) - (e j : E))

/-- The unfolding equation for the square root of the discriminant. -/
theorem discrSqrt_def (e : Fin f.natDegree ≃ f.rootSet E) :
    discrSqrt e = ∏ i, ∏ j ∈ Ioi i, ((e i : E) - (e j : E)) := (rfl)

/-- Renumbering the roots by a permutation `π` multiplies the product of the root differences by
the sign of `π`. This is the alternating behaviour that makes the discriminant test work. -/
@[simp]
theorem discrSqrt_trans (e : Fin f.natDegree ≃ f.rootSet E) (π : Equiv.Perm (Fin f.natDegree)) :
    discrSqrt (π.trans e) = Equiv.Perm.sign π • discrSqrt e := by
  have h := π.prod_Ioi_comp_eq_sign_mul_prod
    (f := fun i j ↦ ((e i : E) - (e j : E))) fun i j ↦ (neg_sub _ _).symm
  simp only [discrSqrt_def, Equiv.trans_apply, h, Units.smul_def, zsmul_eq_mul]

/-- The product of the differences of a numbering of distinct roots is nonzero. -/
theorem discrSqrt_ne_zero (e : Fin f.natDegree ≃ f.rootSet E) :
    discrSqrt e ≠ 0 := by
  rw [discrSqrt_def]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  rw [sub_ne_zero]
  intro hij
  have : e i = e j := Subtype.ext hij
  exact (Finset.mem_Ioi.mp hj).ne (e.injective this)

end Domain

section Numbering

variable {F E : Type*} [CommRing F] [CommRing E] [IsDomain E] [Algebra F E] {f : F[X]}

/-- The root-difference product computes the discriminant, with the leading-coefficient factor,
for any degree-sized root numbering, including an annihilating base change in degree zero. -/
theorem algebraMap_discr_eq_leadingCoeff_pow_mul_discrSqrt_sq
    (e : Fin f.natDegree ≃ f.rootSet E) :
    algebraMap F E f.discr =
      algebraMap F E f.leadingCoeff ^ (2 * f.natDegree - 2) * discrSqrt e ^ 2 := by
  simpa only [discrSqrt_def, Finset.prod_pow] using
    discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq
      (isRootEnumeration_numbering e) (by simp)

/-- Multiplying the root-difference product by the indicated power of the leading coefficient
gives a square root of the discriminant, without a monicity hypothesis. -/
theorem leadingCoeff_pow_mul_discrSqrt_sq (e : Fin f.natDegree ≃ f.rootSet E) :
    (algebraMap F E f.leadingCoeff ^ (f.natDegree - 1) * discrSqrt e) ^ 2 =
      algebraMap F E f.discr := by
  have hexp : (f.natDegree - 1) * 2 = 2 * f.natDegree - 2 := by omega
  rw [algebraMap_discr_eq_leadingCoeff_pow_mul_discrSqrt_sq e, mul_pow, ← pow_mul, hexp]

end Numbering

section NonmonicField

variable {F : Type*} [Field F] {f : F[X]}

/-- Given a degree-sized numbering of the root set, the discriminant is a square in the base
field exactly when the product of root differences in an extension domain comes from the base
field. No Galois hypothesis is needed, and the zero polynomial is included. -/
theorem isSquare_discr_iff_mem_range {E : Type*} [CommRing E] [IsDomain E] [Algebra F E]
    (e : Fin f.natDegree ≃ f.rootSet E) :
    IsSquare f.discr ↔ discrSqrt e ∈ Set.range (algebraMap F E) := by
  let c : F := f.leadingCoeff ^ (f.natDegree - 1)
  have hc : c ≠ 0 := by
    by_cases hf : f = 0
    · simp [c, hf]
    · exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)
  -- Scaling by a nonzero base-field element preserves membership in the base field.
  have hmem : c • discrSqrt e ∈ Set.range (algebraMap F E) ↔
      discrSqrt e ∈ Set.range (algebraMap F E) := by
    simpa only [Subalgebra.mem_toSubmodule, Algebra.mem_bot] using
      (⊥ : Subalgebra F E).toSubmodule.smul_mem_iff (x := discrSqrt e) hc
  have hdiscr : (c • discrSqrt e) ^ 2 = algebraMap F E f.discr := by
    simpa only [c, Algebra.smul_def, map_pow] using leadingCoeff_pow_mul_discrSqrt_sq e
  rw [← hmem]
  -- Two elements with equal squares differ only by sign in the extension domain.
  constructor
  · rintro ⟨a, ha⟩
    have hs : (c • discrSqrt e) * (c • discrSqrt e) =
        algebraMap F E a * algebraMap F E a := by
      rw [← map_mul, ← ha, ← sq, hdiscr]
    rcases mul_self_eq_mul_self_iff.mp hs with hs | hs
    · exact ⟨a, hs.symm⟩
    · exact ⟨-a, by rw [map_neg, ← hs]⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, (algebraMap F E).injective ?_⟩
    rw [map_mul, ha, ← sq, hdiscr]

end NonmonicField

end DiscrSqrt

end TauCeti

namespace Polynomial.Monic

section Domain

variable {F : Type*} [CommRing F] {E : Type*} [CommRing E] [IsDomain E] [Algebra F E] {f : F[X]}

/-- The defining property: the square of the product of the root differences is the discriminant.
-/
@[simp]
theorem discrSqrt_sq (hf : f.Monic)
    (e : Fin f.natDegree ≃ f.rootSet E) :
    discrSqrt e ^ 2 = algebraMap F E f.discr := by
  simpa [hf.leadingCoeff] using leadingCoeff_pow_mul_discrSqrt_sq e

end Domain

end Polynomial.Monic

/-! ### Separability -/

namespace Polynomial

variable {R : Type*} [CommRing R]

namespace Monic

/-- A monic polynomial is separable exactly when its discriminant is a unit. This is the
ring-level form of the criterion; over a field it reads `f.discr ≠ 0`. -/
@[simp]
theorem isUnit_discr_iff {f : R[X]} (hf : f.Monic) :
    IsUnit f.discr ↔ f.Separable := by
  -- Separability is coprimality of `f` with `f.derivative`, which
  -- `Polynomial.isUnit_resultant_iff_isCoprime` reads as a unit resultant; the discriminant
  -- differs from that resultant by the unit sign.
  rw [separable_def, ← isUnit_resultant_iff_isCoprime hf,
    ← hf.resultant_of_le (natDegree_derivative_le f),
    hf.resultant_deriv,
    IsUnit.mul_iff]
  simp [isUnit_one.neg.pow]

/-- Over a field, a monic polynomial is separable exactly when its discriminant is nonzero.

⚠ The field hypothesis is not decoration: `Polynomial.not_separable_X_pow_two_sub_one` records a
monic polynomial over `ℤ` with nonzero discriminant that is not separable. -/
@[simp]
theorem discr_ne_zero_iff {K : Type*} [Field K] {f : K[X]}
    (hf : f.Monic) : f.discr ≠ 0 ↔ f.Separable := by
  rw [← hf.isUnit_discr_iff, isUnit_iff_ne_zero]

/-- Over a field, the resultant of a monic polynomial and its derivative, taken at the degree
bounds `f.natDegree` and `f.natDegree - 1`, vanishes exactly when the polynomial is not
separable. -/
theorem resultant_deriv_eq_zero_iff {K : Type*} [Field K] {f : K[X]} (hf : f.Monic) :
    f.resultant f.derivative f.natDegree (f.natDegree - 1) = 0 ↔ ¬ f.Separable := by
  rw [← hf.discr_ne_zero_iff, not_not, hf.resultant_deriv]
  simp

end Monic

/-- Over a field, a nonzero polynomial is separable exactly when its discriminant is nonzero.

The hypothesis `f ≠ 0` cannot be dropped: the zero polynomial has discriminant `1` but is not
separable. -/
theorem discr_ne_zero_iff {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0) :
    f.discr ≠ 0 ↔ f.Separable := by
  have hc : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hf)
  have hmonic : (C f.leadingCoeff⁻¹ * f).Monic := by
    rw [mul_comm]
    exact monic_mul_leadingCoeff_inv hf
  rw [← mul_ne_zero_iff_left (pow_ne_zero (2 * f.natDegree - 2) hc), ← discr_C_mul _ hc,
    hmonic.discr_ne_zero_iff]
  exact ⟨fun h ↦ h.of_mul_right, Separable.unit_mul (isUnit_C.mpr hc.isUnit)⟩

/-- A degree-preserving specialization into a field is separable exactly when the formal
discriminant specializes to a nonzero value. The leading coefficient may be any nonzero value. -/
@[simp]
theorem separable_map_iff_map_discr_ne_zero {K : Type*} [Field K]
    (f : R[X]) (φ : R →+* K) (hlc : φ f.leadingCoeff ≠ 0) :
    (f.map φ).Separable ↔ φ f.discr ≠ 0 := by
  have hn : f.map φ ≠ 0 := leadingCoeff_ne_zero.mp <| by
    rwa [leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc]
  rw [← discr_ne_zero_iff hn,
    discr_map_of_natDegree_eq φ (natDegree_map_of_leadingCoeff_ne_zero φ hlc)]

/-- A squarefree polynomial over a domain whose polynomials form a decomposition monoid and whose
fraction field is perfect (such as a GCD domain of characteristic zero) has nonzero discriminant. -/
theorem _root_.Squarefree.discr_ne_zero {D : Type*} [CommRing D] [IsDomain D]
    [DecompositionMonoid D[X]] [PerfectField (FractionRing D)] {p : D[X]} (hp : Squarefree p) :
    p.discr ≠ 0 := by
  have hinj := IsFractionRing.injective D (FractionRing D)
  apply (map_ne_zero_iff (algebraMap D (FractionRing D)) hinj).mp
  apply (p.separable_map_iff_map_discr_ne_zero _ ?_).mp
  · exact PerfectField.separable_iff_squarefree.mpr (hp.map_localization_map (nonZeroDivisors D))
  · exact (map_ne_zero_iff _ hinj).mpr (leadingCoeff_ne_zero.mpr hp.ne_zero)

/-- A squarefree polynomial over a domain whose polynomials form a decomposition monoid and whose
fraction field is perfect (such as a GCD domain of characteristic zero) has nonzero resultant with
its derivative: over the fraction field the polynomial is separable, that is, coprime to its
derivative. -/
theorem _root_.Squarefree.resultant_derivative_ne_zero {D : Type*} [CommRing D] [IsDomain D]
    [DecompositionMonoid D[X]] [PerfectField (FractionRing D)] {p : D[X]} (hp : Squarefree p) :
    resultant p (derivative p) ≠ 0 := by
  have hinj := IsFractionRing.injective D (FractionRing D)
  have hsep : (p.map (algebraMap D (FractionRing D))).Separable :=
    PerfectField.separable_iff_squarefree.mpr (hp.map_localization_map (nonZeroDivisors D))
  have h := resultant_ne_zero _ _ hsep
  rw [derivative_map, natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map] at h
  exact (map_ne_zero_iff _ hinj).mp h

/-- An integral polynomial whose leading coefficient is not divisible by a prime `p` has separable
reduction modulo `p` exactly when `p` does not divide its discriminant. -/
theorem separable_map_zmod_iff_not_dvd_discr (f : ℤ[X]) (p : ℕ) [Fact p.Prime]
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    (f.map (Int.castRingHom (ZMod p))).Separable ↔ ¬ (p : ℤ) ∣ f.discr := by
  rw [f.separable_map_iff_map_discr_ne_zero _ (by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd]),
    Int.coe_castRingHom, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]

namespace Monic

/-- For a monic polynomial over a ring embedding into a field `K` (in particular, a domain into
its fraction field), the discriminant is nonzero exactly when the polynomial becomes separable
over `K`. -/
theorem discr_ne_zero_iff_separable_map (K : Type*) [Field K]
    [Algebra R K] [FaithfulSMul R K] {f : R[X]} (hf : f.Monic) :
    f.discr ≠ 0 ↔ (f.map (algebraMap R K)).Separable := by
  rw [f.separable_map_iff_map_discr_ne_zero _ (by simp [hf.leadingCoeff]), map_ne_zero_iff _
    (FaithfulSMul.algebraMap_injective R K)]

/-- A monic polynomial over a domain with nonzero discriminant is squarefree. The discriminant
makes it separable over the fraction field, hence squarefree there; a square factor over the
domain is then constant, and divides the leading coefficient `1`. -/
theorem squarefree_of_discr_ne_zero [IsDomain R] {f : R[X]} (hf : f.Monic) (hd : f.discr ≠ 0) :
    Squarefree f := by
  have hsep := (hf.discr_ne_zero_iff_separable_map (FractionRing R)).mp hd
  intro g hg
  obtain ⟨h, hh⟩ := hg
  have hu : IsUnit (g.map (algebraMap R (FractionRing R))) :=
    hsep.squarefree _ ⟨h.map (algebraMap R (FractionRing R)), by
      rw [hh]; simp only [Polynomial.map_mul]⟩
  have hg0 : g.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R (FractionRing R))]
    exact natDegree_eq_zero_of_isUnit hu
  -- `Polynomial.Monic.natDegree_eq_zero` would shadow the constant-polynomial characterization.
  obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp hg0
  have hlc := congrArg Polynomial.leadingCoeff hh
  rw [hf.leadingCoeff, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, mul_assoc] at hlc
  exact isUnit_C.mpr (IsUnit.of_mul_eq_one _ hlc.symm)

/-- A monic integral polynomial has separable reduction modulo a prime exactly when that prime
does not divide its discriminant. -/
-- Tagged `@[simp high]` rather than `@[simp]`: at the default priority the general
-- specialization criterion rewrites this left-hand side first, so the prime divisibility form
-- would not be the simp normal form.
@[simp high]
theorem separable_map_zmod_iff_not_dvd_discr {f : ℤ[X]} (hf : f.Monic)
    (p : ℕ) [Fact p.Prime] :
    (f.map (Int.castRingHom (ZMod p))).Separable ↔ ¬ (p : ℤ) ∣ f.discr :=
  f.separable_map_zmod_iff_not_dvd_discr p <| by
    rw [hf.leadingCoeff]; exact_mod_cast (Fact.out : p.Prime).not_dvd_one

end Monic

/-- The discriminant of an integral polynomial is a square in `ℚ` exactly when it is a square
in `ℤ`. -/
theorem isSquare_discr_map_rat_iff (f : ℤ[X]) :
    IsSquare (f.map (Int.castRingHom ℚ)).discr ↔ IsSquare f.discr := by
  rw [discr_map_of_natDegree_eq (Int.castRingHom ℚ)
    (natDegree_map_eq_of_injective (RingHom.injective_int _) f), eq_intCast,
    Rat.isSquare_intCast_iff]

end Polynomial

/-! ### The discriminant of a power basis -/

namespace Algebra

/-- For a finite field extension with a power basis, the algebra discriminant of the power basis
is the polynomial discriminant of the minimal polynomial of its generator. Separability is not
needed: without it both sides vanish, the left because the trace form is identically zero and the
right because the minimal polynomial is inseparable. -/
theorem discr_powerBasis_eq_minpoly_discr {K L : Type*} [Field K] [Field L]
    [Algebra K L] (pb : PowerBasis K L) :
    Algebra.discr K pb.basis = (minpoly K pb.gen).discr := by
  let _ := pb.finite
  classical
  let E := AlgebraicClosure L
  let := fun a b : E ↦ Classical.propDecidable (Eq a b)
  have hs : ((minpoly K pb.gen).map (algebraMap K E)).Splits := IsAlgClosed.splits _
  -- A power basis is separable over `K` exactly when the whole extension is, since the number of
  -- embeddings of `L` into an algebraic closure is then the degree of the minimal polynomial.
  have hsep_of : IsSeparable K pb.gen → Algebra.IsSeparable K L := fun h ↦ by
    rw [← Field.finSepDegree_eq_finrank_iff,
      Field.finSepDegree_eq_of_isAlgClosed (F := K) (E := L) (K := E),
      AlgHom.natCard_of_powerBasis pb h hs, PowerBasis.finrank pb]
  by_cases hsepL : Algebra.IsSeparable K L
  case neg =>
    -- The inseparable case: the trace form vanishes identically, and so does the discriminant of
    -- the minimal polynomial, which is monic and not separable.
    have hzero : traceMatrix K pb.basis = 0 := by
      ext i j
      simp [traceMatrix_apply, traceForm_apply,
        trace_eq_zero_of_not_isSeparable hsepL]
    have hminpoly : ¬ (minpoly K pb.gen).Separable := fun h ↦ hsepL (hsep_of h)
    have : Nonempty (Fin pb.dim) := ⟨⟨0, pb.dim_pos⟩⟩
    rw [discr_def, hzero, Matrix.det_zero,
      eq_comm, ← not_ne_iff, (minpoly.monic pb.isIntegral_gen).discr_ne_zero_iff]
    exact hminpoly
  have e : Fin pb.dim ≃ (L →ₐ[K] E) := by
    refine Fintype.equivOfCardEq ?_
    rw [Fintype.card_fin, AlgHom.card]
    exact (PowerBasis.finrank pb).symm
  have hr := pb.roots_map_minpoly_eq_map_algHom e
  apply (algebraMap K E).injective
  rw [discr_powerBasis_eq_prod K E pb e,
    (minpoly.monic pb.isIntegral_gen).discr_eq_prod_roots_sub_sq
      (isRootEnumeration_iff.mpr hr) (by rw [Fintype.card_fin, pb.natDegree_minpoly])]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  ring

end Algebra

/-! ### The failure of the separability criterion over a ring -/

namespace Polynomial

/-- The discriminant of `X ^ 2 - 1` over `ℤ` is `4`. -/
theorem discr_X_pow_two_sub_one : (X ^ 2 - 1 : ℤ[X]).discr = 4 := by
  rw [discr_of_degree_eq_two (by compute_degree!)]
  simp [coeff_one]

/-- `X ^ 2 - 1` is not separable over `ℤ`, although its discriminant `4` is nonzero. This is why
`Polynomial.Monic.discr_ne_zero_iff` is stated over a field, and why the version over a domain
passes to the fraction field. -/
theorem not_separable_X_pow_two_sub_one : ¬ (X ^ 2 - 1 : ℤ[X]).Separable := by
  -- A coprimality witness for `X ^ 2 - 1` and `2 * X`, evaluated at `1`, would give `2 ∣ 1`.
  rw [separable_def']
  rintro ⟨a, b, hab⟩
  have := congrArg (eval 1) hab
  simp at this
  omega

end Polynomial

/-! ### Comparison with the discriminant of a quadratic -/

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The discriminant of a quadratic `a X ^ 2 + b X + c` is `discrim a b c = b ^ 2 - 4ac`, with no
normalization to monic and no sign. -/
theorem discr_eq_discrim_of_degree_eq_two {f : R[X]} (hf : f.degree = 2) :
    f.discr = discrim (f.coeff 2) (f.coeff 1) (f.coeff 0) := by
  rw [discr_of_degree_eq_two hf, discrim]
  ring

/-- A monic quadratic `X ^ 2 + b X + c` has discriminant `discrim 1 b c = b ^ 2 - 4c`. -/
theorem Monic.discr_eq_discrim_of_natDegree_eq_two {f : R[X]} (hm : f.Monic)
    (hf : f.natDegree = 2) : f.discr = discrim 1 (f.coeff 1) (f.coeff 0) := by
  have h2 : f.coeff 2 = 1 := hf ▸ hm.coeff_natDegree
  rw [discr_eq_discrim_of_degree_eq_two ((degree_eq_iff_natDegree_eq_of_pos two_pos).mpr hf), h2]

end Polynomial

/-! ### Comparison with the discriminant of a cubic -/

namespace Cubic

variable {R : Type*} [CommRing R]

/-- For a cubic with nonzero leading coefficient, the discriminant in the sense of `Cubic.discr`
is the discriminant of the associated degree-three polynomial. The two conventions agree on the
nose, with no normalization to monic and no sign. -/
@[simp]
theorem toPoly_discr {P : Cubic R} (ha : P.a ≠ 0) : P.toPoly.discr = P.discr := by
  rw [discr_of_degree_eq_three (P.degree_of_a_ne_zero ha), P.coeff_eq_a, P.coeff_eq_b,
    P.coeff_eq_c, P.coeff_eq_d, Cubic.discr]

end Cubic

/-! ### The discriminant of a quartic -/

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The Sylvester matrix used by the discriminant of a quartic, after identifying its
degree-dependent index type with `Fin 7`.

The statement and proof are adapted from Mathlib's private lemma
`Polynomial.sylvesterDeriv_of_natDegree_eq_three` in
`Mathlib/RingTheory/Polynomial/Resultant/Basic.lean`, which does the same for a cubic. -/
private theorem sylvesterDeriv_of_natDegree_eq_four {f : R[X]}
    (hf : f.natDegree = 4) :
    f.sylvesterDeriv.reindex (finCongr (by omega)) (finCongr (by omega)) =
      !![f.coeff 0, 0, 0, 1 * f.coeff 1, 0, 0, 0;
         f.coeff 1, f.coeff 0, 0, 2 * f.coeff 2, 1 * f.coeff 1, 0, 0;
         f.coeff 2, f.coeff 1, f.coeff 0, 3 * f.coeff 3, 2 * f.coeff 2, 1 * f.coeff 1, 0;
         f.coeff 3, f.coeff 2, f.coeff 1, 4 * f.coeff 4, 3 * f.coeff 3, 2 * f.coeff 2,
           1 * f.coeff 1;
         f.coeff 4, f.coeff 3, f.coeff 2, 0, 4 * f.coeff 4, 3 * f.coeff 3, 2 * f.coeff 2;
         0, f.coeff 4, f.coeff 3, 0, 0, 4 * f.coeff 4, 3 * f.coeff 3;
         0, 0, 1, 0, 0, 0, 4] := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [sylvesterDeriv, hf, OfNat.ofNat_ne_zero, ↓reduceDIte,
    sylvester, Fin.addCases, Nat.add_one_sub_one, Fin.val_castLT,
    Fin.val_subNat, Fin.val_cast, coeff_derivative, eq_rec_constant, dite_eq_ite,
    Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat, Matrix.reindex_apply, finCongr_symm,
    Matrix.submatrix_apply, finCongr_apply, Fin.cast_mk, Matrix.updateRow_apply, Fin.mk.injEq,
    Matrix.of_apply, one_mul, Matrix.cons_val', Matrix.cons_val_fin_one]
  have hi' : i ∈ Finset.range 7 := Finset.mem_range.mpr hi
  have hj' : j ∈ Finset.range 7 := Finset.mem_range.mpr hj
  fin_cases hi' <;>
  · simp only [Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.zero_eta,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      Nat.reduceEqDiff, OfNat.one_ne_ofNat, ↓reduceIte]
    fin_cases hj' <;>
      simp [mul_comm, (by norm_num : (1 : R) + 1 = 2),
        (by norm_num : (2 : R) + 1 = 3),
        (by norm_num : (3 : R) + 1 = 4)]

/-- The discriminant of a quartic, expressed in terms of its coefficients. Writing
`f = aX⁴ + bX³ + cX² + dX + e`, it is the sixteen-term form of degree six in `a, b, c, d, e`. -/
theorem discr_of_natDegree_eq_four {f : R[X]} (hf : f.natDegree = 4) :
    f.discr =
      256 * f.coeff 4 ^ 3 * f.coeff 0 ^ 3 -
        192 * f.coeff 4 ^ 2 * f.coeff 3 * f.coeff 1 * f.coeff 0 ^ 2 -
        128 * f.coeff 4 ^ 2 * f.coeff 2 ^ 2 * f.coeff 0 ^ 2 +
        144 * f.coeff 4 ^ 2 * f.coeff 2 * f.coeff 1 ^ 2 * f.coeff 0 -
        27 * f.coeff 4 ^ 2 * f.coeff 1 ^ 4 +
        144 * f.coeff 4 * f.coeff 3 ^ 2 * f.coeff 2 * f.coeff 0 ^ 2 -
        6 * f.coeff 4 * f.coeff 3 ^ 2 * f.coeff 1 ^ 2 * f.coeff 0 -
        80 * f.coeff 4 * f.coeff 3 * f.coeff 2 ^ 2 * f.coeff 1 * f.coeff 0 +
        18 * f.coeff 4 * f.coeff 3 * f.coeff 2 * f.coeff 1 ^ 3 +
        16 * f.coeff 4 * f.coeff 2 ^ 4 * f.coeff 0 -
        4 * f.coeff 4 * f.coeff 2 ^ 3 * f.coeff 1 ^ 2 - 27 * f.coeff 3 ^ 4 * f.coeff 0 ^ 2 +
        18 * f.coeff 3 ^ 3 * f.coeff 2 * f.coeff 1 * f.coeff 0 -
        4 * f.coeff 3 ^ 3 * f.coeff 1 ^ 3 -
        4 * f.coeff 3 ^ 2 * f.coeff 2 ^ 3 * f.coeff 0 +
        f.coeff 3 ^ 2 * f.coeff 2 ^ 2 * f.coeff 1 ^ 2 := by
  nontriviality R
  let e : Fin (f.natDegree - 1 + f.natDegree) ≃ Fin 7 := finCongr (by omega)
  rw [Polynomial.discr, ← Matrix.det_reindex_self e,
    sylvesterDeriv_of_natDegree_eq_four hf, hf]
  norm_num
  eval_det
  ring

namespace Monic

/-- The discriminant of a monic quartic, expressed in terms of its coefficients. -/
theorem discr_of_natDegree_eq_four {f : R[X]} (hmonic : f.Monic)
    (hf : f.natDegree = 4) :
    f.discr =
      256 * f.coeff 0 ^ 3 - 192 * f.coeff 3 * f.coeff 1 * f.coeff 0 ^ 2 -
        128 * f.coeff 2 ^ 2 * f.coeff 0 ^ 2 + 144 * f.coeff 2 * f.coeff 1 ^ 2 * f.coeff 0 -
        27 * f.coeff 1 ^ 4 + 144 * f.coeff 3 ^ 2 * f.coeff 2 * f.coeff 0 ^ 2 -
        6 * f.coeff 3 ^ 2 * f.coeff 1 ^ 2 * f.coeff 0 -
        80 * f.coeff 3 * f.coeff 2 ^ 2 * f.coeff 1 * f.coeff 0 +
        18 * f.coeff 3 * f.coeff 2 * f.coeff 1 ^ 3 + 16 * f.coeff 2 ^ 4 * f.coeff 0 -
        4 * f.coeff 2 ^ 3 * f.coeff 1 ^ 2 - 27 * f.coeff 3 ^ 4 * f.coeff 0 ^ 2 +
        18 * f.coeff 3 ^ 3 * f.coeff 2 * f.coeff 1 * f.coeff 0 -
        4 * f.coeff 3 ^ 3 * f.coeff 1 ^ 3 -
        4 * f.coeff 3 ^ 2 * f.coeff 2 ^ 3 * f.coeff 0 +
        f.coeff 3 ^ 2 * f.coeff 2 ^ 2 * f.coeff 1 ^ 2 := by
  have hc4 : f.coeff 4 = 1 := by
    rw [← hf, hmonic.coeff_natDegree]
  rw [Polynomial.discr_of_natDegree_eq_four hf, hc4]
  ring

end Monic

end Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The discriminant of the depressed quartic `X⁴ + pX² + qX + r`. -/
theorem discr_depressedQuartic (p q r : R) :
    (X ^ 4 + C p * X ^ 2 + C q * X + C r : R[X]).discr =
      256 * r ^ 3 - 128 * p ^ 2 * r ^ 2 + 144 * p * q ^ 2 * r - 27 * q ^ 4 +
        16 * p ^ 4 * r - 4 * p ^ 3 * q ^ 2 := by
  nontriviality R
  let f : R[X] := X ^ 4 + C p * X ^ 2 + C q * X + C r
  have hf : f.natDegree = 4 := by
    dsimp only [f]
    compute_degree <;> norm_num
  have hmonic : f.Monic := by
    dsimp only [f]
    have hdeg : degree (C p * X ^ 2 + C q * X + C r : R[X]) < 4 := by
      compute_degree
      norm_num
    simpa only [add_assoc] using monic_X_pow_add hdeg
  rw [hmonic.discr_of_natDegree_eq_four hf]
  simp [f]

end TauCeti

namespace Multiset

/-- The product `∏_{w ∈ S} ∏_{u ∈ S ∖ w} (w - u)` commutes with ring homomorphisms. -/
private theorem map_prod_map_prod_map_sub_erase {A K : Type*} [CommRing A] [CommRing K]
    [DecidableEq A] [DecidableEq K] (φ : A →+* K) (S : Multiset A) :
    φ (S.map fun w ↦ ((S.erase w).map fun u ↦ w - u).prod).prod =
      ((S.map φ).map fun w ↦ (((S.map φ).erase w).map fun u ↦ w - u).prod).prod := by
  rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun w hw ↦ ?_)
  simp only [Function.comp_apply, map_multiset_prod, ← Multiset.map_erase_of_mem _ _ hw,
    Multiset.map_map, map_sub]

/-- The product formula over an integral domain, where the derivative of `∏_{w ∈ R} (X - w)` may
be evaluated over its roots. -/
private theorem prod_map_prod_map_sub_erase_eq_neg_one_pow_mul_discr_of_isDomain {K : Type*}
    [CommRing K] [IsDomain K] [DecidableEq K] (R : Multiset K) :
    (R.map fun w ↦ ((R.erase w).map fun u ↦ w - u).prod).prod =
      (-1) ^ (card R * (card R - 1) / 2) * (R.map fun w ↦ X - C w).prod.discr := by
  have h := (monic_multisetProd_X_sub_C R).prod_roots_eval_derivative (by simp)
  rw [roots_multiset_prod_X_sub_C, natDegree_multiset_prod_X_sub_C_eq_card] at h
  rw [← h]
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun w hw ↦ (eval_multiset_prod_X_sub_C_derivative hw).symm)

variable {K : Type*} [CommRing K]

/-- **The discriminant as a product of differences.** For a multiset `R` of `m` elements,
`∏_{w ∈ R} ∏_{u ∈ R ∖ w} (w - u) = (-1)^(m (m - 1) / 2) discr (∏_{w ∈ R} (X - w))`. The left side
is the product of the derivative of `∏_{w ∈ R} (X - w)` over its roots. This is a universal
polynomial identity, so it holds over any commutative ring. -/
theorem prod_map_prod_map_sub_erase_eq_neg_one_pow_mul_discr [DecidableEq K] (R : Multiset K) :
    (R.map fun w ↦ ((R.erase w).map fun u ↦ w - u).prod).prod =
      (-1) ^ (card R * (card R - 1) / 2) * (R.map fun w ↦ X - C w).prod.discr := by
  classical
  -- `R` is the image of the multiset of variables `X_w`, `w ∈ R`, of a polynomial ring over `ℤ`.
  set φ : MvPolynomial K ℤ →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) id with hφ
  have hR : (R.map MvPolynomial.X).map φ = R := by simp [hφ, Multiset.map_map]
  have h := congrArg φ
    (prod_map_prod_map_sub_erase_eq_neg_one_pow_mul_discr_of_isDomain (R.map MvPolynomial.X))
  rw [map_prod_map_prod_map_sub_erase, hR, map_mul, map_pow, map_neg, map_one,
    ← (monic_multisetProd_X_sub_C _).discr_map, Polynomial.map_multiset_prod, Multiset.map_map,
    Multiset.card_map] at h
  convert h using 4
  simp [hφ, Multiset.map_map]

/-- The discriminant of `∏_{w ∈ R} (X - w)` vanishes when `R` has a repeated element. -/
theorem discr_prod_X_sub_C_eq_zero_of_not_nodup {R : Multiset K} (h : ¬ R.Nodup) :
    (R.map fun w ↦ X - C w).prod.discr = 0 := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, 1 < R.count w := by
    simpa [Multiset.nodup_iff_count_le_one] using h
  -- The product of the differences `w - u`, `u ∈ R ∖ w`, contains the factor `w - w`.
  have h0 : (R.map fun w ↦ ((R.erase w).map fun u ↦ w - u).prod).prod = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨w, Multiset.count_pos.1 (by omega),
      Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨w, Multiset.count_pos.1
        (by rw [Multiset.count_erase_self]; omega), sub_self w⟩)⟩)
  rwa [prod_map_prod_map_sub_erase_eq_neg_one_pow_mul_discr,
    (isUnit_neg_one.pow _).mul_right_eq_zero] at h0

/-- The discriminant of `∏_{w ∈ R} (X - w)` is nonzero exactly when `R` has no repeated
element. -/
theorem discr_prod_X_sub_C_ne_zero_iff [IsDomain K] (R : Multiset K) :
    (R.map fun w ↦ X - C w).prod.discr ≠ 0 ↔ R.Nodup := by
  classical
  refine ⟨fun h ↦ not_not.1 fun hnd ↦ h (discr_prod_X_sub_C_eq_zero_of_not_nodup hnd),
    fun hR ↦ ?_⟩
  -- Up to a sign, the discriminant is the product of the differences `w - u`, `u ∈ R ∖ w`.
  rw [← mul_ne_zero_iff_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)),
    ← prod_map_prod_map_sub_erase_eq_neg_one_pow_mul_discr]
  simp only [ne_eq, Multiset.prod_eq_zero_iff, Multiset.mem_map, sub_eq_zero]
  rintro ⟨w, _, u, hu, rfl⟩
  exact hR.notMem_erase hu

end Multiset

namespace Finset

variable {K ι : Type*} [CommRing K] [DecidableEq ι]

/-- **The discriminant as a product of differences, indexed by a finite set.** For a finite set
`s` and values `g w`,
`∏_{w ∈ s} ∏_{u ∈ s ∖ w} (g w - g u) = (-1)^(#s (#s - 1) / 2) discr (∏_{w ∈ s} (X - g w))`. -/
theorem prod_prod_erase_sub_eq_neg_one_pow_mul_discr (s : Finset ι) (g : ι → K) :
    ∏ w ∈ s, ∏ u ∈ s.erase w, (g w - g u) =
      (-1) ^ (#s * (#s - 1) / 2) * (∏ w ∈ s, (X - C (g w))).discr := by
  classical
  have h := Multiset.prod_map_prod_map_sub_erase_eq_neg_one_pow_mul_discr (s.val.map g)
  rw [Multiset.card_map, Finset.card_val, Multiset.map_map, Multiset.map_map] at h
  refine Eq.trans ?_ h
  rw [Finset.prod_eq_multiset_prod]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun w hw ↦ ?_)
  rw [Function.comp_apply, ← Multiset.map_erase_of_mem _ _ hw, Multiset.map_map,
    Finset.prod_eq_multiset_prod, Finset.erase_val, Function.comp_def]

end Finset
