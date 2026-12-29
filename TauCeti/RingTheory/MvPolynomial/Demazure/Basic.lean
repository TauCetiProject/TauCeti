/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference
public import TauCeti.LinearAlgebra.Finsupp.LMapDomain
public import TauCeti.LinearAlgebra.SymmetricAlgebra.NonZeroDivisors
import TauCeti.Algebra.MvPolynomial.Rename
public import TauCeti.RingTheory.MvPolynomial.Prime
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial Demazure operators

For distinct variable indices `i` and `j`, `demazure R h` is the exact polynomial quotient
`(f - rename (Equiv.swap i j) f) / (X i - X j)`. The construction transports
`SymmetricAlgebra.dividedDifference` along `SymmetricAlgebra.equivMvPolynomial`. It works over
any commutative ring, including rings with zero divisors, and any variable type, because
differences of distinct variables are regular.

The twisted Leibniz rule, square-zero relation, dot relations, commutation for disjoint pairs,
and braid relation supply the operators in the polynomial action of the nilHecke algebra.
The adjacent operators on `Fin n` are packaged as `adjDemazure R n r` for
`r : Fin (n - 1)`. On monomials, `coeff_demazure_monomial` gives every coefficient of
`demazure R h (monomial c r)`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the polynomial divided differences and nilHecke relations.
-/

public section

namespace TauCeti

open MvPolynomial

variable (R : Type*) [CommRing R] {σ : Type*} [DecidableEq σ]
  {i j : σ}

/-- The polynomial Demazure operator for an ordered pair of distinct variables, obtained from
`SymmetricAlgebra.dividedDifference` by the polynomial presentation of the symmetric algebra. -/
noncomputable def demazure (h : i ≠ j) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (SymmetricAlgebra.equivMvPolynomial (Finsupp.basisSingleOne (R := R) (ι := σ))).toLinearEquiv.conj
    (SymmetricAlgebra.dividedDifference (Finsupp.lmapDomain R R (Equiv.swap i j))
      (Finsupp.basisSingleOne (R := R) i - Finsupp.basisSingleOne (R := R) j)
      (Finsupp.sub_lmapDomain_swap_mem_span · i j)
      ((Finsupp.basisSingleOne (R := R)).isRegular_ι_sub h).left)

/-- The divided difference for the adjacent variables numbered `i` and `i + 1` in `Fin n`.
For zero or one variable, the indexing type is empty. -/
noncomputable def adjDemazure (n : ℕ) (i : Fin (n - 1)) :
    Module.End R (MvPolynomial (Fin n) R) :=
  demazure R (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) (by simp [Fin.ext_iff])

/-- The adjacent operator is the divided difference for its two consecutive indices. -/
theorem adjDemazure_def (n : ℕ) (i : Fin (n - 1)) :
    adjDemazure R n i =
      demazure R (i := (⟨i, by omega⟩ : Fin n)) (j := ⟨i + 1, by omega⟩)
        (by simp [Fin.ext_iff]) := (rfl)

variable {R}

/-- Divided differences depend only on the two variables, so equal pairs of variables give the
same operator. This transports divided differences between different descriptions of the same
indices. -/
theorem demazure_congr {i i' j j' : σ} (hi : i = i') (hj : j = j') (h : i ≠ j) (h' : i' ≠ j') :
    demazure R h = demazure R h' := by
  subst hi hj
  rfl

/-- The defining identity of the polynomial Demazure operator. -/
theorem X_sub_X_mul_demazure (h : i ≠ j) (f : MvPolynomial σ R) :
    (X i - X j) * demazure R h f = f - rename (Equiv.swap i j) f := by
  let e := SymmetricAlgebra.equivMvPolynomial (Finsupp.basisSingleOne (R := R) (ι := σ))
  have hσ : (SymmetricAlgebra.map R (Finsupp.lmapDomain R R (Equiv.swap i j))).comp
      e.symm.toAlgHom = e.symm.toAlgHom.comp (rename (Equiv.swap i j)) := by
    ext l
    simp [e, Finsupp.lmapDomain_apply]
  have key := congrArg e (SymmetricAlgebra.ι_mul_dividedDifference
    (σ := Finsupp.lmapDomain R R (Equiv.swap i j))
    (ℓ := Finsupp.basisSingleOne (R := R) i - Finsupp.basisSingleOne (R := R) j)
    (hσ := (Finsupp.sub_lmapDomain_swap_mem_span · i j))
    (hℓ := ((Finsupp.basisSingleOne (R := R)).isRegular_ι_sub h).left) (e.symm f))
  have he := AlgHom.congr_fun hσ f
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at he
  rw [he] at key
  simpa only [map_mul, map_sub, SymmetricAlgebra.equivMvPolynomial_ι_apply,
    AlgEquiv.apply_symm_apply, AlgEquiv.coe_symm_toLinearEquiv, demazure,
    LinearEquiv.conj_apply_apply, AlgEquiv.toLinearEquiv_apply, e] using key

/-- Renaming along a transposition subtracts a multiple of the divided difference. -/
theorem rename_swap_eq_sub (h : i ≠ j) (f : MvPolynomial σ R) :
    rename (Equiv.swap i j) f = f - (X i - X j) * demazure R h f := by
  rw [X_sub_X_mul_demazure, sub_sub_cancel]

/-- A polynomial is the divided difference exactly when it satisfies the defining identity. -/
theorem demazure_eq_iff (h : i ≠ j) {f g : MvPolynomial σ R} :
    demazure R h f = g ↔ (X i - X j) * g = f - rename (Equiv.swap i j) f := by
  rw [← X_sub_X_mul_demazure h]
  exact ⟨fun he ↦ by rw [he], fun he ↦
    (isRegular_X_sub_X (R := R) h).left he.symm⟩

/-- The divided difference vanishes precisely on the polynomials fixed by the transposition. -/
@[simp]
theorem demazure_eq_zero_iff (h : i ≠ j) {f : MvPolynomial σ R} :
    demazure R h f = 0 ↔ rename (Equiv.swap i j) f = f := by
  rw [demazure_eq_iff, mul_zero, eq_comm, sub_eq_zero, eq_comm]

/-- Constants have zero divided difference. -/
@[simp]
theorem demazure_C (h : i ≠ j) (r : R) : demazure R h (C r) = 0 := by
  simp [demazure_eq_zero_iff]

/-- The unit polynomial has zero divided difference. -/
@[simp]
theorem demazure_one (h : i ≠ j) : demazure R h 1 = 0 := by
  simp [demazure_eq_zero_iff]

/-- The divided difference of the first variable is one. -/
@[simp]
theorem demazure_X_left (h : i ≠ j) : demazure R h (X i) = 1 := by
  simp [demazure_eq_iff]

/-- The divided difference of the second variable is minus one. -/
@[simp]
theorem demazure_X_right (h : i ≠ j) : demazure R h (X j) = -1 := by
  rw [demazure_eq_iff]
  simp

/-- A variable outside the transposed pair has zero divided difference. -/
@[simp]
theorem demazure_X_of_ne (h : i ≠ j) {l : σ} (hi : l ≠ i) (hj : l ≠ j) :
    demazure R h (X l) = 0 := by
  simp [demazure_eq_zero_iff, Equiv.swap_apply_of_ne_of_ne hi hj]

/-- The twisted Leibniz rule for polynomial divided differences. -/
theorem demazure_mul (h : i ≠ j) (f g : MvPolynomial σ R) :
    demazure R h (f * g) = demazure R h f * g +
      rename (Equiv.swap i j) f * demazure R h g := by
  rw [demazure_eq_iff, mul_add, ← mul_assoc, X_sub_X_mul_demazure, mul_left_comm,
    X_sub_X_mul_demazure, map_mul]
  ring

/-- Invariant factors pass through a divided difference. -/
theorem demazure_mul_of_rename_eq (h : i ≠ j) {f : MvPolynomial σ R}
    (hf : rename (Equiv.swap i j) f = f) (g : MvPolynomial σ R) :
    demazure R h (f * g) = f * demazure R h g := by
  rw [demazure_mul, (demazure_eq_zero_iff h).2 hf, zero_mul, zero_add, hf]

/-- The output of a divided difference is fixed by its transposition. -/
@[simp]
theorem rename_swap_demazure (h : i ≠ j) (f : MvPolynomial σ R) :
    rename (Equiv.swap i j) (demazure R h f) = demazure R h f := by
  have key := congrArg (rename (Equiv.swap i j)) (X_sub_X_mul_demazure h f)
  simp only [map_mul, map_sub, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
    rename_leftInverse (Equiv.swap_apply_self i j) f] at key
  apply (isRegular_X_sub_X (R := R) h).left
  dsimp only
  rw [X_sub_X_mul_demazure]
  linear_combination -key

/-- Polynomial divided differences square to zero. -/
@[simp]
theorem demazure_demazure (h : i ≠ j) (f : MvPolynomial σ R) :
    demazure R h (demazure R h f) = 0 := by
  simp [demazure_eq_zero_iff]

/-- Square-zero as an identity of linear endomorphisms. -/
@[simp]
theorem demazure_sq (h : i ≠ j) : (demazure R h) ^ 2 = 0 := by
  apply LinearMap.ext
  intro f
  simp [pow_two]

/-- The first dot relation. -/
theorem demazure_X_left_mul (h : i ≠ j) (f : MvPolynomial σ R) :
    demazure R h (X i * f) = f + X j * demazure R h f := by
  simp [demazure_mul]

/-- The second dot relation. -/
theorem demazure_X_right_mul (h : i ≠ j) (f : MvPolynomial σ R) :
    demazure R h (X j * f) = X i * demazure R h f - f := by
  simp [demazure_mul]
  ring

/-- Multiplication by any other variable commutes with the divided difference. -/
theorem demazure_X_mul_of_ne (h : i ≠ j) {l : σ} (hi : l ≠ i) (hj : l ≠ j)
    (f : MvPolynomial σ R) : demazure R h (X l * f) = X l * demazure R h f := by
  simp [demazure_mul, demazure_X_of_ne h hi hj, Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Injectively renaming variables transports a divided difference to the renamed ordered
pair. -/
theorem rename_demazure {τ : Type*} [DecidableEq τ] {e : σ → τ} (h : i ≠ j)
    (he : Function.Injective e) (f : MvPolynomial σ R) :
    rename e (demazure R h f) = demazure R (he.ne h) (rename e f) := by
  symm
  apply (demazure_eq_iff (he.ne h)).2
  have key := congrArg (rename e) (X_sub_X_mul_demazure h f)
  simpa only [map_mul, map_sub, rename_X, rename_rename, ← he.swap_comp] using key

/-- Divided differences commute with coefficient ring maps. -/
@[simp]
theorem demazure_map {S : Type*} [CommRing S] (φ : R →+* S) (h : i ≠ j) (f : MvPolynomial σ R) :
    demazure S h (map φ f) = map φ (demazure R h f) := by
  rw [demazure_eq_iff, ← map_rename, ← map_sub, ← X_sub_X_mul_demazure h f]
  simp

/-- **A divided difference on one block of variables.** If `i` and `j` are renamed along an
injection `e`, and the variables of `q` are renamed along `g` away from `e i` and `e j`, the
divided difference in `e i` and `e j` acts on `rename e p * rename g q` through `p` alone. -/
theorem demazure_rename_mul_rename {τ υ : Type*} [DecidableEq τ] {e : σ → τ} (h : i ≠ j)
    (he : Function.Injective e) {g : υ → τ} (hi : ∀ k, g k ≠ e i) (hj : ∀ k, g k ≠ e j)
    (p : MvPolynomial σ R) (q : MvPolynomial υ R) :
    demazure R (he.ne h) (rename e p * rename g q) = rename e (demazure R h p) * rename g q := by
  have hq : rename (Equiv.swap (e i) (e j)) (rename g q) = rename g q := by
    rw [rename_rename]
    exact congrArg (fun f ↦ rename f q)
      (funext fun k ↦ Equiv.swap_apply_of_ne_of_ne (hi k) (hj k))
  rw [mul_comm, demazure_mul_of_rename_eq _ hq, rename_demazure h he, mul_comm]

/-- Applying the transposition first negates the divided difference. -/
@[simp]
theorem demazure_rename_swap (h : i ≠ j) (f : MvPolynomial σ R) :
    demazure R h (rename (Equiv.swap i j) f) = -demazure R h f := by
  rw [demazure_eq_iff, rename_leftInverse (Equiv.swap_apply_self i j), mul_neg,
    X_sub_X_mul_demazure, neg_sub]

/-- Reversing the ordered pair negates the divided difference. -/
theorem demazure_reverse (h : i ≠ j) : demazure R h.symm = -demazure R h := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.neg_apply, demazure_eq_iff]
  rw [Equiv.swap_comm j i]
  linear_combination X_sub_X_mul_demazure h f

/-- Divided differences for disjoint pairs commute. -/
theorem demazure_comm {k l : σ} (h : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (demazure R h) (demazure R hkl) := by
  apply LinearMap.ext
  intro f
  simp only [mul_apply_eq_comp]
  apply (isRegular_X_sub_X (R := R) hkl).left
  dsimp only
  have he := congrArg (demazure R h) (X_sub_X_mul_demazure hkl f)
  have hr := rename_demazure h (Equiv.swap k l).injective f
  simp only [Equiv.swap_apply_of_ne_of_ne hik hil,
    Equiv.swap_apply_of_ne_of_ne hjk hjl] at hr
  simp only [map_sub, demazure_mul, demazure_X_of_ne h hik.symm hjk.symm,
    demazure_X_of_ne h hil.symm hjl.symm, sub_self, zero_mul, zero_add, map_sub,
    rename_X, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm] at he
  rw [X_sub_X_mul_demazure, hr]
  exact he

/-- Clearing the remaining difference in two overlapping divided differences. -/
private theorem X_sub_X_mul_demazure_demazure {k : σ} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (f : MvPolynomial σ R) :
    (X i - X k) * demazure R hjk (demazure R hij f) =
      demazure R hjk f - demazure R hjk (rename (Equiv.swap i j) f) + demazure R hij f := by
  have he := congrArg (demazure R hjk) (X_sub_X_mul_demazure hij f)
  simp only [demazure_mul, map_sub, demazure_X_of_ne hjk hij hik, demazure_X_left,
    zero_sub, neg_one_mul, rename_X, Equiv.swap_apply_of_ne_of_ne hij hik,
    Equiv.swap_apply_left] at he
  linear_combination he

/-- Multiplying a threefold divided difference by the Vandermonde product gives the
alternating sum over the six permutations of the three variables. -/
theorem vandermonde_mul_demazure_triple {k : σ} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (f : MvPolynomial σ R) :
    (X i - X j) * (X i - X k) * (X j - X k) *
        demazure R hij (demazure R hjk (demazure R hij f)) =
      f - rename (Equiv.swap i j) f - rename (Equiv.swap j k) f +
        rename (Equiv.swap i j) (rename (Equiv.swap j k) f) +
        rename (Equiv.swap j k) (rename (Equiv.swap i j) f) -
        rename (Equiv.swap i j) (rename (Equiv.swap j k) (rename (Equiv.swap i j) f)) := by
  -- Apply the Leibniz rule twice, then clear the three variable differences.
  have ha := X_sub_X_mul_demazure_demazure hij hjk hik f
  have hb := congrArg (demazure R hij) ha
  simp only [map_add, map_sub, demazure_mul, demazure_X_left,
    demazure_X_of_ne hij hik.symm hjk.symm, sub_zero, one_mul, rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    demazure_demazure] at hb
  have hc := X_sub_X_mul_demazure hij (demazure R hjk f)
  have hd := X_sub_X_mul_demazure hij (demazure R hjk (rename (Equiv.swap i j) f))
  have he := X_sub_X_mul_demazure hjk f
  have hf := X_sub_X_mul_demazure hjk (rename (Equiv.swap i j) f)
  have hg := congrArg (rename (Equiv.swap i j)) he
  have hh := congrArg (rename (Equiv.swap i j)) hf
  simp only [map_mul, map_sub, rename_X, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm] at hg hh
  rw [rename_leftInverse (Equiv.swap_apply_self i j)] at hh
  linear_combination (X i - X j) * (X i - X k) * hb -
    (X i - X j) * ha + (X i - X k) * hc - (X i - X k) * hd +
    he - hf - hg + hh - X_sub_X_mul_demazure hij f

/-- Divided differences on three distinct variables satisfy the braid relation. -/
theorem demazure_braid {k : σ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    demazure R hij * demazure R hjk * demazure R hij =
      demazure R hjk * demazure R hij * demazure R hjk := by
  apply LinearMap.ext
  intro f
  simp only [mul_apply_eq_comp]
  apply (isRegular_X_sub_X (R := R) hij).left
  apply (isRegular_X_sub_X (R := R) hik).left
  apply (isRegular_X_sub_X (R := R) hjk).left
  dsimp only
  -- Both reduced expressions have the same alternating numerator.
  have ha := vandermonde_mul_demazure_triple hij hjk hik f
  have hb := vandermonde_mul_demazure_triple hjk.symm hij.symm hik.symm f
  simp only [demazure_reverse hjk, demazure_reverse hij, LinearMap.neg_apply, map_neg,
    Equiv.swap_comm k j, Equiv.swap_comm j i] at hb
  have hs : rename (Equiv.swap i j) (rename (Equiv.swap j k) (rename (Equiv.swap i j) f)) =
      rename (Equiv.swap j k) (rename (Equiv.swap i j) (rename (Equiv.swap j k) f)) := by
    have hw : Equiv.swap i j * Equiv.swap j k * Equiv.swap i j =
        Equiv.swap j k * Equiv.swap i j * Equiv.swap j k := by
      calc
        _ = Equiv.swap i k := by
          rw [Equiv.swap_comm i j, Equiv.swap_comm j k]
          exact Equiv.swap_mul_swap_mul_swap hjk.symm hik.symm
        _ = _ := by rw [Equiv.swap_mul_swap_mul_swap hij hik, Equiv.swap_comm k i]
    simpa only [Equiv.Perm.coe_mul, Function.comp_def, rename_rename] using
      congrArg (fun w : Equiv.Perm σ ↦ rename w f) hw
  rw [hs] at ha
  linear_combination ha - hb

variable (R) in
/-- The divided difference as a linear endomorphism over the symmetric polynomials. -/
noncomputable def demazureSymmetric (h : i ≠ j) :
    MvPolynomial σ R →ₗ[symmetricSubalgebra σ R] MvPolynomial σ R where
  toFun := demazure R h
  map_add' := map_add _
  map_smul' a f := by
    simp only [Subalgebra.smul_def, RingHom.id_apply]
    exact demazure_mul_of_rename_eq h (a.property (Equiv.swap i j)) f

/-- Forgetting symmetric-polynomial linearity gives the original divided difference. -/
@[simp]
theorem demazureSymmetric_apply (h : i ≠ j) (f : MvPolynomial σ R) :
    demazureSymmetric R h f = demazure R h f := (rfl)

/-- Divided differences over symmetric polynomials square to zero. -/
@[simp]
theorem demazureSymmetric_mul_self (h : i ≠ j) :
    demazureSymmetric R h * demazureSymmetric R h = 0 := by
  apply LinearMap.ext
  intro f
  simp only [mul_apply_eq_comp, demazureSymmetric_apply, demazure_demazure,
    LinearMap.zero_apply]

/-- Dividing the square of the first variable gives the sum of the transposed variables. -/
@[simp]
theorem demazure_X_left_sq (h : i ≠ j) : demazure R h (X i ^ 2) = X i + X j := by
  simp [pow_two, demazure_mul]

/-- Dividing a power of the first variable gives the complete homogeneous polynomial in the two
transposed variables. -/
theorem demazure_X_left_pow (h : i ≠ j) (m : ℕ) :
    demazure R h (X i ^ m) = ∑ a ∈ Finset.range m, X i ^ a * X j ^ (m - 1 - a) := by
  rw [demazure_eq_iff, (Commute.all _ _).mul_geom_sum₂, map_pow, rename_X,
    Equiv.swap_apply_left]

/-- The product of the two transposed variables has zero divided difference. -/
@[simp]
theorem demazure_X_left_mul_X_right (h : i ≠ j) : demazure R h (X i * X j) = 0 := by
  simp [demazure_mul]

/-- If the two exponents of a monomial agree, adding one to the first exponent gives a
monomial whose divided difference is the original monomial. -/
@[simp]
theorem demazure_monomial_single_add (h : i ≠ j) (d : σ →₀ ℕ) (r : R)
    (hd : d i = d j) :
    demazure R h (monomial (Finsupp.single i 1 + d) r) = monomial d r := by
  rw [monomial_single_add, pow_one, demazure_mul, demazure_X_left, one_mul,
    (demazure_eq_zero_iff h).mpr (rename_swap_monomial_of_eq d r hd), mul_zero, add_zero]

open scoped Classical in
/-- The coefficients of the divided difference of a monomial `r xᶜ` with `cⱼ ≤ cᵢ`: it is the sum
of the monomials `r xᵉ` with `e` equal to `c` away from `i` and `j`, `eᵢ + eⱼ + 1 = cᵢ + cⱼ`, and
`cⱼ ≤ eᵢ < cᵢ`. -/
private theorem coeff_demazure_monomial_of_le (h : i ≠ j) {c : σ →₀ ℕ} (hc : c j ≤ c i) (r : R)
    (e : σ →₀ ℕ) :
    (demazure R h (monomial c r)).coeff e =
      if (∀ l, l ≠ i → l ≠ j → e l = c l) ∧ e i + e j + 1 = c i + c j ∧ c j ≤ e i ∧ e i < c i
      then r else 0 := by
  -- Split off the excess `xᵢ ^ (cᵢ - cⱼ)`, leaving a monomial fixed by the transposition.
  set w := c - Finsupp.single i (c i - c j)
  have hwi : w i = c j := by simp only [w, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  have hwj : w j = c j := by
    simp only [w, Finsupp.tsub_apply, Finsupp.single_eq_of_ne h.symm, Nat.sub_zero]
  have hwl (l : σ) (hl : l ≠ i) : w l = c l := by
    simp only [w, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hl, Nat.sub_zero]
  have hcw : Finsupp.single i (c i - c j) + w = c :=
    add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.sub_le _ _))
  -- The exponent vector of the `a`-th monomial of `x^w Δᵢⱼ (xᵢ ^ (cᵢ - cⱼ))`.
  set E : ℕ → σ →₀ ℕ := fun a ↦ w + Finsupp.single i a + Finsupp.single j (c i - c j - 1 - a)
  have hEi (a : ℕ) : E a i = c j + a := by simp [E, hwi, Finsupp.single_eq_of_ne h]
  have hEj (a : ℕ) : E a j = c j + (c i - c j - 1 - a) := by
    simp [E, hwj, Finsupp.single_eq_of_ne (Ne.symm h)]
  have hEl (a : ℕ) (l : σ) (hi : l ≠ i) (hj : l ≠ j) : E a l = c l := by
    simp [E, hwl l hi, Finsupp.single_eq_of_ne hi, Finsupp.single_eq_of_ne hj]
  have hsum : (demazure R h (monomial c r)).coeff e =
      ∑ a ∈ Finset.range (c i - c j), if e = E a then r else 0 := by
    conv_lhs => rw [← hcw]
    rw [monomial_single_add, mul_comm (X i ^ (c i - c j)) (monomial w r),
      demazure_mul_of_rename_eq h (rename_swap_monomial_of_eq w r (hwi.trans hwj.symm)),
      demazure_X_left_pow, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [X_pow_eq_monomial, monomial_mul_monomial, mul_one, coeff_monomial, E, add_assoc]
  rw [hsum]
  split_ifs with hP
  · obtain ⟨hl, hs, hle, hlt⟩ := hP
    rw [Finset.sum_eq_single_of_mem (e i - c j) (Finset.mem_range.2 (by omega))]
    · refine ite_eq_left (Finsupp.ext fun l ↦ ?_)
      by_cases hli : l = i
      · subst hli; rw [hEi]; omega
      by_cases hlj : l = j
      · subst hlj; rw [hEj]; omega
      · rw [hEl _ l hli hlj, hl l hli hlj]
    · intro a _ ha
      refine ite_eq_right fun hae ↦ ha ?_
      have := congrArg (· i) hae
      simp only [hEi] at this
      omega
  · refine Finset.sum_eq_zero fun a ha ↦ ite_eq_right fun hae ↦ hP ⟨fun l hi hj ↦ ?_, ?_⟩
    · rw [hae, hEl a l hi hj]
    · have h1 := congrArg (· i) hae
      have h2 := congrArg (· j) hae
      simp only [hEi, hEj] at h1 h2
      have := Finset.mem_range.1 ha
      omega

open scoped Classical in
/-- **The coefficients of the divided difference of a monomial.** The divided difference
`Δᵢⱼ (r xᶜ)` has coefficient `r` at the exponents `e` that agree with `c` away from `i` and `j`,
have `eᵢ + eⱼ + 1 = cᵢ + cⱼ`, and satisfy `cⱼ ≤ eᵢ < cᵢ`; it has coefficient `-r` at those
satisfying `cᵢ ≤ eᵢ < cⱼ` instead, and `0` everywhere else. -/
theorem coeff_demazure_monomial (h : i ≠ j) (c e : σ →₀ ℕ) (r : R) :
    (demazure R h (monomial c r)).coeff e =
      if (∀ l, l ≠ i → l ≠ j → e l = c l) ∧ e i + e j + 1 = c i + c j then
        if c j ≤ e i ∧ e i < c i then r else if c i ≤ e i ∧ e i < c j then -r else 0
      else 0 := by
  rcases le_total (c j) (c i) with hc | hc
  · rw [coeff_demazure_monomial_of_le h hc]
    by_cases hl : ∀ l, l ≠ i → l ≠ j → e l = c l
    · simp only [eq_true hl, true_and]
      split_ifs <;> first | rfl | (exfalso; omega)
    · simp [hl]
  · rw [demazure_reverse h.symm, LinearMap.neg_apply, AddMonoidAlgebra.coeff_neg, neg_apply,
      coeff_demazure_monomial_of_le h.symm hc]
    by_cases hl : ∀ l, l ≠ i → l ≠ j → e l = c l
    · have hl' : ∀ l, l ≠ j → l ≠ i → e l = c l := fun l hj hi ↦ hl l hi hj
      simp only [eq_true hl, eq_true hl', true_and]
      split_ifs <;> first | rfl | (exfalso; omega) | simp
    · have hl' : ¬ ∀ l, l ≠ j → l ≠ i → e l = c l := fun h' ↦ hl fun l hi hj ↦ h' l hj hi
      simp [hl, hl']

/-- The longest divided difference on three variables sends `X i ^ 2 * X j` to one. -/
theorem demazure_triple_X_sq_mul_X {k : σ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    demazure R hij (demazure R hjk (demazure R hij (X i ^ 2 * X j))) = 1 := by
  simp [demazure_mul, demazure_X_of_ne hij hik.symm hjk.symm,
    demazure_X_of_ne hjk hij hik, Equiv.swap_apply_of_ne_of_ne hij hik, pow_two]

end TauCeti
