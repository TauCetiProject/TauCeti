/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Lusztig
public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
public import TauCeti.Algebra.MvPolynomial.Laurent.PermRepresentation
import Mathlib.Tactic.LinearCombination

/-!
# Demazure and Demazure–Lusztig operators on Laurent polynomials

For a commutative ring `R` and distinct variable indices `i ≠ j`, the divided difference
`f ↦ (f - s f) / (X i - X j)`, where `s` swaps `X i` and `X j`, is exact on the Laurent ring
`TauCeti.LaurentRing R σ` as it is on polynomials. A Laurent polynomial becomes a polynomial
after multiplication by a monomial whose exponents of `X i` and `X j` agree, and such a monomial
is fixed by `s`. The Laurent divided difference `TauCeti.LaurentRing.demazure R h` is therefore
the extension of the polynomial divided difference `TauCeti.demazure R h` along the localization
`MvPolynomial.toLaurent`, and no inverse of `X i - X j` is needed in `R`.

The Laurent Demazure–Lusztig operator `TauCeti.LaurentRing.demazureLusztig t h` is given by the
same integral formula `T f = t f - (t X i - X j) ∂ f` as its polynomial counterpart
`TauCeti.demazureLusztig t h`, which it extends. It satisfies the quadratic relation
`T² = (t - 1) T + t`, the braid and far-commutation relations, and the Bernstein relation
`T (p f) = (s p) (T f) - (t - 1) X j (∂ p) f` for every Laurent polynomial `p`, in particular
for every Laurent monomial `X^λ` with `λ ∈ ℤ^σ`. The operators commute with multiplication by
Laurent polynomials fixed by the transposition, such as the product of all the variables.

At `t = 1` each operator is the transposition of its two variables. Together with the
multiplications by Laurent monomials, the adjacent operators at `t = 1` then generate a copy of
the group algebra of `ℤ^n ⋊ S_n`, acting through the lattice-permutation representation
`TauCeti.LaurentRing.latticePermRep`, which is faithful over every commutative ring.

## Main definitions

* `TauCeti.LaurentRing.demazure R h`: the Laurent divided difference for the pair `(i, j)`.
* `TauCeti.LaurentRing.demazureLusztig t h`: the Laurent Demazure–Lusztig operator.
* `TauCeti.LaurentRing.adjDemazureLusztig t n i`: the operator `T_i` for the adjacent variables
  `i` and `i + 1` of `Fin n`.

## Main results

* `TauCeti.LaurentRing.demazure_toLaurent`, `TauCeti.LaurentRing.demazureLusztig_toLaurent`:
  the Laurent operators extend the polynomial ones.
* `TauCeti.LaurentRing.demazure_eq_iff`, `TauCeti.LaurentRing.demazureLusztig_eq_iff`: the
  cleared-denominator characterizations.
* `TauCeti.LaurentRing.demazure_mul`: the twisted Leibniz rule.
* `TauCeti.LaurentRing.demazureLusztig_sq`, `TauCeti.LaurentRing.demazureLusztig_braid`,
  `TauCeti.LaurentRing.demazureLusztig_comm`: the finite Hecke relations, and their adjacent
  forms `TauCeti.LaurentRing.adjDemazureLusztig_sq`, `TauCeti.LaurentRing.adjDemazureLusztig_braid`
  and `TauCeti.LaurentRing.adjDemazureLusztig_comm`.
* `TauCeti.LaurentRing.demazureLusztig_mul`: the Bernstein relation, with the cross relation
  `TauCeti.LaurentRing.demazureLusztig_X_left_mul_demazureLusztig`, `T X_i T = t X_j`.
* `TauCeti.LaurentRing.demazureLusztig_inv_unitX_left`,
  `TauCeti.LaurentRing.demazureLusztig_inv_unitX_right`: the values
  `T X_i⁻¹ = t X_j⁻¹ + (t - 1) X_i⁻¹` and `T X_j⁻¹ = X_i⁻¹` on inverse variables.
* `TauCeti.LaurentRing.demazureLusztig_one_eq_rename`, `TauCeti.LaurentRing.adjDemazureLusztig_one`:
  at `t = 1` the operator is the transposition of the two variables.
* `TauCeti.LaurentRing.adjoin_adjDemazureLusztig_one`,
  `TauCeti.LaurentRing.groupAlgebraEquivAdjoinDemazureLusztigOne`: at `t = 1` the adjacent
  operators and the multiplications by Laurent monomials generate the image of the group algebra
  of `ℤ^n ⋊ S_n`, which is isomorphic to that group algebra.

## References

* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, Cambridge Tracts in
  Mathematics 157, Cambridge University Press, 2003, §4.3, (4.3.1)–(4.3.3), pp. 62–63, for the
  Demazure–Lusztig action on the group algebra of the lattice, and §4.2 for the Bernstein
  relation.
-/

public section

namespace TauCeti.LaurentRing

open MvPolynomial (toLaurent toLaurent_X isUnit_toLaurent_monomial_one)

variable {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ] {i j k l : σ}

/-- The polynomial divided difference, cleared of its denominator, read in the Laurent ring. -/
private theorem X_sub_X_mul_toLaurent_demazure (h : i ≠ j) (p : MvPolynomial σ R) :
    (X i - X j) * toLaurent (TauCeti.demazure R h p) =
      toLaurent p - toLaurent (MvPolynomial.rename (Equiv.swap i j) p) := by
  simpa only [map_mul, map_sub, toLaurent_X] using
    congrArg toLaurent (TauCeti.X_sub_X_mul_demazure h p)

/-- Every Laurent polynomial `f` has an exact divided difference: some `g` with
`(X i - X j) g = f - s f`, where `s` swaps `X i` and `X j`. -/
theorem exists_X_sub_X_mul_eq (h : i ≠ j) (f : LaurentRing R σ) :
    ∃ g, (X i - X j) * g = f - rename (Equiv.swap i j) f := by
  obtain ⟨n, p, hn, hp⟩ := exists_mul_toLaurent_monomial_eq_on f {i, j}
  have hu := isUnit_toLaurent_monomial_one (R := R) n
  have hs := rename_swap_toLaurent_monomial_of_eq (R := R) n 1 (hn i (by simp) j (by simp))
  refine ⟨↑hu.unit⁻¹ * toLaurent (TauCeti.demazure R h p), hu.mul_left_cancel ?_⟩
  -- Multiply through by the swap-fixed monomial, which turns both sides into polynomials.
  have hsf : toLaurent (MvPolynomial.monomial n 1) * rename (Equiv.swap i j) f =
      toLaurent (MvPolynomial.rename (Equiv.swap i j) p) := by
    rw [← rename_toLaurent, ← hp, map_mul, hs, mul_comm]
  linear_combination (X i - X j) * toLaurent (TauCeti.demazure R h p) * hu.mul_val_inv +
    X_sub_X_mul_toLaurent_demazure h p - hp + hsf

variable (R) in
/-- The divided difference `f ↦ (f - s f) / (X i - X j)` on Laurent polynomials, where `s` swaps
the variables `X i` and `X j`. The quotient is exact, so it is a Laurent polynomial over every
commutative coefficient ring. -/
noncomputable def demazure (h : i ≠ j) : Module.End R (LaurentRing R σ) where
  toFun f := (exists_X_sub_X_mul_eq h f).choose
  map_add' f g := (isRegular_X_sub_X h).left <| by
    dsimp only
    rw [mul_add, (exists_X_sub_X_mul_eq h f).choose_spec, (exists_X_sub_X_mul_eq h g).choose_spec,
      (exists_X_sub_X_mul_eq h (f + g)).choose_spec, map_add]
    abel
  map_smul' r f := (isRegular_X_sub_X h).left <| by
    dsimp only
    rw [RingHom.id_apply, mul_smul_comm, (exists_X_sub_X_mul_eq h f).choose_spec,
      (exists_X_sub_X_mul_eq h (r • f)).choose_spec, map_smul, smul_sub]

/-- The divided difference with its denominator cleared. -/
theorem X_sub_X_mul_demazure (h : i ≠ j) (f : LaurentRing R σ) :
    (X i - X j) * demazure R h f = f - rename (Equiv.swap i j) f :=
  (exists_X_sub_X_mul_eq h f).choose_spec

/-- The divided difference is the unique solution of the cleared-denominator identity. -/
theorem demazure_eq_iff (h : i ≠ j) {f g : LaurentRing R σ} :
    demazure R h f = g ↔ (X i - X j) * g = f - rename (Equiv.swap i j) f := by
  rw [← X_sub_X_mul_demazure h]
  exact ⟨fun he ↦ by rw [he], fun he ↦ (isRegular_X_sub_X h).left he.symm⟩

/-- The Laurent divided difference extends the polynomial divided difference. -/
@[simp]
theorem demazure_toLaurent (h : i ≠ j) (p : MvPolynomial σ R) :
    demazure R h (toLaurent p) = toLaurent (TauCeti.demazure R h p) := by
  rw [demazure_eq_iff, rename_toLaurent]
  exact X_sub_X_mul_toLaurent_demazure h p

/-- The divided difference vanishes exactly on the Laurent polynomials fixed by the swap. -/
@[simp]
theorem demazure_eq_zero_iff (h : i ≠ j) {f : LaurentRing R σ} :
    demazure R h f = 0 ↔ rename (Equiv.swap i j) f = f := by
  rw [demazure_eq_iff, mul_zero, eq_comm, sub_eq_zero, eq_comm]

/-- Constants have zero divided difference. -/
theorem demazure_algebraMap (h : i ≠ j) (r : R) :
    demazure R h (algebraMap R (LaurentRing R σ) r) = 0 := by
  simp [demazure_eq_zero_iff]

/-- The unit Laurent polynomial has zero divided difference. -/
@[simp]
theorem demazure_one (h : i ≠ j) : demazure R h (1 : LaurentRing R σ) = 0 := by
  simp [demazure_eq_zero_iff]

/-- The divided difference of the first variable is one. -/
@[simp]
theorem demazure_X_left (h : i ≠ j) : demazure R h (X i : LaurentRing R σ) = 1 := by
  simp [demazure_eq_iff]

/-- The divided difference of the second variable is minus one. -/
@[simp]
theorem demazure_X_right (h : i ≠ j) : demazure R h (X j : LaurentRing R σ) = -1 := by
  simp [demazure_eq_iff]

/-- A variable outside the pair has zero divided difference. -/
@[simp]
theorem demazure_X_of_ne (h : i ≠ j) (hi : l ≠ i) (hj : l ≠ j) :
    demazure R h (X l : LaurentRing R σ) = 0 := by
  simp [demazure_eq_zero_iff, Equiv.swap_apply_of_ne_of_ne hi hj]

/-- The twisted Leibniz rule `∂ (f g) = (∂ f) g + (s f) (∂ g)`. -/
theorem demazure_mul (h : i ≠ j) (f g : LaurentRing R σ) :
    demazure R h (f * g) = demazure R h f * g + rename (Equiv.swap i j) f * demazure R h g := by
  rw [demazure_eq_iff, map_mul]
  linear_combination g * X_sub_X_mul_demazure h f +
    rename (Equiv.swap i j) f * X_sub_X_mul_demazure h g

/-- Multiplication by a Laurent polynomial fixed by the swap commutes with the divided
difference. -/
theorem demazure_mul_of_rename_eq (h : i ≠ j) {f : LaurentRing R σ}
    (hf : rename (Equiv.swap i j) f = f) (g : LaurentRing R σ) :
    demazure R h (f * g) = f * demazure R h g := by
  rw [demazure_mul, (demazure_eq_zero_iff h).2 hf, zero_mul, zero_add, hf]

/-- A divided difference is fixed by the swap. -/
@[simp]
theorem rename_swap_demazure (h : i ≠ j) (f : LaurentRing R σ) :
    rename (Equiv.swap i j) (demazure R h f) = demazure R h f := by
  refine (isRegular_X_sub_X (R := R) h).left ?_
  have key := congrArg (rename (Equiv.swap i j)) (X_sub_X_mul_demazure h f)
  have hss : rename (Equiv.swap i j) (rename (Equiv.swap i j) f) = f := by
    rw [rename_rename, show (⇑(Equiv.swap i j) ∘ ⇑(Equiv.swap i j)) = id from
      funext (Equiv.swap_apply_self i j), rename_id, AlgHom.id_apply]
  simp only [map_mul, map_sub, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, hss]
    at key
  dsimp only
  rw [X_sub_X_mul_demazure]
  linear_combination -key

/-- Divided differences square to zero. -/
@[simp]
theorem demazure_demazure (h : i ≠ j) (f : LaurentRing R σ) :
    demazure R h (demazure R h f) = 0 :=
  (demazure_eq_zero_iff h).2 (rename_swap_demazure h f)

/-- The divided difference of the inverse of the first variable is `-X_i⁻¹ X_j⁻¹`. -/
theorem demazure_inv_unitX_left (h : i ≠ j) :
    demazure R h (↑(unitX (R := R) i)⁻¹ : LaurentRing R σ) =
      -(↑(unitX (R := R) i)⁻¹ * ↑(unitX (R := R) j)⁻¹) := by
  have hX := X_mul_inv_unitX (R := R) (K := σ)
  rw [demazure_eq_iff, rename_inv_unitX, Equiv.swap_apply_left]
  linear_combination (↑(unitX (R := R) i)⁻¹ : LaurentRing R σ) * hX j -
    (↑(unitX (R := R) j)⁻¹ : LaurentRing R σ) * hX i

/-- The divided difference of the inverse of the second variable is `X_i⁻¹ X_j⁻¹`. -/
theorem demazure_inv_unitX_right (h : i ≠ j) :
    demazure R h (↑(unitX (R := R) j)⁻¹ : LaurentRing R σ) =
      ↑(unitX (R := R) i)⁻¹ * ↑(unitX (R := R) j)⁻¹ := by
  have hX := X_mul_inv_unitX (R := R) (K := σ)
  rw [demazure_eq_iff, rename_inv_unitX, Equiv.swap_apply_right]
  linear_combination (↑(unitX (R := R) j)⁻¹ : LaurentRing R σ) * hX i -
    (↑(unitX (R := R) i)⁻¹ : LaurentRing R σ) * hX j

/-- The Demazure–Lusztig operator `f ↦ t f - (t X i - X j) ∂ f` on Laurent polynomials, for an
ordered pair of distinct variables, where `∂` is the Laurent divided difference
`TauCeti.LaurentRing.demazure R h`. -/
noncomputable def demazureLusztig (t : R) (h : i ≠ j) : Module.End R (LaurentRing R σ) :=
  t • LinearMap.id -
    LinearMap.mulLeft R (algebraMap R (LaurentRing R σ) t * X i - X j) ∘ₗ demazure R h

/-- The Laurent Demazure–Lusztig operator as a combination of the identity and the divided
difference. -/
theorem demazureLusztig_def (t : R) (h : i ≠ j) :
    demazureLusztig t h = t • LinearMap.id -
      LinearMap.mulLeft R (algebraMap R (LaurentRing R σ) t * X i - X j) ∘ₗ demazure R h :=
  (rfl)

/-- The Laurent Demazure–Lusztig operator evaluated through the divided difference. -/
theorem demazureLusztig_apply (t : R) (h : i ≠ j) (f : LaurentRing R σ) :
    demazureLusztig t h f = algebraMap R _ t * f -
      (algebraMap R (LaurentRing R σ) t * X i - X j) * demazure R h f := by
  rw [demazureLusztig_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, Algebra.smul_def]

/-- Laurent Demazure–Lusztig operators depend only on the two variables. -/
theorem demazureLusztig_congr {i i' j j' : σ} (t : R) (hi : i = i') (hj : j = j') (h : i ≠ j)
    (h' : i' ≠ j') : demazureLusztig t h = demazureLusztig (R := R) t h' := by
  subst hi hj
  rfl

/-- The Laurent Demazure–Lusztig operator extends the polynomial Demazure–Lusztig operator. -/
@[simp]
theorem demazureLusztig_toLaurent (t : R) (h : i ≠ j) (p : MvPolynomial σ R) :
    demazureLusztig t h (toLaurent p) = toLaurent (TauCeti.demazureLusztig t h p) := by
  rw [demazureLusztig_apply, TauCeti.demazureLusztig_apply, demazure_toLaurent]
  simp [← MvPolynomial.algebraMap_eq]

/-- The Laurent Demazure–Lusztig operator with its denominator `X i - X j` cleared. -/
theorem X_sub_X_mul_demazureLusztig (t : R) (h : i ≠ j) (f : LaurentRing R σ) :
    (X i - X j) * demazureLusztig t h f = algebraMap R _ t * (X i - X j) * f +
      (algebraMap R (LaurentRing R σ) t * X i - X j) * (rename (Equiv.swap i j) f - f) := by
  linear_combination (X i - X j) * demazureLusztig_apply t h f -
    (algebraMap R (LaurentRing R σ) t * X i - X j) * X_sub_X_mul_demazure h f

/-- A Laurent polynomial is the Demazure–Lusztig image of `f` exactly when it satisfies the
cleared-denominator identity. -/
theorem demazureLusztig_eq_iff (t : R) (h : i ≠ j) {f g : LaurentRing R σ} :
    demazureLusztig t h f = g ↔
      (X i - X j) * g = algebraMap R _ t * (X i - X j) * f +
        (algebraMap R (LaurentRing R σ) t * X i - X j) * (rename (Equiv.swap i j) f - f) := by
  rw [← X_sub_X_mul_demazureLusztig t h]
  exact ⟨fun he ↦ by rw [he], fun he ↦ (isRegular_X_sub_X h).left he.symm⟩

/-- A Laurent polynomial fixed by the transposition is an eigenvector of eigenvalue `t`. -/
theorem demazureLusztig_of_rename_eq (t : R) (h : i ≠ j) {f : LaurentRing R σ}
    (hf : rename (Equiv.swap i j) f = f) : demazureLusztig t h f = algebraMap R _ t * f := by
  rw [demazureLusztig_apply, (demazure_eq_zero_iff h).2 hf, mul_zero, sub_zero]

/-- Laurent Demazure–Lusztig operators multiply constants by `t`. -/
theorem demazureLusztig_algebraMap (t : R) (h : i ≠ j) (r : R) :
    demazureLusztig t h (algebraMap R (LaurentRing R σ) r) =
      algebraMap R _ t * algebraMap R _ r :=
  demazureLusztig_of_rename_eq t h (AlgHom.commutes _ r)

/-- Laurent Demazure–Lusztig operators send `1` to `t`. -/
@[simp]
theorem demazureLusztig_one (t : R) (h : i ≠ j) :
    demazureLusztig t h (1 : LaurentRing R σ) = algebraMap R _ t := by
  rw [demazureLusztig_of_rename_eq t h (map_one _), mul_one]

/-- The Laurent Demazure–Lusztig operator for `(i, j)` sends `X i` to `X j`. -/
@[simp]
theorem demazureLusztig_X_left (t : R) (h : i ≠ j) :
    demazureLusztig t h (X i : LaurentRing R σ) = X j := by
  rw [demazureLusztig_apply, demazure_X_left]
  ring

/-- The Laurent Demazure–Lusztig operator for `(i, j)` sends `X j` to `t X i + (t - 1) X j`. -/
@[simp]
theorem demazureLusztig_X_right (t : R) (h : i ≠ j) :
    demazureLusztig t h (X j : LaurentRing R σ) =
      algebraMap R _ t * X i + algebraMap R _ (t - 1) * X j := by
  rw [demazureLusztig_apply, demazure_X_right, map_sub, map_one]
  ring

/-- A variable outside the pair is multiplied by `t`. -/
@[simp]
theorem demazureLusztig_X_of_ne (t : R) (h : i ≠ j) (hi : l ≠ i) (hj : l ≠ j) :
    demazureLusztig t h (X l : LaurentRing R σ) = algebraMap R _ t * X l :=
  demazureLusztig_of_rename_eq t h (by rw [rename_X, Equiv.swap_apply_of_ne_of_ne hi hj])

/-- At `t = 1` the Laurent Demazure–Lusztig operator is the transposition of the two
variables. -/
@[simp]
theorem demazureLusztig_one_eq_rename (h : i ≠ j) :
    demazureLusztig (1 : R) h = (rename (R := R) (Equiv.swap i j)).toLinearMap := by
  refine LinearMap.ext fun f ↦ ?_
  rw [demazureLusztig_eq_iff, map_one]
  simp only [AlgHom.toLinearMap_apply]
  ring

/-- The divided difference of a Demazure–Lusztig image is minus the divided difference. -/
@[simp]
theorem demazure_demazureLusztig (t : R) (h : i ≠ j) (f : LaurentRing R σ) :
    demazure R h (demazureLusztig t h f) = -demazure R h f := by
  simp only [demazureLusztig_apply, map_sub, demazure_mul, demazure_algebraMap, demazure_X_left,
    AlgHom.commutes, demazure_X_right, demazure_demazure]
  ring

/-- The quadratic relation `T (T f) = (t - 1) T f + t f`. -/
@[simp]
theorem demazureLusztig_demazureLusztig (t : R) (h : i ≠ j) (f : LaurentRing R σ) :
    demazureLusztig t h (demazureLusztig t h f) =
      algebraMap R _ (t - 1) * demazureLusztig t h f + algebraMap R _ t * f := by
  rw [demazureLusztig_apply _ _ (demazureLusztig t h f), demazure_demazureLusztig,
    demazureLusztig_apply, map_sub, map_one]
  ring

/-- The quadratic Hecke relation `T² = (t - 1) T + t` with eigenvalues `t` and `-1`. -/
@[simp]
theorem demazureLusztig_sq (t : R) (h : i ≠ j) :
    demazureLusztig (σ := σ) t h ^ 2 = (t - 1) • demazureLusztig t h + t • 1 := by
  refine LinearMap.ext fun f ↦ ?_
  rw [pow_two, mul_apply_eq_comp, demazureLusztig_demazureLusztig, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, Algebra.smul_def,
    Algebra.smul_def]

/-- The Bernstein relation: commuting multiplication by a Laurent polynomial `p` past the
Demazure–Lusztig operator applies the transposition to `p`, up to the correction
`-(t - 1) X j ∂ p`. For a Laurent monomial `p = X^λ` this is the Bernstein relation of the affine
Hecke algebra. -/
theorem demazureLusztig_mul (t : R) (h : i ≠ j) (p f : LaurentRing R σ) :
    demazureLusztig t h (p * f) =
      rename (Equiv.swap i j) p * demazureLusztig t h f -
        algebraMap R _ (t - 1) * X j * demazure R h p * f := by
  simp only [demazureLusztig_apply, demazure_mul, map_sub, map_one]
  linear_combination (-algebraMap R (LaurentRing R σ) t * f) * X_sub_X_mul_demazure h p

/-- The Bernstein relation `T (X_i f) = X_j T f - (t - 1) X_j f`. -/
theorem demazureLusztig_X_left_mul (t : R) (h : i ≠ j) (f : LaurentRing R σ) :
    demazureLusztig t h (X i * f) =
      X j * demazureLusztig t h f - algebraMap R _ (t - 1) * X j * f := by
  rw [demazureLusztig_mul, rename_X, Equiv.swap_apply_left, demazure_X_left, mul_one]

/-- The Bernstein relation for the second variable, `T (X_j f) = X_i T f + (t - 1) X_j f`. -/
theorem demazureLusztig_X_right_mul (t : R) (h : i ≠ j) (f : LaurentRing R σ) :
    demazureLusztig t h (X j * f) =
      X i * demazureLusztig t h f + algebraMap R _ (t - 1) * X j * f := by
  rw [demazureLusztig_mul, rename_X, Equiv.swap_apply_right, demazure_X_right]
  ring

/-- The cross relation `T X_i T = t X_j`. -/
theorem demazureLusztig_X_left_mul_demazureLusztig (t : R) (h : i ≠ j) (f : LaurentRing R σ) :
    demazureLusztig t h (X i * demazureLusztig t h f) = algebraMap R _ t * X j * f := by
  rw [demazureLusztig_X_left_mul, demazureLusztig_demazureLusztig, map_sub, map_one]
  ring

/-- The Laurent Demazure–Lusztig operator for `(i, j)` sends `X i⁻¹` to
`t X j⁻¹ + (t - 1) X i⁻¹`. -/
theorem demazureLusztig_inv_unitX_left (t : R) (h : i ≠ j) :
    demazureLusztig t h (↑(unitX (R := R) i)⁻¹ : LaurentRing R σ) =
      algebraMap R _ t * ↑(unitX (R := R) j)⁻¹ +
        algebraMap R _ (t - 1) * ↑(unitX (R := R) i)⁻¹ := by
  rw [demazureLusztig_apply, demazure_inv_unitX_left]
  have hX := X_mul_inv_unitX (R := R) (K := σ)
  rw [map_sub, map_one]
  linear_combination (algebraMap R (LaurentRing R σ) t * ↑(unitX (R := R) j)⁻¹) * hX i -
    (↑(unitX (R := R) i)⁻¹ : LaurentRing R σ) * hX j

/-- The Laurent Demazure–Lusztig operator for `(i, j)` sends `X j⁻¹` to `X i⁻¹`. -/
theorem demazureLusztig_inv_unitX_right (t : R) (h : i ≠ j) :
    demazureLusztig t h (↑(unitX (R := R) j)⁻¹ : LaurentRing R σ) =
      ↑(unitX (R := R) i)⁻¹ := by
  have hX := X_mul_inv_unitX (R := R) (K := σ)
  have key := demazureLusztig_X_right_mul t h (↑(unitX (R := R) j)⁻¹ : LaurentRing R σ)
  rw [hX, demazureLusztig_one, map_sub, map_one] at key
  -- `key` reads `t = X i * T X_j⁻¹ + (t - 1)`, so `T X_j⁻¹` is the inverse of `X i`.
  calc demazureLusztig t h (↑(unitX (R := R) j)⁻¹ : LaurentRing R σ)
      = ↑(unitX (R := R) i)⁻¹ * (X i * demazureLusztig t h ↑(unitX (R := R) j)⁻¹) := by
        rw [← mul_assoc, mul_comm _ (X i), hX, one_mul]
    _ = ↑(unitX (R := R) i)⁻¹ := by
        rw [show X i * demazureLusztig t h ↑(unitX (R := R) j)⁻¹ = (1 : LaurentRing R σ) by
          linear_combination -key - (algebraMap R (LaurentRing R σ) t - 1) * hX j, mul_one]

/-- Multiplication by a Laurent polynomial fixed by the swap commutes with the Demazure–Lusztig
operator. -/
theorem demazureLusztig_mul_of_rename_eq (t : R) (h : i ≠ j) {g : LaurentRing R σ}
    (hg : rename (Equiv.swap i j) g = g) (f : LaurentRing R σ) :
    demazureLusztig t h (g * f) = g * demazureLusztig t h f := by
  rw [demazureLusztig_apply, demazureLusztig_apply, demazure_mul_of_rename_eq h hg]
  ring

/-- Multiplication by a variable outside the pair commutes with the Demazure–Lusztig
operator. -/
theorem demazureLusztig_X_mul_of_ne (t : R) (h : i ≠ j) (hi : l ≠ i) (hj : l ≠ j)
    (f : LaurentRing R σ) :
    demazureLusztig t h (X l * f) = X l * demazureLusztig t h f :=
  demazureLusztig_mul_of_rename_eq t h (by rw [rename_X, Equiv.swap_apply_of_ne_of_ne hi hj]) f

/-- A Demazure–Lusztig operator commutes with multiplication by monomials whose exponents of
its two variables agree. -/
private theorem demazureLusztig_toLaurent_monomial_mul (t : R) (h : i ≠ j) {n : σ →₀ ℕ}
    (hn : n i = n j) (f : LaurentRing R σ) :
    demazureLusztig t h (toLaurent (MvPolynomial.monomial n 1) * f) =
      toLaurent (MvPolynomial.monomial n 1) * demazureLusztig t h f :=
  demazureLusztig_mul_of_rename_eq t h (rename_swap_toLaurent_monomial_of_eq n 1 hn) f

/-- Laurent Demazure–Lusztig operators for disjoint pairs of variables commute. -/
theorem demazureLusztig_comm (t : R) (h : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (demazureLusztig (σ := σ) t h) (demazureLusztig t hkl) := by
  refine linearMap_ext_toLaurent {i, j, k, l} (fun n hn f ↦ ?_) (fun n hn f ↦ ?_) fun p ↦ ?_
  · simp only [mul_apply_eq_comp]
    rw [demazureLusztig_toLaurent_monomial_mul t hkl (hn k (by simp) l (by simp)),
      demazureLusztig_toLaurent_monomial_mul t h (hn i (by simp) j (by simp))]
  · simp only [mul_apply_eq_comp]
    rw [demazureLusztig_toLaurent_monomial_mul t h (hn i (by simp) j (by simp)),
      demazureLusztig_toLaurent_monomial_mul t hkl (hn k (by simp) l (by simp))]
  · simp only [mul_apply_eq_comp, demazureLusztig_toLaurent]
    rw [← mul_apply_eq_comp, (TauCeti.demazureLusztig_comm t h hkl hik hil hjk hjl).eq,
      mul_apply_eq_comp]

/-- Laurent Demazure–Lusztig operators on three distinct variables satisfy the braid
relation. -/
theorem demazureLusztig_braid (t : R) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    demazureLusztig (σ := σ) t hij * demazureLusztig t hjk * demazureLusztig t hij =
      demazureLusztig t hjk * demazureLusztig t hij * demazureLusztig t hjk := by
  refine linearMap_ext_toLaurent {i, j, k} (fun n hn f ↦ ?_) (fun n hn f ↦ ?_) fun p ↦ ?_
  · simp only [mul_apply_eq_comp]
    rw [demazureLusztig_toLaurent_monomial_mul t hij (hn i (by simp) j (by simp)),
      demazureLusztig_toLaurent_monomial_mul t hjk (hn j (by simp) k (by simp)),
      demazureLusztig_toLaurent_monomial_mul t hij (hn i (by simp) j (by simp))]
  · simp only [mul_apply_eq_comp]
    rw [demazureLusztig_toLaurent_monomial_mul t hjk (hn j (by simp) k (by simp)),
      demazureLusztig_toLaurent_monomial_mul t hij (hn i (by simp) j (by simp)),
      demazureLusztig_toLaurent_monomial_mul t hjk (hn j (by simp) k (by simp))]
  · have hb := LinearMap.congr_fun (TauCeti.demazureLusztig_braid t hij hjk hik) p
    simp only [mul_apply_eq_comp] at hb ⊢
    simp only [demazureLusztig_toLaurent, hb]

/-- The Laurent Demazure–Lusztig operator for the adjacent variables numbered `i` and `i + 1` in
`Fin n`. For zero or one variable, the indexing type is empty. -/
noncomputable def adjDemazureLusztig (t : R) (n : ℕ) (i : Fin (n - 1)) :
    Module.End R (LaurentRing R (Fin n)) :=
  demazureLusztig t (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) (by simp [Fin.ext_iff])

/-- The adjacent operator is the Laurent Demazure–Lusztig operator for its two consecutive
indices. -/
theorem adjDemazureLusztig_def (t : R) (n : ℕ) (i : Fin (n - 1)) :
    adjDemazureLusztig t n i =
      demazureLusztig t (i := (⟨i, by omega⟩ : Fin n)) (j := ⟨i + 1, by omega⟩)
        (by simp [Fin.ext_iff]) := (rfl)

/-- The adjacent Laurent operator extends the adjacent polynomial operator. -/
@[simp]
theorem adjDemazureLusztig_toLaurent (t : R) (n : ℕ) (i : Fin (n - 1))
    (p : MvPolynomial (Fin n) R) :
    adjDemazureLusztig t n i (toLaurent p) = toLaurent (TauCeti.adjDemazureLusztig t n i p) := by
  rw [adjDemazureLusztig_def, TauCeti.adjDemazureLusztig_def]
  exact demazureLusztig_toLaurent t _ p

/-- The quadratic Hecke relation `T_i² = (t - 1) T_i + t` for the adjacent operators. -/
@[simp]
theorem adjDemazureLusztig_sq (t : R) (n : ℕ) (i : Fin (n - 1)) :
    adjDemazureLusztig t n i ^ 2 = (t - 1) • adjDemazureLusztig t n i + t • 1 :=
  demazureLusztig_sq t _

/-- The braid relation `T_i T_j T_i = T_j T_i T_j` for adjacent operators with `j = i + 1`. -/
theorem adjDemazureLusztig_braid (t : R) (n : ℕ) {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) :
    adjDemazureLusztig t n i * adjDemazureLusztig t n j * adjDemazureLusztig t n i =
      adjDemazureLusztig t n j * adjDemazureLusztig t n i * adjDemazureLusztig t n j := by
  have hj : adjDemazureLusztig t n j =
      demazureLusztig t (i := (⟨i + 1, by omega⟩ : Fin n)) (j := ⟨i + 2, by omega⟩)
        (by simp [Fin.ext_iff]) :=
    demazureLusztig_congr t (Fin.ext hij.symm) (Fin.ext (by dsimp only; omega)) _ _
  rw [adjDemazureLusztig_def, hj]
  exact demazureLusztig_braid t _ _ (by simp [Fin.ext_iff])

/-- Adjacent operators `T_i` and `T_j` with `i + 1 < j` commute. -/
theorem adjDemazureLusztig_comm (t : R) (n : ℕ) {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 < j) :
    Commute (adjDemazureLusztig t n i) (adjDemazureLusztig t n j) := by
  rw [adjDemazureLusztig_def, adjDemazureLusztig_def]
  exact demazureLusztig_comm t _ _ (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only; omega)) (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only; omega))

/-- At `t = 1` the adjacent operator `T_i` renames the variables along the transposition of the
variables numbered `i` and `i + 1`. -/
@[simp]
theorem adjDemazureLusztig_one (n : ℕ) (i : Fin (n - 1)) :
    adjDemazureLusztig (1 : R) n i =
      (rename (R := R) (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩)).toLinearMap :=
  demazureLusztig_one_eq_rename _

/-- The transpositions of adjacent variables generate the permutations of `Fin n` as a monoid. -/
private theorem closure_range_swap_adj (n : ℕ) :
    Submonoid.closure (Set.range fun i : Fin (n - 1) ↦
      Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩) = ⊤ := by
  cases n with
  | zero => exact eq_top_iff.mpr fun g _ ↦ Subsingleton.elim g 1 ▸ one_mem _
  | succ m =>
    -- `Fin (m + 1 - 1)` reduces to `Fin m`, and `⟨i, _⟩` and `⟨i + 1, _⟩` are by definition
    -- `i.castSucc` and `i.succ`, so this is Mathlib's generation by adjacent transpositions.
    exact Equiv.Perm.mclosure_swap_castSucc_succ m

/-- **At `t = 1` the operators generate the group algebra of `ℤ^n ⋊ S_n`.** The subalgebra of
operators generated by the adjacent Demazure–Lusztig operators at `t = 1` and the multiplications
by Laurent monomials is the image of the group algebra of `ℤ^n ⋊ S_n` in the lattice-permutation
representation. -/
theorem adjoin_adjDemazureLusztig_one (n : ℕ) :
    Algebra.adjoin R (Set.range (adjDemazureLusztig (1 : R) n) ∪
      Set.range fun m : Fin n →₀ ℤ ↦
        LinearMap.mulLeft R (AddMonoidAlgebra.single m 1 : LaurentRing R (Fin n))) =
      (latticePermRep R (Fin n)).asAlgebraHom.range := by
  rw [range_asAlgebraHom_latticePermRep (closure_range_swap_adj n), ← Set.range_comp]
  congr 3
  exact funext fun i ↦ adjDemazureLusztig_one n i

/-- **The `t = 1` specialization is the group algebra of `ℤ^n ⋊ S_n`.** The algebra of operators
on the Laurent ring generated by the adjacent Demazure–Lusztig operators at `t = 1` and the
multiplications by Laurent monomials is isomorphic to the group algebra of `ℤ^n ⋊ S_n`, through
its lattice-permutation representation. -/
noncomputable def groupAlgebraEquivAdjoinDemazureLusztigOne (n : ℕ) :
    MonoidAlgebra R (Multiplicative (Fin n →₀ ℤ) ⋊[permExponentAut (Fin n)] Equiv.Perm (Fin n))
      ≃ₐ[R] Algebra.adjoin R (Set.range (adjDemazureLusztig (1 : R) n) ∪
        Set.range fun m : Fin n →₀ ℤ ↦
          LinearMap.mulLeft R (AddMonoidAlgebra.single m 1 : LaurentRing R (Fin n))) :=
  (AlgEquiv.ofInjective _ (asAlgebraHom_latticePermRep_injective R (Fin n))).trans
    (Subalgebra.equivOfEq _ _ (adjoin_adjDemazureLusztig_one n).symm)

/-- The isomorphism sends a group algebra element to the operator by which it acts. -/
@[simp]
theorem coe_groupAlgebraEquivAdjoinDemazureLusztigOne_apply (n : ℕ)
    (a : MonoidAlgebra R
      (Multiplicative (Fin n →₀ ℤ) ⋊[permExponentAut (Fin n)] Equiv.Perm (Fin n))) :
    (groupAlgebraEquivAdjoinDemazureLusztigOne n a : Module.End R (LaurentRing R (Fin n))) =
      (latticePermRep R (Fin n)).asAlgebraHom a :=
  (rfl)

end TauCeti.LaurentRing
