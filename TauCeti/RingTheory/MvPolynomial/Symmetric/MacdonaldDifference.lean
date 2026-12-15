/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Discriminant
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Macdonald's difference operators preserve symmetric polynomials

Let `R` be a commutative domain, `q t : R`, and let `K` be the fraction field of the polynomial
ring in the variables `x₀, …, x_{N-1}` over `R`. For a set `I` of variables, `τ_I` replaces `xᵢ`
by `q xᵢ` for `i ∈ I`. Macdonald's `r`-th difference operator is
`D_N^r f = t^{r(r-1)/2} ∑_{|I| = r} (∏_{i ∈ I, j ∉ I} (t xᵢ - xⱼ) / (xᵢ - xⱼ)) τ_I f`,
a priori a rational function. We prove that it sends symmetric polynomials to symmetric
polynomials, for every `q` and `t`.

## Main definitions

* `TauCeti.Macdonald.coordinate i`: the variable `xᵢ` in the fraction field.
* `TauCeti.Macdonald.shift q I f`: the image of `f` under `xᵢ ↦ q xᵢ` for `i ∈ I`.
* `TauCeti.Macdonald.coefficient t I`: the product `∏_{i ∈ I, j ∉ I} (t xᵢ - xⱼ) / (xᵢ - xⱼ)`.
* `TauCeti.Macdonald.difference q t r f`: the difference operator `D_N^r` applied to `f`.

## Main results

* `TauCeti.Macdonald.difference_preserves`: for a symmetric polynomial `f`, `D_N^r f` is the
  image of a symmetric polynomial.
* `TauCeti.Macdonald.difference_zero`, `TauCeti.Macdonald.difference_of_lt`: `D_N^0` is the
  identity and `D_N^r = 0` for `r > N`.
* `TauCeti.Macdonald.algEquivOfAlgEquiv_renameEquiv_coordinate`,
  `TauCeti.Macdonald.algEquivOfAlgEquiv_renameEquiv_coefficient`,
  `TauCeti.Macdonald.algEquivOfAlgEquiv_renameEquiv_shift`: the automorphism of the fraction field
  that permutes the variables along `σ` sends `xᵢ` to `x_{σ i}`, and carries the coefficient and
  the shift of `I` to those of `σ I`.
* `TauCeti.Macdonald.difference_self`: `D_N^N = t^{N(N-1)/2} τ_{all}`.

## Proof

Multiply by the Vandermonde product `V`. Each `V · coefficient t I` is a polynomial `P_I`, since
the denominators `xᵢ - xⱼ` with `i ∈ I`, `j ∉ I` divide `V` jointly, so `V · D_N^r f` is the image
of the polynomial `∑_I P_I τ_I f`. This polynomial is divisible by each difference `x_a - x_b`:
on the diagonal `x_a = x_b`, the summands with `a` and `b` on the same side of `I` vanish, since
then `x_a - x_b` divides the cofactor of `P_I`, and exchanging `a` and `b` pairs the remaining
summands with opposite values, because `V` changes sign while the coefficients and the shifts are
permuted and `f` is symmetric. So `V` divides it, and the quotient is symmetric because the sum
`∑_I coefficient t I · τ_I f` is invariant under every permutation of the variables. No
hypothesis on the characteristic or on `q` and `t` is needed.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, (3.4)–(3.5), pp. 315–317.
-/

public section

namespace TauCeti.Macdonald

open MvPolynomial Finset

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The variable `xᵢ`, viewed in the fraction field of the polynomial ring. -/
noncomputable def coordinate (i : Fin N) : FractionRing (MvPolynomial (Fin N) R) :=
  algebraMap (MvPolynomial (Fin N) R) _ (X i)

/-- Unfolding `coordinate`. -/
theorem coordinate_def (i : Fin N) :
    (coordinate i : FractionRing (MvPolynomial (Fin N) R)) =
      algebraMap (MvPolynomial (Fin N) R) _ (X i) := (rfl)

/-- The simultaneous `q`-shift `xᵢ ↦ q xᵢ` of the variables in `I`, with values in the fraction
field. -/
noncomputable def shift (q : R) (I : Finset (Fin N)) (f : MvPolynomial (Fin N) R) :
    FractionRing (MvPolynomial (Fin N) R) :=
  eval₂ (algebraMap R _)
    (fun i ↦ if i ∈ I then algebraMap R _ q * coordinate i else coordinate i) f

/-- Unfolding `shift`. -/
theorem shift_def (q : R) (I : Finset (Fin N)) (f : MvPolynomial (Fin N) R) :
    shift q I f = eval₂ (algebraMap R _)
      (fun i ↦ if i ∈ I then algebraMap R _ q * coordinate i else coordinate i) f := (rfl)

/-- A shift preserves constants. -/
@[simp]
theorem shift_C (q : R) (I : Finset (Fin N)) (a : R) :
    shift q I (C a) = algebraMap R _ a := by
  simp only [shift_def, eval₂_C]

/-- A shift scales exactly the variables indexed by `I` by `q`. -/
@[simp]
theorem shift_X (q : R) (I : Finset (Fin N)) (i : Fin N) :
    shift q I (X i) = if i ∈ I then algebraMap R _ q * coordinate i else coordinate i := by
  simp only [shift_def, eval₂_X]

/-- A shift preserves zero. -/
@[simp]
theorem shift_zero (q : R) (I : Finset (Fin N)) : shift q I 0 = 0 := by
  simp only [shift_def, eval₂_zero]

/-- A shift preserves one. -/
@[simp]
theorem shift_one (q : R) (I : Finset (Fin N)) : shift q I 1 = 1 := by
  simp only [shift_def, eval₂_one]

/-- A shift preserves addition. -/
@[simp]
theorem shift_add (q : R) (I : Finset (Fin N)) (f g : MvPolynomial (Fin N) R) :
    shift q I (f + g) = shift q I f + shift q I g := by
  simp only [shift_def, eval₂_add]

/-- A shift preserves multiplication. -/
@[simp]
theorem shift_mul (q : R) (I : Finset (Fin N)) (f g : MvPolynomial (Fin N) R) :
    shift q I (f * g) = shift q I f * shift q I g := by
  simp only [shift_def, eval₂_mul]

/-- A shift preserves powers. -/
@[simp]
theorem shift_pow (q : R) (I : Finset (Fin N)) (f : MvPolynomial (Fin N) R) (k : ℕ) :
    shift q I (f ^ k) = shift q I f ^ k := by
  simp only [shift_def, eval₂_pow]

/-- A shift preserves finite products. -/
@[simp]
theorem shift_prod {ι : Type*} (q : R) (I : Finset (Fin N)) (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) R) :
    shift q I (∏ i ∈ s, f i) = ∏ i ∈ s, shift q I (f i) := by
  simp only [shift_def, eval₂_prod]

/-- A shift preserves finite sums. -/
@[simp]
theorem shift_sum {ι : Type*} (q : R) (I : Finset (Fin N)) (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) R) :
    shift q I (∑ i ∈ s, f i) = ∑ i ∈ s, shift q I (f i) := by
  simp only [shift_def, eval₂_sum]

/-- The shift of a polynomial is the image of a polynomial: the substitution `xᵢ ↦ q xᵢ` for
`i ∈ I`. -/
theorem shift_eq_algebraMap (q : R) (I : Finset (Fin N)) (f : MvPolynomial (Fin N) R) :
    shift q I f = algebraMap (MvPolynomial (Fin N) R) _
      (aeval (fun i ↦ if i ∈ I then C q * X i else X i) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [shift_def, IsScalarTower.algebraMap_apply R (MvPolynomial (Fin N) R)]
  | add p p' hp hp' => simp only [shift_def] at hp hp' ⊢; simp [hp, hp']
  | mul_X p i hp =>
    simp only [shift_def] at hp ⊢
    simp only [eval₂_mul, eval₂_X, hp, map_mul, aeval_X]
    split_ifs <;> simp [coordinate_def, IsScalarTower.algebraMap_apply R (MvPolynomial (Fin N) R)]

/-- With the empty set of variables, the shift is the inclusion. -/
@[simp]
theorem shift_empty (q : R) (f : MvPolynomial (Fin N) R) :
    shift q ∅ f = algebraMap (MvPolynomial (Fin N) R) _ f := by
  simp only [shift_eq_algebraMap, notMem_empty, ↓reduceIte, aeval_X_left_apply]

variable [IsDomain R]

/-- The cross-subset coefficient `∏_{i ∈ I, j ∉ I} (t xᵢ - xⱼ) / (xᵢ - xⱼ)`. -/
noncomputable def coefficient (t : R) (I : Finset (Fin N)) :
    FractionRing (MvPolynomial (Fin N) R) :=
  ∏ i ∈ I, ∏ j ∈ univ \ I,
    (algebraMap R _ t * coordinate i - coordinate j) / (coordinate i - coordinate j)

/-- Unfolding `coefficient`. -/
theorem coefficient_def (t : R) (I : Finset (Fin N)) :
    (coefficient t I : FractionRing (MvPolynomial (Fin N) R)) = ∏ i ∈ I, ∏ j ∈ univ \ I,
      (algebraMap R _ t * coordinate i - coordinate j) / (coordinate i - coordinate j) := (rfl)

/-- Macdonald's `r`-th difference operator
`D_N^r f = t^{r(r-1)/2} ∑_{|I| = r} coefficient t I · shift q I f`, with values in the fraction
field. -/
noncomputable def difference (q t : R) (r : ℕ) (f : MvPolynomial (Fin N) R) :
    FractionRing (MvPolynomial (Fin N) R) :=
  algebraMap R _ (t ^ (r * (r - 1) / 2)) *
    ∑ I ∈ (univ : Finset (Fin N)).powersetCard r, coefficient t I * shift q I f

/-- Unfolding `difference`. -/
theorem difference_def (q t : R) (r : ℕ) (f : MvPolynomial (Fin N) R) :
    difference q t r f = algebraMap R _ (t ^ (r * (r - 1) / 2)) *
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r, coefficient t I * shift q I f := (rfl)

/-- Macdonald difference operators send zero to zero. -/
@[simp]
theorem difference_apply_zero (q t : R) (r : ℕ) :
    difference q t r (0 : MvPolynomial (Fin N) R) = 0 := by
  simp only [difference_def, shift_zero, mul_zero, sum_const_zero]

/-- Macdonald difference operators preserve addition. -/
@[simp]
theorem difference_add (q t : R) (r : ℕ) (f g : MvPolynomial (Fin N) R) :
    difference q t r (f + g) = difference q t r f + difference q t r g := by
  simp only [difference_def, shift_add, mul_add, sum_add_distrib]

/-- Macdonald difference operators commute with multiplication by constants. -/
@[simp]
theorem difference_C_mul (q t : R) (r : ℕ) (a : R) (f : MvPolynomial (Fin N) R) :
    difference q t r (C a * f) = algebraMap R _ a * difference q t r f := by
  simp only [difference_def, shift_mul, shift_C, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ac_rfl

/-- Macdonald difference operators preserve finite sums. -/
@[simp]
theorem difference_sum {ι : Type*} (q t : R) (r : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) R) :
    difference q t r (∑ i ∈ s, f i) = ∑ i ∈ s, difference q t r (f i) := by
  simp only [difference_def, shift_sum, mul_sum]
  rw [sum_comm]

/-- The coefficient of the empty set is one. -/
@[simp]
theorem coefficient_empty (t : R) :
    (coefficient t ∅ : FractionRing (MvPolynomial (Fin N) R)) = 1 := by
  simp [coefficient_def]

/-- The zeroth difference operator is the inclusion of polynomials. -/
@[simp]
theorem difference_zero (q t : R) (f : MvPolynomial (Fin N) R) :
    difference q t 0 f = algebraMap (MvPolynomial (Fin N) R) _ f := by
  simp [difference_def]

/-- The difference operators of order larger than the number of variables vanish. -/
@[simp]
theorem difference_of_lt (q t : R) {r : ℕ} (hr : N < r) (f : MvPolynomial (Fin N) R) :
    difference q t r f = 0 := by
  rw [difference_def, powersetCard_eq_empty.2 (by simpa using hr), sum_empty, mul_zero]

/-- The coefficient of the set of all variables is one. -/
@[simp]
theorem coefficient_univ (t : R) :
    (coefficient t univ : FractionRing (MvPolynomial (Fin N) R)) = 1 := by
  simp [coefficient_def]

/-- The top difference operator `D_N^N` is `t^{N(N-1)/2}` times the shift of all variables. -/
theorem difference_self (q t : R) (f : MvPolynomial (Fin N) R) :
    difference q t N f = algebraMap R _ (t ^ (N * (N - 1) / 2)) * shift q univ f := by
  have h : (univ : Finset (Fin N)).powersetCard N = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin N))
  rw [difference_def, h, sum_singleton, coefficient_univ, one_mul]

/-! ### Permuting the variables in the fraction field

Renaming the variables along a permutation `σ` extends to the automorphism
`IsFractionRing.algEquivOfAlgEquiv (renameEquiv R σ)` of the fraction field over `R`. -/

omit [IsDomain R] in
/-- The automorphism of the fraction field induced by renaming along `σ` sends `xᵢ` to
`x_{σ i}`. -/
@[simp]
theorem algEquivOfAlgEquiv_renameEquiv_coordinate (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    IsFractionRing.algEquivOfAlgEquiv (renameEquiv R σ)
      (coordinate i : FractionRing (MvPolynomial (Fin N) R)) =
        (coordinate (σ i) : FractionRing (MvPolynomial (Fin N) R)) := by
  rw [coordinate_def, IsFractionRing.algEquivOfAlgEquiv_algebraMap, renameEquiv_apply, rename_X,
    coordinate_def]

/-- The automorphism of the fraction field induced by renaming along `σ` sends the coefficient
of `I` to the coefficient of `σ I`. -/
@[simp]
theorem algEquivOfAlgEquiv_renameEquiv_coefficient (σ : Equiv.Perm (Fin N)) (t : R)
    (I : Finset (Fin N)) :
    (IsFractionRing.algEquivOfAlgEquiv (renameEquiv R σ) (coefficient t I) :
      FractionRing (MvPolynomial (Fin N) R)) = coefficient t (I.map σ.toEmbedding) := by
  simp only [coefficient_def, map_prod, map_div₀, map_sub, map_mul, AlgEquiv.commutes,
    algEquivOfAlgEquiv_renameEquiv_coordinate, prod_map, Equiv.coe_toEmbedding]
  exact prod_congr rfl fun i _ ↦ (prod_equiv σ (fun j ↦ by simp) fun j _ ↦ rfl)

omit [IsDomain R] in
/-- The automorphism of the fraction field induced by renaming along `σ` intertwines the shifts
of `I` and of `σ I`. -/
@[simp]
theorem algEquivOfAlgEquiv_renameEquiv_shift (σ : Equiv.Perm (Fin N)) (q : R)
    (I : Finset (Fin N)) (f : MvPolynomial (Fin N) R) :
    (IsFractionRing.algEquivOfAlgEquiv (renameEquiv R σ) (shift q I f) :
      FractionRing (MvPolynomial (Fin N) R)) = shift q (I.map σ.toEmbedding) (rename σ f) := by
  have h : (rename σ).comp (aeval fun i ↦ if i ∈ I then C q * X i else X i) =
      (aeval fun i ↦ if i ∈ I.map σ.toEmbedding then C q * X i else X i).comp
        (rename (R := R) σ) :=
    algHom_ext fun i ↦ by simp [apply_ite (rename σ)]
  rw [shift_eq_algebraMap, shift_eq_algebraMap, IsFractionRing.algEquivOfAlgEquiv_algebraMap,
    renameEquiv_apply]
  exact congrArg _ (DFunLike.congr_fun h f)

/-- For a symmetric polynomial, the sum defining the difference operator is invariant under every
permutation of the variables. -/
private theorem algEquivOfAlgEquiv_renameEquiv_sum (σ : Equiv.Perm (Fin N)) (q t : R) (r : ℕ)
    {f : MvPolynomial (Fin N) R} (hf : f.IsSymmetric) :
    IsFractionRing.algEquivOfAlgEquiv (renameEquiv R σ)
        (∑ I ∈ (univ : Finset (Fin N)).powersetCard r, coefficient t I * shift q I f) =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r, coefficient t I * shift q I f := by
  simp only [map_sum, map_mul, algEquivOfAlgEquiv_renameEquiv_coefficient,
    algEquivOfAlgEquiv_renameEquiv_shift, hf σ]
  conv_rhs => rw [← map_univ_equiv σ, powersetCard_map, sum_map]
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]

/-! ### Clearing the denominators -/

/-- The Vandermonde product times the coefficient of `I` is the image of a polynomial, which is
divisible by every difference of two variables on the same side of `I`. -/
private theorem exists_algebraMap_eq_vandermonde_mul (t : R) (I : Finset (Fin N)) :
    ∃ P : MvPolynomial (Fin N) R,
      algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) P =
        algebraMap _ _ (∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R)) *
          coefficient t I ∧
      ∀ a b, a ≠ b → (a ∈ I ↔ b ∈ I) → X a - X b ∣ P := by
  classical
  set V := ∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R)
  -- The denominators of the coefficient are the differences `xᵢ - xⱼ` with `(j, i)` in `s`.
  set s := (univ \ I) ×ˢ I
  obtain ⟨W, hW⟩ : ∏ x ∈ s, (X x.2 - X x.1) ∣ V :=
    prod_X_sub_X_dvd_of_forall_dvd V (fun x hx hx' ↦ by simp_all [s])
      fun x hx ↦ X_sub_X_dvd_vandermonde fun h ↦ by simp_all [s]
  have hV : V ≠ 0 := vandermonde_ne_zero
  have hD : ∏ x ∈ s, (X x.2 - X x.1 : MvPolynomial (Fin N) R) ≠ 0 :=
    left_ne_zero_of_mul (hW ▸ hV)
  refine ⟨(∏ i ∈ I, ∏ j ∈ univ \ I, (C t * X i - X j)) * W, ?_, fun a b hab hI ↦ ?_⟩
  · have hD' := (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin N) R)
      (FractionRing (MvPolynomial (Fin N) R)))).2 hD
    have hc : coefficient t I =
        algebraMap _ _ (∏ i ∈ I, ∏ j ∈ univ \ I, (C t * X i - X j : MvPolynomial (Fin N) R)) /
          algebraMap _ _ (∏ x ∈ s, (X x.2 - X x.1 : MvPolynomial (Fin N) R)) := by
      simp only [coefficient_def, s, prod_product_right, map_prod, map_sub, map_mul,
        ← coordinate_def, prod_div_distrib, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [hc, hW, map_mul, map_mul]
    field_simp
  -- Adding the pair `(a, b)` to `s` keeps a product of differences dividing `V`.
  have hab' : ∏ x ∈ insert (a, b) s, (X x.2 - X x.1) ∣ V := by
    refine prod_X_sub_X_dvd_of_forall_dvd V (fun x hx hx' ↦ ?_)
      fun x hx ↦ X_sub_X_dvd_vandermonde fun h ↦ ?_
    · simp only [mem_insert, mem_product, mem_sdiff, mem_univ, true_and, s, Prod.ext_iff,
        Prod.fst_swap, Prod.snd_swap] at hx hx'
      grind
    · simp only [mem_insert, mem_product, mem_sdiff, mem_univ, true_and, s, Prod.ext_iff] at hx
      grind
  rw [prod_insert (by simp [s]; tauto), hW, mul_comm _ W] at hab'
  rw [← neg_sub, neg_dvd]
  exact dvd_mul_of_dvd_right ((mul_dvd_mul_iff_right hD).1 hab') _

/-! ### The difference operators preserve symmetric polynomials -/

/-- Renaming the variables permutes polynomials clearing the denominators of the summands of
`D_N^r f`, up to the sign of the permutation, for symmetric `f`. -/
private theorem rename_eq_sign_smul {q t : R} {f : MvPolynomial (Fin N) R} (hf : f.IsSymmetric)
    {T : Finset (Fin N) → MvPolynomial (Fin N) R}
    (hT : ∀ I, algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) (T I) =
      algebraMap _ _ (∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R)) *
        (coefficient t I * shift q I f))
    (σ : Equiv.Perm (Fin N)) (I : Finset (Fin N)) :
    rename σ (T I) = Equiv.Perm.sign σ • T (I.map σ.toEmbedding) := by
  apply IsFractionRing.injective (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
  rw [← renameEquiv_apply, ← IsFractionRing.algEquivOfAlgEquiv_algebraMap
    (K := FractionRing (MvPolynomial (Fin N) R)), hT]
  simp only [map_mul, IsFractionRing.algEquivOfAlgEquiv_algebraMap, renameEquiv_apply,
    rename_vandermonde, algEquivOfAlgEquiv_renameEquiv_coefficient,
    algEquivOfAlgEquiv_renameEquiv_shift, hf σ, hT, Units.smul_def, zsmul_eq_mul, map_intCast,
    mul_assoc]

/-- The Vandermonde product divides the sum of polynomials clearing the denominators of the
summands of `D_N^r f`, for symmetric `f`. -/
private theorem vandermonde_dvd_sum {q t : R} {f : MvPolynomial (Fin N) R} (hf : f.IsSymmetric)
    {T : Finset (Fin N) → MvPolynomial (Fin N) R}
    (hT : ∀ I, algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) (T I) =
      algebraMap _ _ (∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R)) *
        (coefficient t I * shift q I f))
    (r : ℕ) :
    ∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R) ∣
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r, T I := by
  -- Each `T I` is divisible by the differences of two variables on the same side of `I`.
  have hdvd (I : Finset (Fin N)) (a b : Fin N) (hab : a ≠ b) (hI : a ∈ I ↔ b ∈ I) :
      X a - X b ∣ T I := by
    obtain ⟨P, hP, hPdvd⟩ := exists_algebraMap_eq_vandermonde_mul t I
    have : T I = P * aeval (fun i ↦ if i ∈ I then C q * X i else X i) f :=
      IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin N) R))
        (by rw [hT, map_mul, hP, shift_eq_algebraMap, mul_assoc])
    exact this ▸ dvd_mul_of_dvd_left (hPdvd a b hab hI) _
  refine vandermonde_dvd_of_forall_dvd fun i j hij ↦ X_sub_X_dvd_iff.2 ?_
  -- On the diagonal `xⱼ = xᵢ` the exchange of `i` and `j` acts trivially, and it pairs off the
  -- summands with opposite values; the summands it fixes vanish there.
  have hρ : Function.update id j i ∘ Equiv.swap i j = Function.update id j i := by
    rw [Equiv.comp_swap_eq_update]
    simp [hij.ne]
  rw [map_sum]
  refine sum_involution (fun I _ ↦ I.map (Equiv.swap i j).toEmbedding) (fun I _ ↦ ?_)
    (fun I _ h hI ↦ h (X_sub_X_dvd_iff.1 (hdvd I j i hij.ne' ?_))) (fun I hI ↦ by simpa using hI)
    fun I _ ↦ by ext; simp
  · have := rename_eq_sign_smul hf hT (Equiv.swap i j) I
    rw [Equiv.Perm.sign_swap hij.ne, Units.neg_smul, one_smul] at this
    rw [← neg_neg (T (I.map _)), ← this, map_neg, rename_rename, hρ, add_neg_cancel]
  · nth_rw 1 [← hI]
    simp [mem_map_equiv]

/-- **Macdonald's difference operators preserve symmetric polynomials**: for a symmetric
polynomial `f`, the rational function `D_N^r f` is the image of a symmetric polynomial. -/
theorem difference_preserves (q t : R) (r : ℕ) (f : MvPolynomial (Fin N) R)
    (hf : f.IsSymmetric) :
    ∃ g : MvPolynomial (Fin N) R, g.IsSymmetric ∧
      algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R)) g =
        difference q t r f := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin N) R)
    (FractionRing (MvPolynomial (Fin N) R))
  choose P hP using fun I ↦ (exists_algebraMap_eq_vandermonde_mul (N := N) t I).imp
    fun _ h ↦ h.1
  obtain ⟨g, hg⟩ := vandermonde_dvd_sum hf
    (T := fun I ↦ P I * aeval (fun i ↦ if i ∈ I then C q * X i else X i) f)
    (fun I ↦ by rw [map_mul, hP, shift_eq_algebraMap, mul_assoc]) r
  -- The quotient `g` is the sum `∑_I coefficient t I · shift q I f`.
  have hgS : algebraMap _ _ g =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r, coefficient t I * shift q I f := by
    refine mul_left_cancel₀ ((map_ne_zero_iff _ hinj).2 vandermonde_ne_zero) ?_
    rw [← map_mul, ← hg, map_sum, mul_sum]
    exact sum_congr rfl fun I _ ↦ by rw [map_mul, hP, shift_eq_algebraMap, mul_assoc]
  refine ⟨C (t ^ (r * (r - 1) / 2)) * g, (IsSymmetric.C _).mul fun σ ↦ hinj ?_, ?_⟩
  · rw [← renameEquiv_apply, ← IsFractionRing.algEquivOfAlgEquiv_algebraMap
      (K := FractionRing (MvPolynomial (Fin N) R)), hgS,
      algEquivOfAlgEquiv_renameEquiv_sum σ q t r hf]
  · rw [map_mul, hgS, difference_def, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]

end TauCeti.Macdonald
