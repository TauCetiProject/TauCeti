/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Finite-weight factorisations of power series

For a weight `m : ℤ` and a power series `F ∈ S⟦X⟧`, `PowerSeries.weightSubst m F` is the series
`F(T ^ m X)` with coefficients in the Laurent polynomials `S[T;T⁻¹]`: its coefficient of `X ^ n`
is `F_n T ^ (n m)`. A product `∏_{m ∈ M} Q_m(T ^ m X)` over a finite set `M` of distinct weights
remembers its factors:

* if every `Q_m` has constant term `1`, the product determines each `Q_m`
  (`PowerSeries.eq_of_prod_weightSubst_eq`);
* if every `Q_m` has a unit constant term and the product is a polynomial in `X`, then every
  `Q_m` is a polynomial (`PowerSeries.exists_coe_eq_of_coe_eq_prod_weightSubst`).

This is how a determinant of `G × ℤ` whose characteristic polynomials factor by weight is
separated into one factor for each weight (Scholze, *On torsion in the cohomology of locally
symmetric varieties*, Ann. of Math. 182 (2015), Lemma 5.3.10).

For uniqueness, division reduces to a product `∏_{m ∈ M} U_m(T ^ m X) ≡ 1` modulo `X ^ N`, with
`U_m(0) = 1`. If all `U_m` agree with `1` below degree `r`, where `1 ≤ r < N`, the coefficient of
`X ^ r` of the product is `∑_m U_{m,r} T ^ (r m)`; the exponents `r m` are distinct, so every
`U_{m,r}` vanishes.

For polynomiality, shifting the weights by the least weight `m₀` makes it `0`. In the product
`G = ∏_{m > m₀} Q_m(T ^ (m - m₀) X)` of the remaining factors, the coefficient of `X ^ a T ^ e`
vanishes for `e < a` (`PowerSeries.coeff_coeff_prod_weightSubst_eq_zero_of_lt_mul`). The
`T ^ e`-part of the whole product is the `T ^ e`-part of `G` times `Q_{m₀}`, which is a unit of
`S⟦X⟧`, so the `T ^ e`-parts of `G` vanish beyond the `T`-degree of the product; hence `G` is a
polynomial in `X`, and so is `Q_{m₀}`, read off from the `T ^ 0`-part. Induction on `M` finishes.

No domain or characteristic hypothesis is needed. Finite weight support is essential, and the
weights must be distinct: a repeated weight merges two factors.

## Main definitions

* `PowerSeries.weightSubst m`: the ring homomorphism `F ↦ F(T ^ m X)` from `S⟦X⟧` to
  `S[T;T⁻¹]⟦X⟧`.

## Main results

* `PowerSeries.mk_coeff_coeff_mul_map_C`: the `T ^ e`-part of a series with Laurent coefficients
  is multiplicative against series with constant coefficients.
* `PowerSeries.exists_coeff_coeff_eq_zero_of_lt`: a polynomial in `X` with Laurent coefficients
  has bounded `T`-degree.
* `PowerSeries.coeff_weightSubst`: the coefficient of `X ^ n` of `F(T ^ m X)` is `F_n T ^ (n m)`.
* `PowerSeries.weightSubst_add`, `PowerSeries.prod_weightSubst_add`: substituting `T ^ k X` into
  `F(T ^ m X)` gives `F(T ^ (m + k) X)`, also for finite products.
* `PowerSeries.weightSubst_coe`: on a polynomial `p`, the substitution is the polynomial
  `p(T ^ m X)`. `PowerSeries.weightSubst_coe_map_comp` is the case of a polynomial `p(z X ^ a)`,
  read off from `p(T ^ (a m) X)`.
* `PowerSeries.map_weightSubst`: the substitution is natural in the coefficient ring.
* `PowerSeries.coeff_coeff_prod_weightSubst_eq_zero_of_lt_mul`: in a product of substitutions of
  weights at least `c`, the coefficient of `X ^ a T ^ e` vanishes for `e < a c`.
* `PowerSeries.X_pow_dvd_sub_of_X_pow_dvd_prod_weightSubst_sub`,
  `PowerSeries.eq_of_prod_weightSubst_eq`: uniqueness of finite-weight factorisations, modulo
  `X ^ N` and exactly.
* `PowerSeries.exists_eq_prod_weightSubst_of_forall_X_pow_dvd`: a series which has a finite-weight
  factorisation to every finite order has one.
* `PowerSeries.exists_coe_eq_of_coe_eq_prod_weightSubst`: polynomiality of the factors of a
  finite-weight factorisation of a polynomial.
-/

public section

namespace PowerSeries

open Finset LaurentPolynomial

section CommSemiring

variable {S : Type*} [CommSemiring S]

/-- The `T ^ e`-part `∑_a [X ^ a T ^ e] G · X ^ a` of a series `G` with Laurent coefficients is
multiplicative against series with constant Laurent coefficients. -/
theorem mk_coeff_coeff_mul_map_C (G : (LaurentPolynomial S)⟦X⟧) (P : S⟦X⟧) (e : ℤ) :
    mk (fun a ↦ (coeff a (G * map LaurentPolynomial.C P)).coeff e) =
      mk (fun a ↦ (coeff a G).coeff e) * P := by
  ext a
  simp only [coeff_mk, coeff_mul, coeff_map, AddMonoidAlgebra.coeff_sum, sum_apply,
    ← single_eq_C, AddMonoidAlgebra.coeff_mul_single_zero]

/-- A polynomial in `X` with Laurent coefficients has bounded `T`-degree. -/
theorem exists_coeff_coeff_eq_zero_of_lt {H : (LaurentPolynomial S)⟦X⟧} {N : ℕ}
    (hN : ∀ a, N ≤ a → coeff a H = 0) : ∃ E : ℤ, ∀ a e, E < e → (coeff a H).coeff e = 0 := by
  classical
  obtain ⟨E, hE⟩ := ((range N).biUnion fun a ↦ (coeff a H).coeff.support).bddAbove
  refine ⟨E, fun a e he ↦ ?_⟩
  rcases lt_or_ge a N with ha | ha
  · by_contra hne
    exact he.not_ge (hE (mem_coe.2 (mem_biUnion.2
      ⟨a, mem_range.2 ha, Finsupp.mem_support_iff.2 hne⟩)))
  · simp [hN a ha]

/-- The substitution `F ↦ F(T ^ m X)` of weight `m`: the coefficients of `F` are viewed as constant
Laurent polynomials and the variable `X` is replaced by `T ^ m X`. -/
noncomputable def weightSubst (m : ℤ) : S⟦X⟧ →+* (LaurentPolynomial S)⟦X⟧ :=
  (rescale (T m)).comp (map LaurentPolynomial.C)

theorem weightSubst_apply (m : ℤ) (F : S⟦X⟧) :
    weightSubst m F = rescale (T m) (map LaurentPolynomial.C F) :=
  (rfl)

/-- The coefficient of `X ^ n` of `F(T ^ m X)` is `F_n T ^ (n m)`. -/
@[simp]
theorem coeff_weightSubst (m : ℤ) (F : S⟦X⟧) (n : ℕ) :
    coeff n (weightSubst m F) = LaurentPolynomial.C (coeff n F) * T (n * m) := by
  rw [weightSubst_apply, coeff_rescale, coeff_map, T_pow, mul_comm]

@[simp]
theorem constantCoeff_weightSubst (m : ℤ) (F : S⟦X⟧) :
    constantCoeff (weightSubst m F) = LaurentPolynomial.C (constantCoeff F) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_weightSubst, Nat.cast_zero, zero_mul, T_zero,
    mul_one, coeff_zero_eq_constantCoeff_apply]

/-- The substitution of weight `0` only views the coefficients as constant Laurent polynomials. -/
@[simp]
theorem weightSubst_zero (F : S⟦X⟧) : weightSubst 0 F = map LaurentPolynomial.C F := by
  simp [weightSubst_apply, T_zero]

/-- Substituting `T ^ k X` for `X` in `F(T ^ m X)` gives `F(T ^ (m + k) X)`. -/
theorem weightSubst_add (m k : ℤ) (F : S⟦X⟧) :
    weightSubst (m + k) F = rescale (T k) (weightSubst m F) := by
  rw [weightSubst_apply, weightSubst_apply, rescale_rescale, T_add]

/-- Substituting `T ^ k X` for `X` in `∏_i Q_i(T ^ (w i) X)` gives `∏_i Q_i(T ^ (w i + k) X)`. -/
theorem prod_weightSubst_add {ι : Type*} (s : Finset ι) (w : ι → ℤ) (k : ℤ) (Q : ι → S⟦X⟧) :
    ∏ i ∈ s, weightSubst (w i + k) (Q i) = rescale (T k) (∏ i ∈ s, weightSubst (w i) (Q i)) := by
  rw [map_prod]
  exact prod_congr rfl fun i _ ↦ weightSubst_add (w i) k (Q i)

/-- The substitution of weight `m` is natural in the coefficient ring: mapping the Laurent
coefficients of `F(T ^ m X)` along `f : S →+* S'` gives `(map f F)(T ^ m X)`. -/
@[simp]
theorem map_weightSubst {S' : Type*} [CommSemiring S'] (f : S →+* S') (m : ℤ) (F : S⟦X⟧) :
    map (AddMonoidAlgebra.mapRingHom ℤ f) (weightSubst m F) = weightSubst m (map f F) := by
  ext n
  simp only [coeff_map, coeff_weightSubst, ← single_eq_C_mul_T,
    AddMonoidAlgebra.mapRingHom_single]

/-- The substitution of weight `m` sends a polynomial `p` to the polynomial `p(T ^ m X)`. -/
theorem weightSubst_coe (m : ℤ) (p : Polynomial S) :
    weightSubst m (p : S⟦X⟧) =
      ((p.map LaurentPolynomial.C).comp (Polynomial.C (T m) * Polynomial.X) :
        Polynomial (LaurentPolynomial S)) := by
  ext n
  simp [T_pow]

open scoped AlgebraMonoidAlgebra in
/-- The substitution of weight `m` into `p(z X ^ a)`, where `z` lies in an algebra `S` over the
coefficient ring of `p`, is the value of the polynomial `p(T ^ (a m) X)` at `z X ^ a`. -/
theorem weightSubst_coe_map_comp {R : Type*} [CommSemiring R] [Algebra R S] (m : ℤ)
    (p : Polynomial R) (z : S) (a : ℕ) :
    weightSubst m (((p.map (algebraMap R S)).comp (Polynomial.C z * Polynomial.X ^ a) :
        Polynomial S) : S⟦X⟧) =
      (Polynomial.aeval (Polynomial.C (LaurentPolynomial.C z) * Polynomial.X ^ a)
        ((p.map LaurentPolynomial.C).comp (Polynomial.C (T (a * m)) * Polynomial.X)) :
          Polynomial (LaurentPolynomial S)) := by
  rw [weightSubst_coe]
  congr 1
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, Polynomial.add_comp, map_add, hp, hq]
  | monomial n r =>
    simp [← Polynomial.C_mul_X_pow_eq_monomial, ← T_pow, AddMonoidAlgebra.algebraMap_def, mul_pow,
      mul_left_comm]

/-- **Slope bound.** In a finite product of substitutions `Q_i(T ^ (w i) X)` of weights at least
`c`, the coefficient of `X ^ a T ^ e` vanishes for `e < a c`. -/
theorem coeff_coeff_prod_weightSubst_eq_zero_of_lt_mul {ι : Type*} (s : Finset ι) {w : ι → ℤ}
    {c : ℤ} (hw : ∀ i ∈ s, c ≤ w i) (Q : ι → S⟦X⟧) {a : ℕ} {e : ℤ} (he : e < a * c) :
    (coeff a (∏ i ∈ s, weightSubst (w i) (Q i))).coeff e = 0 := by
  classical
  suffices h : ∀ a, ∀ e ∈ (coeff a (∏ i ∈ s, weightSubst (w i) (Q i))).coeff.support,
      (a : ℤ) * c ≤ e by
    by_contra hne
    exact he.not_ge (h a e (Finsupp.mem_support_iff.2 hne))
  refine prod_induction _
    (fun G : (LaurentPolynomial S)⟦X⟧ ↦ ∀ a, ∀ e ∈ (coeff a G).coeff.support, (a : ℤ) * c ≤ e)
    (fun G H hG hH a e he ↦ ?_) (fun a e he ↦ ?_) fun i hi a e he ↦ ?_
  · rw [coeff_mul, AddMonoidAlgebra.coeff_sum] at he
    obtain ⟨⟨i, j⟩, hij, he⟩ := mem_biUnion.1 (Finsupp.support_finsetSum he)
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ :=
      mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ he)
    have h₁ := hG i e₁ he₁
    have h₂ := hH j e₂ he₂
    rw [mem_antidiagonal] at hij
    subst hij
    push_cast
    linarith
  · rw [coeff_one] at he
    split_ifs at he with ha
    · subst ha
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at he
      simp [mem_singleton.1 (Finsupp.support_single_subset he)]
    · simp at he
  · rw [coeff_weightSubst, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single] at he
    rw [mem_singleton.1 (Finsupp.support_single_subset he)]
    exact mul_le_mul_of_nonneg_left (hw i hi) (by positivity)

end CommSemiring

section CommRing

variable {S : Type*} [CommRing S]

/-- **Uniqueness of finite-weight factorisations to finite order, normalised form.** If a finite
product of substitutions `U_m(T ^ m X)` of distinct weights, with `U_m(0) = 1`, is congruent to
`1` modulo `X ^ N`, then so is every `U_m`. -/
theorem X_pow_dvd_sub_one_of_X_pow_dvd_prod_weightSubst_sub_one {M : Finset ℤ} {U : ℤ → S⟦X⟧}
    {N : ℕ} (hU : ∀ m ∈ M, constantCoeff (U m) = 1)
    (h : X ^ N ∣ ∏ m ∈ M, weightSubst m (U m) - 1) : ∀ m ∈ M, X ^ N ∣ U m - 1 := by
  suffices key : ∀ r < N, ∀ m ∈ M, coeff r (U m) = coeff r 1 from
    fun m hm ↦ X_pow_dvd_iff.2 fun r hr ↦ by rw [map_sub, key r hr m hm, sub_self]
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hrN
  rcases eq_or_ne r 0 with rfl | hr
  · intro m hm
    simp [hU m hm]
  -- Every factor is congruent to `1` modulo `X ^ r`, so the coefficient of `X ^ r` of the product,
  -- which is `0`, is `∑_m U_{m,r} T ^ (r m)`.
  have hdvd : ∀ m ∈ M, X ^ r ∣ weightSubst m (U m) - 1 := fun m hm ↦ by
    refine X_pow_dvd_iff.2 fun k hk ↦ ?_
    rw [← map_one (weightSubst m), ← map_sub, coeff_weightSubst, map_sub,
      ih k hk (hk.trans hrN) m hm, sub_self, map_zero, zero_mul]
  have hsum := coeff_prod_of_X_pow_dvd_sub_one hr hdvd
  have hzero := X_pow_dvd_iff.1 h r hrN
  rw [map_sub, sub_eq_zero] at hzero
  simp only [hzero, coeff_one, hr, ↓reduceIte] at hsum
  -- The exponents `r m` are distinct, so the coefficient of `T ^ (r m)` is `U_{m,r}`.
  intro m hm
  have hr' : (r : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hr
  have hm' := congrArg (fun f : LaurentPolynomial S ↦ f.coeff (r * m)) hsum
  simp only [coeff_weightSubst, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_zero,
    AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, FunLike.coe_zero, Pi.zero_apply,
    sum_apply, Finsupp.single_apply, mul_right_inj' hr', sum_ite_eq, hm,
    ↓reduceIte] at hm'
  simp [← hm', coeff_one, hr]

/-- **Uniqueness of finite-weight factorisations to finite order.** Over any commutative ring, the
factors `Q_m`, with constant term `1`, of a finite product `∏_{m ∈ M} Q_m(T ^ m X)` of
substitutions of distinct weights are determined modulo `X ^ N` by the product modulo `X ^ N`. -/
theorem X_pow_dvd_sub_of_X_pow_dvd_prod_weightSubst_sub {M : Finset ℤ} {Q Q' : ℤ → S⟦X⟧} {N : ℕ}
    (hQ : ∀ m ∈ M, constantCoeff (Q m) = 1) (hQ' : ∀ m ∈ M, constantCoeff (Q' m) = 1)
    (h : X ^ N ∣ ∏ m ∈ M, weightSubst m (Q m) - ∏ m ∈ M, weightSubst m (Q' m)) :
    ∀ m ∈ M, X ^ N ∣ Q m - Q' m := by
  have hinv (m : ℤ) (hm : m ∈ M) : Q' m * invOfUnit (Q' m) 1 = 1 :=
    mul_invOfUnit _ _ (by simp [hQ' m hm])
  have hprod : ∏ m ∈ M, weightSubst m (Q m * invOfUnit (Q' m) 1) - 1 =
      (∏ m ∈ M, weightSubst m (Q m) - ∏ m ∈ M, weightSubst m (Q' m)) *
        ∏ m ∈ M, weightSubst m (invOfUnit (Q' m) 1) := by
    rw [sub_mul, ← prod_mul_distrib, ← prod_mul_distrib,
      prod_eq_one (s := M) (f := fun m ↦ weightSubst m (Q' m) * _) fun m hm ↦ by
        rw [← map_mul, hinv m hm, map_one]]
    simp_rw [map_mul]
  have h1 := X_pow_dvd_sub_one_of_X_pow_dvd_prod_weightSubst_sub_one
    (fun m hm ↦ by simp [hQ m hm]) (hprod ▸ h.mul_right _)
  intro m hm
  have : Q m - Q' m = (Q m * invOfUnit (Q' m) 1 - 1) * Q' m := by
    linear_combination -Q m * hinv m hm
  exact this ▸ (h1 m hm).mul_right _

/-- **Uniqueness of finite-weight factorisations** (Scholze, Lemma 5.3.10). Over any commutative
ring, the factors `Q_m`, with constant term `1`, of a finite product `∏_{m ∈ M} Q_m(T ^ m X)` of
substitutions of distinct weights are determined by the product. -/
theorem eq_of_prod_weightSubst_eq {M : Finset ℤ} {Q Q' : ℤ → S⟦X⟧}
    (hQ : ∀ m ∈ M, constantCoeff (Q m) = 1) (hQ' : ∀ m ∈ M, constantCoeff (Q' m) = 1)
    (h : ∏ m ∈ M, weightSubst m (Q m) = ∏ m ∈ M, weightSubst m (Q' m)) :
    ∀ m ∈ M, Q m = Q' m := fun m hm ↦ eq_of_forall_X_pow_dvd_sub fun _ ↦
  X_pow_dvd_sub_of_X_pow_dvd_prod_weightSubst_sub hQ hQ' (by simp [h]) m hm

/-- **Finite-weight factorisations are closed in the `X`-adic topology.** If a series with Laurent
coefficients agrees to every finite order with a product `∏_{m ∈ M} Q_m(T ^ m X)` of substitutions
of distinct weights whose factors have constant term `1`, then it is such a product. -/
theorem exists_eq_prod_weightSubst_of_forall_X_pow_dvd {M : Finset ℤ}
    {H : (LaurentPolynomial S)⟦X⟧}
    (h : ∀ r, ∃ Q : ℤ → S⟦X⟧, (∀ m ∈ M, constantCoeff (Q m) = 1) ∧
      X ^ r ∣ H - ∏ m ∈ M, weightSubst m (Q m)) :
    ∃ Q : ℤ → S⟦X⟧, (∀ m ∈ M, constantCoeff (Q m) = 1) ∧
      H = ∏ m ∈ M, weightSubst m (Q m) := by
  choose Q hQ hH using h
  -- The coefficient of `X ^ r` of the limit is that of the factorisation to order `r + 1`.
  let L (m : ℤ) : S⟦X⟧ := mk fun r ↦ coeff r (Q (r + 1) m)
  have hL (r : ℕ) (m : ℤ) (hm : m ∈ M) : X ^ r ∣ Q r m - L m := by
    refine X_pow_dvd_iff.2 fun k hk ↦ ?_
    have hle : X ^ (k + 1) ∣
        ∏ m ∈ M, weightSubst m (Q r m) - ∏ m ∈ M, weightSubst m (Q (k + 1) m) := by
      rw [← sub_sub_sub_cancel_left _ _ H]
      exact (hH (k + 1)).sub ((pow_dvd_pow X hk).trans (hH r))
    simpa [L] using X_pow_dvd_iff.1
      (X_pow_dvd_sub_of_X_pow_dvd_prod_weightSubst_sub (hQ r) (hQ (k + 1)) hle m hm) k
        k.lt_succ_self
  refine ⟨L, fun m hm ↦ ?_, eq_of_forall_X_pow_dvd_sub fun r ↦ ?_⟩
  · simpa [L] using hQ 1 m hm
  have hprod : X ^ (r + 1) ∣
      ∏ m ∈ M, weightSubst m (Q (r + 1) m) - ∏ m ∈ M, weightSubst m (L m) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem, map_prod, map_prod]
    refine prod_congr rfl fun m hm ↦ ?_
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, ← map_sub]
    refine X_pow_dvd_iff.2 fun k hk ↦ ?_
    rw [coeff_weightSubst, X_pow_dvd_iff.1 (hL (r + 1) m hm) k hk, map_zero, zero_mul]
  simpa only [sub_add_sub_cancel] using (hH (r + 1)).add hprod

/-- The step of polynomiality at the least weight, shifted to `0`: if `Q₀(X) · G` is a polynomial
in `X`, where `G = ∏_i Q_i(T ^ (w i) X)` has positive weights and all constant terms are units,
then `Q₀` and `G` are polynomials in `X`. -/
private theorem exists_coeff_eq_zero_of_map_C_mul_prod_weightSubst {ι : Type*} {s : Finset ι}
    {w : ι → ℤ} (hw : ∀ i ∈ s, 1 ≤ w i) {Q : ι → S⟦X⟧}
    (hQ : ∀ i ∈ s, IsUnit (constantCoeff (Q i))) {Q₀ : S⟦X⟧} (hQ₀ : IsUnit (constantCoeff Q₀))
    {N : ℕ} (hN : ∀ a, N ≤ a →
      coeff a (map LaurentPolynomial.C Q₀ * ∏ i ∈ s, weightSubst (w i) (Q i)) = 0) :
    (∃ N, ∀ a, N ≤ a → coeff a Q₀ = 0) ∧
      ∃ N, ∀ a, N ≤ a → coeff a (∏ i ∈ s, weightSubst (w i) (Q i)) = 0 := by
  set G := ∏ i ∈ s, weightSubst (w i) (Q i)
  have hφ (e : ℤ) : mk (fun a ↦ (coeff a (map LaurentPolynomial.C Q₀ * G)).coeff e) =
      mk (fun a ↦ (coeff a G).coeff e) * Q₀ := by
    rw [mul_comm, mk_coeff_coeff_mul_map_C]
  have hslope (a : ℕ) (e : ℤ) (he : e < a) : (coeff a G).coeff e = 0 := by
    simpa using coeff_coeff_prod_weightSubst_eq_zero_of_lt_mul s hw Q (a := a) (e := e)
      (by simpa using he)
  obtain ⟨E, hE⟩ := exists_coeff_coeff_eq_zero_of_lt hN
  refine ⟨?_, E.toNat + 1, fun a ha ↦ LaurentPolynomial.ext fun e ↦ ?_⟩
  · -- The `T ^ 0`-part of `G` is its constant term `∏_i Q_i(0)`, a unit.
    have hu : IsUnit (∏ i ∈ s, constantCoeff (Q i)) :=
      prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one hQ
    have h0 : mk (fun a ↦ (coeff a G).coeff 0) = C (∏ i ∈ s, constantCoeff (Q i)) := by
      ext a
      rcases eq_or_ne a 0 with rfl | ha
      · rw [coeff_mk, coeff_zero_eq_constantCoeff_apply, map_prod]
        simp_rw [constantCoeff_weightSubst, ← map_prod, ← single_eq_C,
          AddMonoidAlgebra.coeff_single]
        simp
      · rw [coeff_mk, hslope a 0 (by omega), coeff_C]
        simp only [ha, ↓reduceIte]
    refine ⟨N, fun a ha ↦ ?_⟩
    have h1 := congrArg (coeff a) (hφ 0)
    rw [h0, coeff_mk, hN a ha, coeff_C_mul] at h1
    exact hu.mul_right_eq_zero.1 (by simpa using h1.symm)
  · rcases lt_or_ge E e with he | he
    · -- Beyond the `T`-degree of the product, the `T ^ e`-part of `G` vanishes.
      have h0 : mk (fun a ↦ (coeff a G).coeff e) * Q₀ = 0 := by
        rw [← hφ]
        ext a
        simp [hE a e he]
      have := congrArg (coeff a)
        ((IsUnit.mul_left_eq_zero (isUnit_iff_constantCoeff.2 hQ₀)).1 h0)
      simpa using this
    · exact hslope a e (by omega)

/-- **Polynomiality of finite-weight factorisations** (Scholze, Lemma 5.3.10). Over any
commutative ring, if a finite product `∏_{m ∈ M} Q_m(T ^ m X)` of substitutions of distinct
weights, whose factors have unit constant terms, is a polynomial in `X` with Laurent-polynomial
coefficients, then every factor `Q_m` is a polynomial. -/
theorem exists_coe_eq_of_coe_eq_prod_weightSubst {M : Finset ℤ} {Q : ℤ → S⟦X⟧}
    (hQ : ∀ m ∈ M, IsUnit (constantCoeff (Q m))) {F : Polynomial (LaurentPolynomial S)}
    (hF : (F : (LaurentPolynomial S)⟦X⟧) = ∏ m ∈ M, weightSubst m (Q m)) :
    ∀ m ∈ M, ∃ q : Polynomial S, (q : S⟦X⟧) = Q m := by
  simp_rw [exists_coe_eq_iff]
  replace hF := exists_coe_eq_iff.1 ⟨F, hF⟩
  induction M using Finset.induction_on_min with
  | empty => simp
  | insert a s has ih =>
  have ha : a ∉ s := fun h ↦ (has a h).false
  have hQs : ∀ m ∈ s, IsUnit (constantCoeff (Q m)) := fun m hm ↦ hQ m (mem_insert_of_mem hm)
  rw [prod_insert ha] at hF
  obtain ⟨N, hN⟩ := hF
  -- Shift all weights by `-a`, so that the least weight becomes `0`.
  have hCa : map LaurentPolynomial.C (Q a) = rescale (T (-a)) (weightSubst a (Q a)) := by
    rw [← weightSubst_add, add_neg_cancel, weightSubst_zero]
  have hN' (n : ℕ) (hn : N ≤ n) : coeff n (map LaurentPolynomial.C (Q a) *
      ∏ m ∈ s, weightSubst (m + -a) (Q m)) = 0 := by
    rw [hCa, prod_weightSubst_add s (fun m ↦ m), ← map_mul, coeff_rescale, hN n hn, mul_zero]
  obtain ⟨hQa, N₁, hN₁⟩ := exists_coeff_eq_zero_of_map_C_mul_prod_weightSubst
    (fun m hm ↦ by linarith [has m hm]) hQs (hQ a (mem_insert_self a s)) hN'
  -- Shifting back by `a`, the product of the remaining factors is a polynomial in `X`.
  have hs := ih hQs ⟨N₁, fun n hn ↦ by
    simpa only [neg_add_cancel_right, coeff_rescale, hN₁ n hn, mul_zero] using
      congrArg (coeff n) (prod_weightSubst_add s (· + -a) a Q)⟩
  intro m hm
  rcases mem_insert.1 hm with rfl | hm
  exacts [hQa, hs m hm]

end CommRing

end PowerSeries
