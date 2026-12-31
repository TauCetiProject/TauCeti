/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
-- `IsPrimitiveRoot.sum_zpow_pow_eq`, the orthogonality of the characters of `ℤ ⧸ n`.
import TauCeti.RingTheory.RootsOfUnity.Orthogonality
import TauCeti.Algebra.Order.Antidiag.Finsupp.Equiv
import TauCeti.RingTheory.MvPolynomial.Initial.Weight
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Data.Finsupp.Weight
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Scaling the variables of a homogeneous polynomial

Evaluating a homogeneous polynomial of degree `n` after multiplying every variable by `a`
multiplies its value by `a ^ n`. This permits normalizing linear substitutions without
expanding the polynomial.

The results live in `MvPolynomial.IsHomogeneous`, so a homogeneity proof supports dot
notation such as `hp.eval₂_const_mul` and `hp.aeval_smul_of_algebra`, the latter for a scalar
algebra that may differ from the coefficient algebra; Mathlib supplies `hp.aeval_smul` and
`hp.eval_smul` themselves. For `a = -1` this gives `hp.eval_neg`, and `hp.eval_neg_of_even` in
even degree; without zero divisors, `hp.eval_smul_ne_zero_iff` records that scaling the point by a
nonzero scalar does not change whether the value vanishes. In the same way
`hp.coeff_single_eq_eval` reads the coefficient of `X_j ^ n` off the value at the `j`-th basis
vector, `hp.eval_single_one_pderiv` expresses the value of `∂ₐ p` there as the coefficient of
`X_j ^ n X_a` times the exponent of `X_a` in that monomial (so it equals the coefficient for
`a ≠ j`), `hp.aeval_eq_sum_finsuppAntidiag` expands a value as a sum over the exponent
vectors of degree `n`, `hp.constantCoeff_eq_zero` records that the constant coefficient vanishes in
positive degree, `hp.natDegree_aeval_le` bounds by `n` the degree of a substitution of
polynomials of degree at most one (for a binary form, `hp.natDegree_aeval_X_one_le` specializes
this to the dehomogenization `F(X, 1)`), `hp.homogeneousComponent_mul_right` records that
multiplying on the right by a homogeneous polynomial of degree `d` shifts homogeneous components
by `d`, and `hp.not_dvd_X` records that without zero divisors a homogeneous polynomial of degree at
least two divides no variable. Without zero divisors, the factors of a homogeneous product are
homogeneous when the other factor is nonzero (`hp.of_mul_left`, `hp.of_mul_right`), of degrees
adding up to that of a nonzero product (`hp.exists_add_eq_of_mul`), and mapping
coefficients along an additive monoid homomorphism preserves homogeneity
(`hp.addMonoidAlgebra_map`).
`TauCeti.eval_coe_homogeneousSubmodule_eq_sum` restates the expansion of values for `eval` on
elements of `homogeneousSubmodule`, and `MvPolynomial.exists_aeval_eq_mulVec` writes the values of a
finite family of forms of the same degree as a matrix over the coefficient ring applied to values of
monomials of that degree.

At the tuple `(C (g i) * X)` of a polynomial ring over an algebra, a form of degree `n` takes the
value `C (p(g)) * X ^ n` (`hp.aeval_C_mul_X`). If `θ t z = s * q t` for a family of functions
`θ` and every variable `t`, a form of degree `n` has `aeval θ p z = s ^ n * p (q)`
(`hp.aeval_apply_eq_pow_mul`).

The file also records `MvPolynomial.isHomogeneous_coeff_prod_X_sub_C`: the coefficients of a
product of linear factors `X - C Ψ` with homogeneous `Ψ` of degree `m` are homogeneous, and
`TauCeti.sum_smul_X_pow_mem_homogeneousSubmodule`: the `n`-th power of a linear form is
homogeneous of degree `n`, and `TauCeti.map_homogeneousSubmodule_aeval_eq_span_range_pow`
(adapted from `New.ThetaTori.map_homogeneousSubmodule_eq_formSpan` in
`src/Lib/Shimura/ThetaNormality/NormalGeneration.lean` of `lsernau/grh-lean`, commit `72fead1`,
Apache 2.0, Copyright 2026 Anthropic, PBC): the image of degree-`m` homogeneous polynomials under
`MvPolynomial.aeval x` is `Submodule.span k (Set.range x) ^ m`. Conversely,
`MvPolynomial.homogeneousComponent_one_eq_sum` writes the
degree-one component of a polynomial in finitely many variables as the linear form
`∑ i, c i • X i` whose coefficients `c i` are the coefficients of the variables `X i`, and
`MvPolynomial.coeff_single_add_single_homogeneousComponent_one_mul` reads the coefficient of
`X a * X b` off a product of two degree-one components. The degree-`n` component of a product is
the sum of the products of the components of complementary degrees
(`MvPolynomial.homogeneousComponent_mul`; for `n = 2`, `MvPolynomial.homogeneousComponent_two_mul`).
The top component of a nonzero polynomial is nonzero
(`MvPolynomial.homogeneousComponent_totalDegree_ne_zero`), and a polynomial of total degree at
most `m` is the sum of its components of degree at most `m`
(`MvPolynomial.sum_homogeneousComponent_of_totalDegree_le`). Over a semifield,
`MvPolynomial.eval_add_smul_eq_pow_mul_sum` expands the value on an affine line in terms of
these components and the inverse of the line parameter. The component of degree `m * deg p`
of `p ^ m` is the `m`-th power of the top component of `p`
(`MvPolynomial.homogeneousComponent_mul_totalDegree_pow`), and without zero divisors subtracting
`r p ^ m` from a nonconstant `q` lowers its degree exactly when `deg q = m * deg p` and the
leading forms cancel
(`MvPolynomial.totalDegree_sub_C_mul_pow_lt_iff`). Over a field, an ideal containing a
nonzero form of degree zero is the unit ideal (`hp.eq_top_of_mem`). With no variables every
homogeneous polynomial of positive degree is zero
(`MvPolynomial.homogeneousSubmodule_succ_eq_bot_of_isEmpty`),
and in finitely many variables a degree-`n` homogeneous polynomial has at most `card σ ^ n`
monomials (`MvPolynomial.card_support_le_pow_of_isHomogeneous`). Over a commutative ring, a
polynomial of total degree at most one is its constant term plus a homogeneous polynomial of
degree one (`MvPolynomial.isHomogeneous_sub_C_of_totalDegree_le_one`). Furthermore,
a submodule contains `homogeneousSubmodule σ R d` iff it contains every degree-`d` monomial
(`MvPolynomial.homogeneousSubmodule_le_iff`), when `μ` is the unique exponent of degree `ℓ` then
`{c • monomial μ 1}` spans `homogeneousSubmodule σ R ℓ` iff `c` is a unit
(`MvPolynomial.span_singleton_smul_monomial_eq_homogeneousSubmodule_iff`), and in one variable a
homogeneous polynomial of degree `d` is a multiple of the unique degree-`d` monomial
(`MvPolynomial.IsHomogeneous.eq_monomial_single_default`). Killing variables outside the range of
an injection preserves homogeneity (`MvPolynomial.IsHomogeneous.killCompl`), and when the
injection omits a single variable `i`, every homogeneous polynomial of degree `d + 1` splits as
`rename f (p.killCompl hf) + X i * q`
(`MvPolynomial.IsHomogeneous.exists_eq_rename_killCompl_add_X_mul`), specializing to `Fin.succ`
(`exists_eq_rename_succ_add_X_zero_mul`) and `Fin.castSucc`
(`exists_eq_rename_castSucc_add_mul_X_last`).
Finally, `MvPolynomial.eval_eq_sum_homogeneousComponent_of_eval_smul` averages over the `n`-th
roots of unity: if scaling the point by every `n`-th root of unity `ζ ^ j` scales the value by
`(ζ ^ j) ^ a`, only the homogeneous components of degree congruent to `a` modulo `n` contribute.

For an ideal `I` generated by a family `a`, `Ideal.mem_mul_span_pow_iff_exists_isHomogeneous`
describes `K * Iᵛ` as the values at `a` of the homogeneous polynomials of degree `ν` with
coefficients in `K`. If `a` is quasi-regular, `Ideal.mem_span_pow_of_mul_mem_span_pow` lifts a
nonzerodivisor modulo `I` to a nonzerodivisor modulo every power of `I`, and `hp.eval_mem_pow`
records that a degree-`ν` form takes values in `Iᵛ` on families in `I`. A homogeneous polynomial
of positive degree splits as `G + H * X_last`, with `G` free of the last variable
(`hp.exists_eq_rename_castSucc_add_mul_X_last`). These are the polynomial descriptions of ideal
powers used for associated graded rings.

Along any surjective ring homomorphism, every homogeneous polynomial over the codomain lifts to a
homogeneous polynomial of the same degree (`hp.exists_map_eq`). Acting on a graded module by the
evaluation of a homogeneous polynomial of degree `i` at elements that shift the grading by `r`
shifts the grading by `i • r` (`hp.aeval_smul_mem`). Finally, `MvPolynomial.homogenizeWith` forms
the truncated degree-`d` homogenization `∑ m ≤ d, L ^ (d - m) * homogeneousComponent m p` with
respect to a degree-`1` form `L`, with defining equation `MvPolynomial.homogenizeWith_def`,
homogeneity `MvPolynomial.isHomogeneous_homogenizeWith`, and dehomogenization
`MvPolynomial.apply_homogenizeWith_eq_of_map_eq_one`; homogenizing a polynomial of degree at
most `D` with respect to a coordinate `v j` puts `v j ^ D` times its value at `y` in
`span (range v) ^ D` when `v = v j • y` (`TauCeti.pow_mul_aeval_mem_span_range_pow`).
-/

public section

namespace MvPolynomial.IsHomogeneous

/-- Scaling all variables by `a` scales the value of a degree-`n` homogeneous polynomial
by `a ^ n`, after any change of coefficient ring.

This is not a global `simp` lemma: the degree `n` cannot be inferred from its left-hand side. -/
theorem eval₂_const_mul {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n)
    (f : R →+* S) (g : σ → S) (a : S) :
    _root_.MvPolynomial.eval₂ f (fun i ↦ a * g i) p =
      a ^ n * _root_.MvPolynomial.eval₂ f g p := by
  classical
  simp only [_root_.MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : ∑ i ∈ d.support, d i = n := (hp.degree_eq_sum_deg_support hd).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- Scaling the variables of a homogeneous polynomial by a scalar scales its algebra
evaluation by the corresponding power of that scalar. The scalar algebra may differ
from the coefficient algebra. -/
theorem aeval_smul_of_algebra {σ R S A : Type*}
    [CommSemiring R] [CommSemiring S] [CommSemiring A] [Algebra R A] [Algebra S A]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (g : σ → A) (a : S) :
    _root_.MvPolynomial.aeval (a • g) p = a ^ n • _root_.MvPolynomial.aeval g p := by
  rw [Pi.smul_def]
  simpa only [_root_.MvPolynomial.aeval_def, Algebra.smul_def, map_pow] using
    hp.eval₂_const_mul (algebraMap R A) g (algebraMap S A a)

/-- At the tuple `(C (g i) * X)` of a polynomial ring, a homogeneous polynomial of degree `n`
takes the value `C (p(g)) * X ^ n`. -/
theorem aeval_C_mul_X {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (g : σ → A) :
    _root_.MvPolynomial.aeval (fun i ↦ Polynomial.C (g i) * Polynomial.X) p =
      Polynomial.C (_root_.MvPolynomial.aeval g p) * Polynomial.X ^ n := by
  have e : (fun i ↦ Polynomial.C (g i) * Polynomial.X) =
      (Polynomial.X : Polynomial A) • fun i ↦ Polynomial.C (g i) :=
    _root_.funext fun _ ↦ mul_comm _ _
  rw [e, hp.aeval_smul_of_algebra, smul_eq_mul, mul_comm]
  congr 1
  simpa [Polynomial.algebraMap_eq, Function.comp_def] using
    _root_.MvPolynomial.aeval_algebraMap_apply (Polynomial A) g p

/-- If `θ t z = s * q t` for every variable `t`, then a homogeneous polynomial `p` of degree `n`
has `aeval θ p z = s ^ n * p (q)`. -/
theorem aeval_apply_eq_pow_mul {σ R A V : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) {θ : σ → V → A} {z : V} {s : A}
    {q : σ → R} (hq : ∀ t, θ t z = s * algebraMap R A (q t)) :
    _root_.MvPolynomial.aeval θ p z =
      s ^ n * algebraMap R A (_root_.MvPolynomial.eval q p) := by
  have h1 := _root_.MvPolynomial.comp_aeval_apply (Pi.evalAlgHom R (fun _ : V ↦ A) z) (f := θ) p
  have h2 : (fun t ↦ θ t z) = s • fun t ↦ algebraMap R A (q t) := _root_.funext hq
  have h3 := _root_.MvPolynomial.comp_aeval_apply (Algebra.ofId R A) (f := q) p
  simp only [Pi.evalAlgHom_apply] at h1
  simp only [Algebra.ofId_apply] at h3
  rw [h1, h2, hp.aeval_smul_of_algebra, smul_eq_mul, ← h3, _root_.MvPolynomial.aeval_eq_eval]

/-- At `-x`, a homogeneous polynomial of degree `n` takes `(-1) ^ n` times its value at `x`. -/
theorem eval_neg {σ R : Type*} [CommRing R] {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (x : σ → R) :
    _root_.MvPolynomial.eval (-x) p = (-1) ^ n * _root_.MvPolynomial.eval x p := by
  simpa using hp.eval_smul (-1) x

/-- A homogeneous polynomial of even degree takes the same value at `x` and `-x`. -/
theorem eval_neg_of_even {σ R : Type*} [CommRing R] {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (hn : Even n) (x : σ → R) :
    _root_.MvPolynomial.eval (-x) p = _root_.MvPolynomial.eval x p := by
  rw [hp.eval_neg, hn.neg_one_pow, one_mul]

/-- Without zero divisors, a homogeneous polynomial vanishes at `s • x`, for a nonzero scalar `s`,
exactly when it vanishes at `x`. -/
theorem eval_smul_ne_zero_iff {σ R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) {s : R} (hs : s ≠ 0) (x : σ → R) :
    _root_.MvPolynomial.eval (s • x) p ≠ 0 ↔ _root_.MvPolynomial.eval x p ≠ 0 := by
  rw [hp.eval_smul, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ hs)]

/-- A nonzero linear form has a nonzero coefficient at some variable. -/
theorem exists_coeff_single_ne_zero {σ R : Type*} [CommSemiring R] {l : MvPolynomial σ R}
    (hl : l.IsHomogeneous 1) (hl0 : l ≠ 0) : ∃ j : σ, l.coeff (Finsupp.single j 1) ≠ 0 := by
  obtain ⟨d, hd⟩ := _root_.MvPolynomial.exists_coeff_ne_zero hl0
  have he : d.degree = 1 := by
    rw [Finsupp.degree_eq_weight_one]
    exact hl hd
  obtain ⟨j, rfl⟩ := (Finsupp.range_single_one ▸ he : d ∈ Set.range fun j ↦ Finsupp.single j 1)
  exact ⟨j, hd⟩

/-- The coefficient of `X_j ^ n` in a homogeneous polynomial of degree `n` is its value at the
`j`-th basis vector: every other monomial involves a variable other than `X_j`. -/
theorem coeff_single_eq_eval {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (j : σ) :
    p.coeff (Finsupp.single j n) = _root_.MvPolynomial.eval (Pi.single j 1) p := by
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Finset.sum_eq_single (Finsupp.single j n)]
  · simp [_root_.MvPolynomial.eval_monomial]
  · intro s hs hne
    obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ s i ≠ 0 := by
      by_contra! h
      have hs' : s = Finsupp.single j (s j) := Finsupp.ext fun i ↦ by
        by_cases hi : i = j
        · simp [hi]
        · simp [hi, h i hi]
      have hdeg := hp (_root_.MvPolynomial.mem_support_iff.mp hs)
      rw [hs'] at hdeg
      simp only [Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, smul_eq_mul,
        mul_one] at hdeg
      exact hne (hs'.trans (by rw [hdeg]))
    rw [_root_.MvPolynomial.eval_monomial, Finsupp.prod,
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
        (by rw [Pi.single_eq_of_ne hij, zero_pow hi]), mul_zero]
  · intro h
    simp [_root_.MvPolynomial.notMem_support_iff.mp h]

/-- The partial derivative `∂ₐ p` of a homogeneous polynomial `p` of degree `n + 1` at the `j`-th
basis vector is the coefficient of `X_j ^ n X_a` times the exponent `single j n a + 1` of `X_a` in
that monomial. For `a ≠ j` this is the coefficient itself; for `a = j` the factor is `n + 1`. -/
theorem eval_single_one_pderiv {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous (n + 1)) (j a : σ) :
    _root_.MvPolynomial.eval (Pi.single j 1) (_root_.MvPolynomial.pderiv a p) =
      p.coeff (Finsupp.single j n + Finsupp.single a 1) * (Finsupp.single j n a + 1) := by
  have h := (hp.pderiv (i := a)).coeff_single_eq_eval j
  rw [Nat.add_sub_cancel] at h
  rw [← h, _root_.MvPolynomial.coeff_pderiv]

/-- A homogeneous polynomial of positive degree has zero constant coefficient. -/
theorem constantCoeff_eq_zero {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (hn : n ≠ 0) :
    _root_.MvPolynomial.constantCoeff p = 0 := by
  rw [_root_.MvPolynomial.constantCoeff_eq]
  exact hp.coeff_eq_zero (by simpa using hn.symm)

/-- Substituting polynomials of degree at most one for the variables of a homogeneous
polynomial of degree `n` gives a polynomial of degree at most `n`. For instance, the
dehomogenization `F(X, 1)` of a binary form `F` of degree `n` has degree at most `n`. -/
theorem natDegree_aeval_le {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) {v : σ → Polynomial R}
    (hv : ∀ i, (v i).natDegree ≤ 1) : (_root_.MvPolynomial.aeval v p).natDegree ≤ n := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  rw [aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans <| (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [← hp (mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_le_sum fun i _ ↦ (Polynomial.natDegree_pow_le).trans ?_
  simpa using Nat.mul_le_mul_left (s i) (hv i)

/-- The dehomogenization `F(X, 1)` of a binary form `F` of degree `m` has degree at most `m`. -/
theorem natDegree_aeval_X_one_le {R : Type*} [CommSemiring R]
    {F : MvPolynomial (Fin 2) R} {m : ℕ} (hF : F.IsHomogeneous m) :
    (_root_.MvPolynomial.aeval ![Polynomial.X, 1] F : Polynomial R).natDegree ≤ m :=
  hF.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp [Polynomial.natDegree_X_le]

attribute [local instance] gradedAlgebra in
/-- Multiplying by a polynomial homogeneous of degree `d` shifts homogeneous components by `d`:
the degree-`n` component of `a * t` is `homogeneousComponent (n - d) a * t` when `d ≤ n`, and
vanishes otherwise. -/
theorem homogeneousComponent_mul_right {σ R : Type*} [CommSemiring R]
    {t : MvPolynomial σ R} {d : ℕ} (ht : t.IsHomogeneous d) (a : MvPolynomial σ R) (n : ℕ) :
    homogeneousComponent n (a * t) =
      if d ≤ n then homogeneousComponent (n - d) a * t else 0 := by
  have key (φ : MvPolynomial σ R) (i : ℕ) :
      (DirectSum.decompose (homogeneousSubmodule σ R) φ i : MvPolynomial σ R) =
        homogeneousComponent i φ :=
    decomposition.decompose'_apply φ i
  simpa only [key] using DirectSum.coe_decompose_mul_of_right_mem (homogeneousSubmodule σ R) n
    (a := a) ((mem_homogeneousSubmodule d t).mpr ht)

/-- The value of a homogeneous polynomial of degree `n` in finitely many variables is the sum, over
the exponent vectors `l` of total degree `n`, of its coefficient at `l` times the corresponding
monomial in the values: no monomial of any other degree occurs. -/
theorem aeval_eq_sum_finsuppAntidiag {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] [CommSemiring S] [Algebra R S] {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (f : σ → S) :
    _root_.MvPolynomial.aeval f p = ∑ l ∈ Finset.univ.finsuppAntidiag n,
      algebraMap R S (p.coeff l) * ∏ i, f i ^ l i := by
  rw [_root_.MvPolynomial.aeval_def, _root_.MvPolynomial.eval₂_eq']
  refine Finset.sum_subset (fun l hl => Finset.mem_finsuppAntidiag.mpr
    ⟨?_, Finset.subset_univ _⟩) fun l _ hl => ?_
  · rw [← Finsupp.degree_eq_sum]
    exact (hp.degree_eq_sum_deg_support hl).symm
  · rw [notMem_support_iff.mp hl, map_zero, zero_mul]

/-- Without zero divisors, a homogeneous polynomial of degree at least two divides none of the
variables. -/
theorem not_dvd_X {σ R : Type*} [CommSemiring R] [NoZeroDivisors R] [Nontrivial R]
    {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (hn : 2 ≤ n) (i : σ) : ¬ p ∣ _root_.MvPolynomial.X i := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at hq
  have := congrArg _root_.MvPolynomial.totalDegree hq
  rw [_root_.MvPolynomial.totalDegree_X, _root_.MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0,
    hp.totalDegree hp0] at this
  omega

/-- Without zero divisors, the left factor of a homogeneous product with nonzero right factor is
homogeneous, of degree its total degree. -/
theorem of_mul_left {σ R : Type*} [CommSemiring R] [NoZeroDivisors R] {p q : MvPolynomial σ R}
    {n : ℕ} (h : (p * q).IsHomogeneous n) (hq : q ≠ 0) : p.IsHomogeneous p.totalDegree := by
  obtain rfl | hp := eq_or_ne p 0
  · exact isHomogeneous_zero _ _ _
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  have hweight (s : σ →₀ ℕ) : Finsupp.weight 1 s = s.degree := by
    rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  -- As a power series, a polynomial has order at most the degree of each of its monomials, hence
  -- at most its total degree.
  have horder {r : MvPolynomial σ R} {s : σ →₀ ℕ} (hs : s ∈ r.support) :
      (r : MvPowerSeries σ R).order ≤ s.degree :=
    MvPowerSeries.order_le (by rwa [_root_.MvPolynomial.coeff_coe, ← mem_support_iff])
  have hle {r : MvPolynomial σ R} (hr : r ≠ 0) :
      (r : MvPowerSeries σ R).order ≤ r.totalDegree := by
    obtain ⟨s, hs⟩ := support_nonempty.mpr hr
    exact (horder hs).trans (by exact_mod_cast le_totalDegree hs)
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp ((hle hp).trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp ((hle hq).trans_lt (ENat.natCast_lt_top _)).ne
  -- The product is homogeneous of degree `n`, so `n` is its order.
  have hn : ((p * q : MvPolynomial σ R) : MvPowerSeries σ R).order = n := by
    obtain ⟨s, hs⟩ := support_nonempty.mpr hpq
    have hdeg {s : σ →₀ ℕ} (hs : s ∈ (p * q).support) : s.degree = n :=
      hweight s ▸ h (mem_support_iff.mp hs)
    rw [MvPowerSeries.order_eq_nat]
    refine ⟨⟨s, by rwa [_root_.MvPolynomial.coeff_coe, ← mem_support_iff], hdeg hs⟩,
      fun s hs' ↦ ?_⟩
    rw [_root_.MvPolynomial.coeff_coe, ← notMem_support_iff]
    exact fun hs ↦ hs'.ne (hdeg hs)
  -- Orders and total degrees of the factors both add up to `n`, so the order `a` of `p` is its
  -- total degree, and every monomial of `p` has degree between the two.
  rw [_root_.MvPolynomial.coe_mul, MvPowerSeries.order_mul, ← ha, ← hb] at hn
  have hdeg := _root_.MvPolynomial.totalDegree_mul_of_isDomain hp hq
  rw [h.totalDegree hpq] at hdeg
  have hap := ha ▸ hle hp
  have hbq := hb ▸ hle hq
  norm_cast at hn hap hbq
  intro s hs
  have h₁ := ha ▸ horder (mem_support_iff.mpr hs)
  have h₂ := le_totalDegree (mem_support_iff.mpr hs)
  rw [Finsupp.sum, ← Finsupp.degree_apply] at h₂
  norm_cast at h₁
  rw [hweight]
  omega

/-- Without zero divisors, the right factor of a homogeneous product with nonzero left factor is
homogeneous, of degree its total degree. -/
theorem of_mul_right {σ R : Type*} [CommSemiring R] [NoZeroDivisors R] {p q : MvPolynomial σ R}
    {n : ℕ} (h : (p * q).IsHomogeneous n) (hp : p ≠ 0) : q.IsHomogeneous q.totalDegree :=
  of_mul_left (mul_comm p q ▸ h) hp

/-- Without zero divisors, the factors of a nonzero homogeneous product are homogeneous, and their
degrees add up to the degree of the product. -/
theorem exists_add_eq_of_mul {σ R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {p q : MvPolynomial σ R} {n : ℕ} (h : (p * q).IsHomogeneous n) (h0 : p * q ≠ 0) :
    ∃ a b, p.IsHomogeneous a ∧ q.IsHomogeneous b ∧ a + b = n :=
  have hp := h.of_mul_left (right_ne_zero_of_mul h0)
  have hq := h.of_mul_right (left_ne_zero_of_mul h0)
  ⟨_, _, hp, hq, (hp.mul hq).inj_right h h0⟩

/-- Mapping coefficients along an additive monoid homomorphism preserves homogeneity. -/
protected theorem addMonoidAlgebra_map {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (f : R →+ S) :
    MvPolynomial.IsHomogeneous (AddMonoidAlgebra.map f p) n :=
  fun d hd ↦ hp fun h0 ↦ hd (by simp [AddMonoidAlgebra.coeff_map, h0])

end MvPolynomial.IsHomogeneous

namespace TauCeti

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- A homogeneous polynomial of degree `n` in finitely many variables evaluates as the sum, over
the exponent vectors `l` of degree `n`, of its coefficient at `l` times `∏ i, v i ^ l i`. -/
theorem eval_coe_homogeneousSubmodule_eq_sum [Fintype σ] [DecidableEq σ] {n : ℕ}
    (p : homogeneousSubmodule σ R n) (v : σ → R) :
    eval v (p : MvPolynomial σ R) = ∑ l ∈ Finset.univ.finsuppAntidiag n,
      (p : MvPolynomial σ R).coeff l * ∏ i, v i ^ l i := by
  simpa using ((mem_homogeneousSubmodule n _).mp p.property).aeval_eq_sum_finsuppAntidiag v

end TauCeti

namespace MvPolynomial

variable {σ R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- A product of variables indexed by a finite type is homogeneous of degree the number of
factors. -/
theorem isHomogeneous_prod_X {ι : Type*} [Fintype ι] (c : ι → σ) :
    (∏ i, X (c i) : MvPolynomial σ R).IsHomogeneous (Fintype.card ι) := by
  simpa using IsHomogeneous.prod Finset.univ (fun i ↦ (X (c i) : MvPolynomial σ R)) (fun _ ↦ 1)
    fun i _ ↦ isHomogeneous_X R (c i)

/-- A product of `d` variables is homogeneous of degree `d`. -/
theorem isHomogeneous_prod_fin_X {d : ℕ} (c : Fin d → σ) :
    (∏ i, X (c i) : MvPolynomial σ R).IsHomogeneous d := by
  simpa using isHomogeneous_prod_X (R := R) c

/-- The values of a finite family of forms of degree `d` over `R` at a point with coordinates in an
`R`-algebra are linear, with matrix over `R`, in the values of finitely many monomials of degree
`d`. Neither the monomials nor the matrix depend on the point. -/
theorem exists_aeval_eq_mulVec {A ι : Type*} [CommSemiring A] [Algebra R A] [Finite ι] {d : ℕ}
    (F : ι → MvPolynomial σ R) (hF : ∀ j, (F j).IsHomogeneous d) :
    ∃ (S : Finset (σ →₀ ℕ)) (M : Matrix ι S R), (∀ s : S, s.val.degree = d) ∧
      ∀ x : σ → A, (fun j ↦ aeval x (F j)) =
        (M.map (algebraMap R A)).mulVec fun s : S ↦ s.val.prod fun i n ↦ x i ^ n := by
  classical
  have := Fintype.ofFinite ι
  let S : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun j ↦ (F j).support
  refine ⟨S, Matrix.of fun j s ↦ (F j).coeff s.val, fun ⟨s, hs⟩ ↦ ?_, fun x ↦ funext fun j ↦ ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hs
    by_contra h
    exact mem_support_iff.mp hj ((hF j).coeff_eq_zero h)
  · calc aeval x (F j)
        = ∑ s ∈ (F j).support, algebraMap R A ((F j).coeff s) * s.prod fun i n ↦ x i ^ n := by
          rw [aeval_def, eval₂_eq]
          rfl -- `Finsupp.prod` is the product over the support
      _ = ∑ s ∈ S, algebraMap R A ((F j).coeff s) * s.prod fun i n ↦ x i ^ n :=
          Finset.sum_subset
            (Finset.subset_biUnion_of_mem (fun j ↦ (F j).support) (Finset.mem_univ j))
            fun s _ hs ↦ by rw [notMem_support_iff.mp hs, map_zero, zero_mul]
      _ = ∑ s : S, algebraMap R A ((F j).coeff s.val) * s.val.prod fun i n ↦ x i ^ n :=
          (Finset.sum_coe_sort S _).symm
      _ = _ := by simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]

/-- Changing coefficients commutes with taking a homogeneous component. -/
theorem map_homogeneousComponent {S : Type*} [CommSemiring S] (f : R →+* S)
    (n : ℕ) (p : MvPolynomial σ R) :
    (homogeneousComponent n p).map f = homogeneousComponent n (p.map f) := by
  ext e
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

/-- The homogeneous component in the total degree of a nonzero polynomial is nonzero. -/
theorem homogeneousComponent_totalDegree_ne_zero (p : MvPolynomial σ R) (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 :=
  weightInitialForm_one_weight p ▸ (weightInitialForm_eq_zero_iff (1 : σ → ℕ) p).not.mpr hp

/-- A polynomial of total degree at most `m` is the sum of its homogeneous components of degree
at most `m`. -/
theorem sum_homogeneousComponent_of_totalDegree_le {φ : MvPolynomial σ R} {m : ℕ}
    (h : φ.totalDegree ≤ m) :
    ∑ d ∈ Finset.range (m + 1), homogeneousComponent d φ = φ := by
  conv_rhs => rw [← sum_homogeneousComponent φ]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun d _ hd ↦ ?_).symm
  exact homogeneousComponent_eq_zero d φ (by simpa using hd)

/-- If the top homogeneous component of a polynomial of degree at most `n + 1` vanishes,
then its degree is at most `n`. -/
theorem totalDegree_le_of_homogeneousComponent_eq_zero {φ : MvPolynomial σ R} {n : ℕ}
    (h : φ.totalDegree ≤ n + 1) (htop : homogeneousComponent (n + 1) φ = 0) :
    φ.totalDegree ≤ n := by
  rw [← sum_homogeneousComponent_of_totalDegree_le h, Finset.sum_range_succ, htop, add_zero]
  exact totalDegree_finsetSum_le fun j hj ↦
    (homogeneousComponent_isHomogeneous j φ).totalDegree_le.trans
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

/-- The component of degree `m * deg p` of `p ^ m` is the `m`-th power of the top component of `p`,
even when it vanishes. -/
theorem homogeneousComponent_mul_totalDegree_pow (p : MvPolynomial σ R) (m : ℕ) :
    homogeneousComponent (m * p.totalDegree) (p ^ m) =
      homogeneousComponent p.totalDegree p ^ m := by
  have h := weightedHomogeneousComponent_pow_of_weight_le
    (fun _ hd ↦ le_weightedTotalDegree (1 : σ → ℕ) hd) m (p := p)
  simpa only [weightedHomogeneousComponent_one, weightedTotalDegree_one, smul_eq_mul] using h

/-- Truncated degree-`d` homogenization of `p` with respect to `L`: the sum
`∑ m ∈ Finset.range (d + 1), L ^ (d - m) * p.homogeneousComponent m`. Components of `p` of degree
strictly greater than `d` are dropped; when `p.totalDegree ≤ d` and `L` is homogeneous of degree
`1`, this is the degree-`d` homogenization of `p` with respect to `L`. -/
noncomputable def homogenizeWith (p L : MvPolynomial σ R) (d : ℕ) : MvPolynomial σ R :=
  ∑ m ∈ Finset.range (d + 1), L ^ (d - m) * p.homogeneousComponent m

/-- Defining sum formula for `MvPolynomial.homogenizeWith`. -/
theorem homogenizeWith_def (p L : MvPolynomial σ R) (d : ℕ) :
    p.homogenizeWith L d = ∑ m ∈ Finset.range (d + 1), L ^ (d - m) * p.homogeneousComponent m :=
  (rfl)

@[simp]
theorem homogenizeWith_zero (L : MvPolynomial σ R) (d : ℕ) :
    (0 : MvPolynomial σ R).homogenizeWith L d = 0 := by
  simp [homogenizeWith_def]

theorem homogenizeWith_add (p q L : MvPolynomial σ R) (d : ℕ) :
    (p + q).homogenizeWith L d = p.homogenizeWith L d + q.homogenizeWith L d := by
  simp [homogenizeWith_def, mul_add, Finset.sum_add_distrib]

theorem homogenizeWith_smul (c : R) (p L : MvPolynomial σ R) (d : ℕ) :
    (c • p).homogenizeWith L d = c • p.homogenizeWith L d := by
  simp [homogenizeWith_def, Finset.smul_sum]

/-- If `L` is homogeneous of degree `1`, then `p.homogenizeWith L d` is homogeneous of degree
`d`. -/
theorem isHomogeneous_homogenizeWith {p L : MvPolynomial σ R} {d : ℕ} (hL : L.IsHomogeneous 1) :
    (p.homogenizeWith L d).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun m hm ↦ by
    have hdeg : 1 * (d - m) + m = d := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      omega
    simpa only [hdeg] using (hL.pow (d - m)).mul (homogeneousComponent_isHomogeneous m p)

/-- If `p` is already homogeneous of degree `d`, then `p.homogenizeWith L d = p`. -/
@[simp]
theorem homogenizeWith_of_isHomogeneous {p L : MvPolynomial σ R} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    p.homogenizeWith L d = p := by
  rw [homogenizeWith_def, Finset.sum_eq_single d]
  · simp [homogeneousComponent_eq_self hp]
  · intro m _ hmd
    have hzero : homogeneousComponent m p = 0 := by
      simpa [hmd] using (homogeneousComponent_of_mem hp (m := m))
    rw [hzero, mul_zero]
  · intro hd
    exact (hd (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim

/-- When `L` is homogeneous of degree `1`, the degree-`k` homogeneous component of
`p.homogenizeWith L d` is `p.homogenizeWith L d` if `k = d` and `0` otherwise. -/
@[simp]
theorem homogeneousComponent_homogenizeWith {p L : MvPolynomial σ R} {d k : ℕ}
    (hL : L.IsHomogeneous 1) :
    homogeneousComponent k (p.homogenizeWith L d) = if k = d then p.homogenizeWith L d else 0 :=
  homogeneousComponent_of_mem (isHomogeneous_homogenizeWith hL)

/-- Any `R`-algebra map sending `L` to `1` agrees on `p.homogenizeWith L d` and `p` when
`p.totalDegree ≤ d`. -/
@[simp]
theorem apply_homogenizeWith_eq_of_map_eq_one {S : Type*} [CommSemiring S] [Algebra R S]
    {p L : MvPolynomial σ R} {d : ℕ} (φ : MvPolynomial σ R →ₐ[R] S) (hL : φ L = 1)
    (hd : p.totalDegree ≤ d) :
    φ (p.homogenizeWith L d) = φ p := by
  simp only [homogenizeWith_def, map_sum, map_mul, map_pow, hL, one_pow, one_mul]
  rw [← map_sum, sum_homogeneousComponent_of_totalDegree_le hd]

/-- The degree-one component of a polynomial in finitely many variables is the linear form whose
coefficient of `X i` is the coefficient of `X i` in the polynomial. -/
theorem homogeneousComponent_one_eq_sum [Fintype σ] (φ : MvPolynomial σ R) :
    homogeneousComponent 1 φ = ∑ i, φ.coeff (Finsupp.single i 1) • X i := by
  classical
  ext d
  simp only [coeff_homogeneousComponent, coeff_sum, AddMonoidAlgebra.coeff_smul_apply, coeff_X,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hd
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).1 <| by
      rw [Finsupp.sum, ← Finsupp.degree_apply]
      exact hd
    simp [Finsupp.single_left_inj one_ne_zero]
  · refine (Finset.sum_eq_zero fun i _ ↦ ite_eq_right ?_).symm
    rintro rfl
    simp at hd

/-- In the product of the degree-one components of `φ` and `ψ`, the coefficient of `X a * X b`
for distinct variables `a` and `b` is `φ_a ψ_b + φ_b ψ_a`, where `φ_a` is the coefficient of `X a`
in `φ`. -/
theorem coeff_single_add_single_homogeneousComponent_one_mul {a b : σ} (hab : a ≠ b)
    (φ ψ : MvPolynomial σ R) :
    (homogeneousComponent 1 φ * homogeneousComponent 1 ψ).coeff
        (Finsupp.single a 1 + Finsupp.single b 1) =
      φ.coeff (Finsupp.single a 1) * ψ.coeff (Finsupp.single b 1) +
        φ.coeff (Finsupp.single b 1) * ψ.coeff (Finsupp.single a 1) := by
  classical
  have hab' : Finsupp.single a 1 ≠ Finsupp.single b 1 :=
    (Finsupp.single_left_injective one_ne_zero).ne hab
  rw [coeff_mul, Finset.sum_eq_add (Finsupp.single a 1, Finsupp.single b 1)
    (Finsupp.single b 1, Finsupp.single a 1) (by simp [hab'])]
  · simp [coeff_homogeneousComponent]
  · rintro ⟨p, q⟩ hpq hne
    rw [Finset.mem_antidiagonal] at hpq
    simp only [coeff_homogeneousComponent]
    split_ifs with hp hq <;> try simp only [zero_mul, mul_zero]
    obtain ⟨v, rfl⟩ := (Finsupp.sum_eq_one_iff p).1 hp
    obtain ⟨w, rfl⟩ := (Finsupp.sum_eq_one_iff q).1 hq
    rw [Finsupp.single_add_single_eq_single_add_single one_ne_zero one_ne_zero] at hpq
    rcases hpq with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    · simp at hne
    · simp at hne
    · simp at h
  · simp
  · simp [add_comm]

attribute [local instance] gradedAlgebra in
/-- The homogeneous component of degree `n` of a product is the sum, over the pairs `(i, j)` with
`i + j = n`, of the products of the components of degrees `i` and `j` of the factors. -/
theorem homogeneousComponent_mul (n : ℕ) (φ ψ : MvPolynomial σ R) :
    homogeneousComponent n (φ * ψ) =
      ∑ ij ∈ Finset.antidiagonal n, homogeneousComponent ij.1 φ * homogeneousComponent ij.2 ψ := by
  have key (φ : MvPolynomial σ R) (i : ℕ) :
      (DirectSum.decompose (homogeneousSubmodule σ R) φ i : MvPolynomial σ R) =
        homogeneousComponent i φ :=
    decomposition.decompose'_apply φ i
  simp only [← key, DirectSum.decompose_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal]

/-- The degree-two component of a product: `φ₀ ψ₂ + φ₁ ψ₁ + φ₂ ψ₀`, writing `φᵢ` for the
component of degree `i` of `φ`, the constant components being the constant coefficients. -/
theorem homogeneousComponent_two_mul (φ ψ : MvPolynomial σ R) :
    homogeneousComponent 2 (φ * ψ) =
      φ.coeff 0 • homogeneousComponent 2 ψ +
        homogeneousComponent 1 φ * homogeneousComponent 1 ψ +
          ψ.coeff 0 • homogeneousComponent 2 φ := by
  rw [homogeneousComponent_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, ← C_mul', mul_comm _ (C _), add_assoc]

/-- A polynomial variable belongs to the degree-one homogeneous submodule. -/
theorem X_mem_homogeneousSubmodule (i : σ) : X i ∈ homogeneousSubmodule σ R 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i)

/-- With no variables, every homogeneous polynomial of positive degree is zero. -/
@[simp]
theorem homogeneousSubmodule_succ_eq_bot_of_isEmpty [IsEmpty σ] (n : ℕ) :
    homogeneousSubmodule σ R (n + 1) = ⊥ := by
  refine eq_bot_iff.2 fun p hp ↦ ?_
  rw [Submodule.mem_bot, eq_C_of_isEmpty p,
    ((mem_homogeneousSubmodule _ _).1 hp).coeff_eq_zero (by simp), map_zero]

/-- A homogeneous polynomial of degree `n` in finitely many variables has at most
`card σ ^ n` monomials. -/
theorem card_support_le_pow_of_isHomogeneous [Fintype σ] {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    p.support.card ≤ Fintype.card σ ^ n := by
  classical
  have hsub : p.support ⊆ (Finset.univ : Finset σ).finsuppAntidiag n := fun s hs ↦ by
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    rw [← Finsupp.sum_fintype s (fun _ c ↦ c) (fun _ ↦ rfl)]
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using
      hp (mem_support_iff.1 hs)
  exact (Finset.card_le_card hsub).trans
    (by simpa using Finset.card_finsuppAntidiag_le_pow (Finset.univ : Finset σ) n)

/-- A submodule contains `homogeneousSubmodule σ R d` if and only if it contains every monomial
`monomial α 1` of degree `d`. -/
theorem homogeneousSubmodule_le_iff {d : ℕ} {N : Submodule R (MvPolynomial σ R)} :
    homogeneousSubmodule σ R d ≤ N ↔
      ∀ α : σ →₀ ℕ, α.degree = d → monomial α (1 : R) ∈ N := by
  rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single,
    Submodule.span_le]
  exact ⟨fun h α hα ↦ h ⟨α, hα, (single_eq_monomial (R := R) α 1).symm⟩,
    fun h _ ⟨α, hα, hp⟩ ↦ hp ▸ by simpa [single_eq_monomial] using h α hα⟩

/-- If `μ` is the unique exponent vector of degree `ℓ`, then `{c • monomial μ 1}` spans
`homogeneousSubmodule σ R ℓ` if and only if `c` is a unit in `R`. -/
theorem span_singleton_smul_monomial_eq_homogeneousSubmodule_iff {ℓ : ℕ} {μ : σ →₀ ℕ}
    (hμ : μ.degree = ℓ) (huniq : ∀ γ : σ →₀ ℕ, γ.degree = ℓ → γ = μ) (c : R) :
    Submodule.span R {c • monomial μ (1 : R)} = homogeneousSubmodule σ R ℓ ↔ IsUnit c := by
  have hhom : homogeneousSubmodule σ R ℓ = Submodule.span R {monomial μ (1 : R)} :=
    le_antisymm (homogeneousSubmodule_le_iff.mpr fun γ hγ ↦
      huniq γ hγ ▸ Submodule.subset_span (Set.mem_singleton _))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ((mem_homogeneousSubmodule ℓ _).mpr (isHomogeneous_monomial 1 hμ))))
  rw [hhom]
  exact Submodule.span_singleton_smul_eq_iff_isUnit (fun a ha ↦ by
    classical
    simpa [smul_monomial] using congrArg (fun q : MvPolynomial σ R ↦ q.coeff μ) ha) c

/-- Every homogeneous polynomial of degree `0` is the constant polynomial of its constant
coefficient. -/
theorem IsHomogeneous.eq_C_constantCoeff {p : MvPolynomial σ R} (hp : p.IsHomogeneous 0) :
    p = C (constantCoeff p) := by
  rw [constantCoeff_eq, ← totalDegree_eq_zero_iff_eq_C]
  rwa [totalDegree_zero_iff_isHomogeneous]

/-- Over a field, an ideal containing a nonzero homogeneous polynomial of degree `0` is the unit
ideal. -/
theorem IsHomogeneous.eq_top_of_mem {K : Type*} [Field K] {I : Ideal (MvPolynomial σ K)}
    {p : MvPolynomial σ K} (hp : p.IsHomogeneous 0) (hp0 : p ≠ 0) (hpI : p ∈ I) : I = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ hpI
    ((isUnit_iff_totalDegree_eq_zero hp0).mpr ((totalDegree_zero_iff_isHomogeneous σ).mpr hp))

/-- In a single variable, every homogeneous polynomial of degree `d` is a scalar multiple of the
unique degree-`d` monomial `monomial (Finsupp.single default d) 1`. -/
theorem IsHomogeneous.eq_monomial_single_default [Unique σ] {d : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous d) :
    p = monomial (Finsupp.single (default : σ) d) (p.coeff (Finsupp.single default d)) :=
  hp.eq_monomial_of_unique_weight fun γ hγ ↦
    (Finsupp.unique_single_degree γ).trans (by rw [Finsupp.degree_eq_weight_one, ← Pi.one_def, hγ])

/-- Killing the variables outside the range of an injective index map `f : σ → τ` preserves
homogeneity of degree `d`. -/
theorem IsHomogeneous.killCompl {τ : Type*} {f : σ → τ} (hf : Function.Injective f) {d : ℕ}
    {p : MvPolynomial τ R} (hp : p.IsHomogeneous d) :
    (p.killCompl hf).IsHomogeneous d := fun s hs ↦ by
  have hdeg : (s.mapDomain f).degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (by rwa [coeff_killCompl] at hs)
  rwa [Finsupp.degree_mapDomain, Finsupp.degree_eq_weight_one] at hdeg

/-- For a homogeneous polynomial `p` of degree `d + e` and an exponent `μ` of degree `e`,
`p.divMonomial μ` discards terms not divisible by `monomial μ 1` and divides the remaining terms
by `monomial μ 1`, yielding a homogeneous polynomial of degree `d`. -/
theorem IsHomogeneous.divMonomial {d e : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous (d + e)) {μ : σ →₀ ℕ} (hμ : μ.degree = e) :
    (p.divMonomial μ).IsHomogeneous d := fun γ hγ ↦ by
  have hdeg : (μ + γ).degree = e + d := by
    rw [Finsupp.degree_apply,
      ← hp.degree_eq_sum_deg_support (mem_support_iff.mpr (by rwa [coeff_divMonomial] at hγ)),
      add_comm]
  rw [map_add, hμ] at hdeg
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  exact Nat.add_left_cancel hdeg

/-- Taking the monomial remainder `p.modMonomial μ` (discarding terms divisible by `monomial μ 1`)
preserves homogeneity of degree `d` for any monomial exponent `μ`. -/
theorem IsHomogeneous.modMonomial {d : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous d) (μ : σ →₀ ℕ) : (p.modMonomial μ).IsHomogeneous d := fun _ hs ↦
  hp (coeff_modMonomial_of_mem_support (mem_support_iff.mpr hs) ▸ hs)

/-- If an injective map `f : σ → τ` has image `{i}ᶜ` (omitting only the variable `i : τ`), every
homogeneous polynomial `p` of degree `d + 1` in `τ` decomposes as
`rename f (p.killCompl hf) + X i * q` for some homogeneous polynomial `q` of degree `d`. -/
theorem IsHomogeneous.exists_eq_rename_killCompl_add_X_mul {τ : Type*} {f : σ → τ}
    (hf : Function.Injective f) {i : τ} (hrange : Set.range f = {i}ᶜ) {d : ℕ}
    {p : MvPolynomial τ R} (hp : p.IsHomogeneous (d + 1)) :
    ∃ q : MvPolynomial τ R, q.IsHomogeneous d ∧ p = rename f (p.killCompl hf) + X i * q :=
  ⟨p.divMonomial (Finsupp.single i 1), hp.divMonomial (Finsupp.degree_single i 1), by
    rw [← modMonomial_single_one_eq_rename_killCompl hf hrange p,
      modMonomial_add_divMonomial_single]⟩

/-- Every homogeneous polynomial `p` of degree `d + 1` in `n + 1` variables decomposes as the lift
along `Fin.succ` of `p.killCompl (Fin.succ_injective n)` plus `X 0 * q` for a homogeneous `q` of
degree `d`. -/
theorem IsHomogeneous.exists_eq_rename_succ_add_X_zero_mul {n d : ℕ}
    {p : MvPolynomial (Fin (n + 1)) R} (hp : p.IsHomogeneous (d + 1)) :
    ∃ q : MvPolynomial (Fin (n + 1)) R, q.IsHomogeneous d ∧
      p = rename Fin.succ (p.killCompl (Fin.succ_injective n)) + X 0 * q :=
  hp.exists_eq_rename_killCompl_add_X_mul (Fin.succ_injective n) (Fin.range_succ n)

end CommSemiring

section Field

/-- If `P` has total degree at most `m`, then
`P(w + τ • u) = τ ^ m Σₖ τ⁻¹ ^ (m - k) P_k(u + τ⁻¹ • w)`
for `τ ≠ 0`, the sum running over the homogeneous components `P_k`, `k ≤ m`. -/
theorem eval_add_smul_eq_pow_mul_sum {𝕜 : Type*} [Semifield 𝕜] {P : MvPolynomial σ 𝕜} {m : ℕ}
    (hm : P.totalDegree ≤ m) (w u : σ → 𝕜) {τ : 𝕜}
    (hτ : τ ≠ 0) :
    eval (w + τ • u) P = τ ^ m *
      ∑ k ∈ Finset.range (m + 1),
        τ⁻¹ ^ (m - k) * eval (u + τ⁻¹ • w) (homogeneousComponent k P) := by
  have hpt : w + τ • u = τ • (u + τ⁻¹ • w) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hτ, one_smul, add_comm]
  conv_lhs => rw [hpt, ← sum_homogeneousComponent_of_totalDegree_le hm, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  rw [(homogeneousComponent_isHomogeneous k P).eval_smul, hj, Nat.add_sub_cancel_left, pow_add,
    mul_assoc, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero j hτ)]

/-- **Averaging over the `n`-th roots of unity.** If scaling the point `x` by every `n`-th root of
unity `ζ ^ j` scales the value of `P` by `(ζ ^ j) ^ a`, then the value of `P` at `x` is the sum of
the values of its homogeneous components of degree congruent to `a` modulo `n`. -/
theorem eval_eq_sum_homogeneousComponent_of_eval_smul {K : Type*} [Field K]
    (P : MvPolynomial σ K) {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (a : ℤ)
    (x : σ → K) (hx : ∀ j : ℕ, eval ((ζ ^ j) • x) P = (ζ ^ j) ^ a * eval x P) :
    eval x P = ∑ d ∈ (Finset.range (P.totalDegree + 1)).filter (fun d : ℕ => (n : ℤ) ∣ d - a),
      eval x (homogeneousComponent d P) := by
  have : NeZero (n : K) := hζ.neZero'
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne n)
  have hn : (n : K) ≠ 0 := NeZero.ne _
  set E : ℕ → K := fun d => eval x (homogeneousComponent d P)
  -- The value at `ζ ^ j • x`, expanded by homogeneous components.
  have hexp : ∀ j : ℕ, eval ((ζ ^ j) • x) P =
      ∑ d ∈ Finset.range (P.totalDegree + 1), (ζ ^ j) ^ (d : ℤ) * E d := fun j => by
    conv_lhs => rw [← sum_homogeneousComponent P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [(homogeneousComponent_isHomogeneous d P).eval_smul, zpow_natCast]
  -- Weighting by `(ζ ^ j) ^ (-a)` and summing over `j` keeps exactly the degrees `d ≡ a`.
  have hweight : ∀ (j : ℕ) (d : ℕ), (ζ ^ j) ^ (-a) * (ζ ^ j) ^ (d : ℤ) = (ζ ^ ((d : ℤ) - a)) ^ j :=
    fun j d => by
      rw [← zpow_add₀ (pow_ne_zero _ hζ0), neg_add_eq_sub, ← zpow_natCast, ← zpow_mul,
        ← zpow_natCast, ← zpow_mul, mul_comm]
  refine mul_left_cancel₀ hn ?_
  calc (n : K) * eval x P
      = ∑ j : Fin n, (ζ ^ (j : ℕ)) ^ (-a) * eval ((ζ ^ (j : ℕ)) • x) P := by
        simp_rw [hx, ← mul_assoc, ← zpow_add₀ (pow_ne_zero _ hζ0), neg_add_cancel, zpow_zero,
          one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ d ∈ Finset.range (P.totalDegree + 1),
          (∑ j : Fin n, (ζ ^ ((d : ℤ) - a)) ^ (j : ℕ)) * E d := by
        simp_rw [hexp, Finset.mul_sum, ← mul_assoc, hweight, Finset.sum_mul]
        exact Finset.sum_comm
    _ = (n : K) * ∑ d ∈ (Finset.range (P.totalDegree + 1)).filter
          (fun d : ℕ => (n : ℤ) ∣ d - a), E d := by
        simp_rw [hζ.sum_zpow_pow_eq, Finset.sum_filter, Finset.mul_sum, ite_mul, zero_mul,
          mul_ite, mul_zero]

end Field

section CommRing

variable [CommRing R]

/-- The coefficient of `X ^ k` in a product of linear factors `X - C Ψ`, whose constant terms `Ψ`
are all homogeneous of degree `m`, is homogeneous of degree `m * (s.card - k)`. -/
theorem isHomogeneous_coeff_prod_X_sub_C {ι : Type*} (s : Finset ι)
    (Ψ : ι → MvPolynomial σ R) {m : ℕ} (hΨ : ∀ i ∈ s, (Ψ i).IsHomogeneous m) (k : ℕ) :
    ((∏ i ∈ s, (Polynomial.X - Polynomial.C (Ψ i))).coeff k).IsHomogeneous
      (m * (s.card - k)) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · simpa using isHomogeneous_one σ R
    · exact isHomogeneous_zero σ R _
  | insert a s ha ih =>
    have hs (k : ℕ) := ih (fun i hi => hΨ i (Finset.mem_insert_of_mem hi)) k
    have ha' := hΨ a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_comm]
    rcases k with _ | j
    · rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
        Polynomial.coeff_C_zero, zero_sub, Nat.sub_zero, mul_add_one]
      have h0 := hs 0
      rw [Nat.sub_zero] at h0
      exact h0.mul ha'.neg
    · rw [Polynomial.coeff_mul_X_sub_C, Nat.add_sub_add_right]
      refine (hs j).sub ?_
      by_cases hj : j + 1 ≤ s.card
      · have hdeg : s.card - j = s.card - (j + 1) + 1 := by omega
        rw [hdeg, mul_add_one]
        exact (hs (j + 1)).mul ha'
      · have hle : (∏ i ∈ s, (Polynomial.X - Polynomial.C (Ψ i))).natDegree ≤ s.card := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          simpa using Finset.sum_le_card_nsmul s _ 1 fun i _ =>
            Polynomial.natDegree_X_sub_C_le (Ψ i)
        have hlt : (∏ i ∈ s, (Polynomial.X - Polynomial.C (Ψ i))).natDegree < j + 1 := by
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
        exact isHomogeneous_zero σ R _

/-- If `p` has total degree at most one, then `p` minus its constant term is homogeneous of
degree one. -/
theorem isHomogeneous_sub_C_of_totalDegree_le_one {p : MvPolynomial σ R}
    (hp : p.totalDegree ≤ 1) : (p - C (constantCoeff p)).IsHomogeneous 1 := by
  have h := sum_homogeneousComponent_of_totalDegree_le hp
  rw [Finset.sum_range_succ, Finset.sum_range_one, homogeneousComponent_zero,
    ← constantCoeff_eq] at h
  rw [sub_eq_of_eq_add' h.symm]
  exact homogeneousComponent_isHomogeneous 1 p

/-- **Cancellation of leading forms.** Without zero divisors, subtracting `r p ^ m` lowers the total
degree of a nonconstant polynomial `q` exactly when `deg q = m deg p` and the leading form of `q` is
`r` times the `m`-th power of the leading form of `p`. -/
theorem totalDegree_sub_C_mul_pow_lt_iff [NoZeroDivisors R] {p q : MvPolynomial σ R}
    (hq : 0 < q.totalDegree) (r : R) (m : ℕ) :
    (q - C r * p ^ m).totalDegree < q.totalDegree ↔ q.totalDegree = m * p.totalDegree ∧
      homogeneousComponent q.totalDegree q =
        C r * homogeneousComponent p.totalDegree p ^ m := by
  constructor
  · intro h
    have h1 : homogeneousComponent q.totalDegree q =
        C r * homogeneousComponent q.totalDegree (p ^ m) := by
      have := homogeneousComponent_eq_zero _ _ h
      rwa [map_sub, homogeneousComponent_C_mul, sub_eq_zero] at this
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    have h2 := homogeneousComponent_totalDegree_ne_zero q hq0
    rw [h1] at h2
    have hr : r ≠ 0 := by rintro rfl; simp at h2
    have h3 : q.totalDegree ≤ m * p.totalDegree := by
      by_contra! h3
      exact right_ne_zero_of_mul h2
        (homogeneousComponent_eq_zero _ _ ((totalDegree_pow p m).trans_lt h3))
    have h4 : m * p.totalDegree ≤ q.totalDegree := by
      by_contra! h4
      have hp0 : p ≠ 0 := by rintro rfl; simp at h4
      have h5 : homogeneousComponent (m * p.totalDegree) (C r * p ^ m) = 0 := by
        rw [← sub_sub_cancel q (C r * p ^ m), map_sub, homogeneousComponent_eq_zero _ _ h4,
          homogeneousComponent_eq_zero _ _ (h.trans h4), sub_zero]
      rw [homogeneousComponent_C_mul, homogeneousComponent_mul_totalDegree_pow] at h5
      exact mul_ne_zero (C_ne_zero.2 hr)
        (pow_ne_zero _ (homogeneousComponent_totalDegree_ne_zero p hp0)) h5
    have h5 := le_antisymm h3 h4
    exact ⟨h5, by rw [h1, h5, homogeneousComponent_mul_totalDegree_pow]⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hq.ne'
    rw [hn, Nat.lt_add_one_iff]
    refine totalDegree_le_of_homogeneousComponent_eq_zero ?_ ?_
    · refine (totalDegree_sub _ _).trans (max_le hn.le ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, ← hn, h1]
      exact totalDegree_pow p m
    · rw [← hn, map_sub, homogeneousComponent_C_mul, h2, h1,
        homogeneousComponent_mul_totalDegree_pow, sub_self]

end CommRing

end MvPolynomial

namespace TauCeti

open MvPolynomial

/-- The `n`-th power of a linear form is homogeneous of degree `n`. -/
theorem sum_smul_X_pow_mem_homogeneousSubmodule {σ R : Type*} [Fintype σ] [CommSemiring R]
    (x : σ → R) (n : ℕ) :
    (∑ i, x i • X i : MvPolynomial σ R) ^ n ∈ homogeneousSubmodule σ R n := by
  have h1 : (∑ i, x i • X i : MvPolynomial σ R) ∈ homogeneousSubmodule σ R 1 :=
    Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X R i))
  simpa using ((mem_homogeneousSubmodule 1 _).mp h1).pow n

/-- The image of the degree-`m` homogeneous polynomials under `MvPolynomial.aeval x` is the `m`-th
power of the submodule spanned by `Set.range x`. -/
theorem map_homogeneousSubmodule_aeval_eq_span_range_pow {k F ι : Type*} [CommSemiring k]
    [CommSemiring F] [Algebra k F] (x : ι → F) (m : ℕ) :
    (homogeneousSubmodule ι k m).map (aeval x).toLinearMap =
      Submodule.span k (Set.range x) ^ m := by
  rw [← homogeneousSubmodule_one_pow, Submodule.map_pow, homogeneousSubmodule_one_eq_span_X]
  simp [Submodule.map_span, ← Set.range_comp, Function.comp_def]

/-- **Homogenization.** Let `y j = 1` and `v l = v j * y l` for every `l`. If the polynomial `P`
has total degree at most `D`, then `v j ^ D` times the value of `P` at `y` is the value at `v` of
a form of degree `D`. -/
theorem pow_mul_aeval_mem_span_range_pow {k F ι : Type*} [CommSemiring k] [CommSemiring F]
    [Algebra k F] {v y : ι → F} {j : ι} (hy : y j = 1) (hvy : ∀ l, v l = v j * y l)
    {P : MvPolynomial ι k} {D : ℕ} (hD : P.totalDegree ≤ D) :
    v j ^ D * aeval y P ∈ Submodule.span k (Set.range v) ^ D := by
  have hQ : (P.homogenizeWith (MvPolynomial.X j) D).IsHomogeneous D :=
    isHomogeneous_homogenizeWith (isHomogeneous_X k j)
  have hQv : aeval v (P.homogenizeWith (MvPolynomial.X j) D) = v j ^ D * aeval y P := by
    rw [aeval_def]
    conv_lhs => rw [show v = fun l ↦ v j * y l from funext hvy]
    rw [hQ.eval₂_const_mul, ← aeval_def,
      apply_homogenizeWith_eq_of_map_eq_one (aeval y) (by simp [hy]) hD]
  have := (map_homogeneousSubmodule_aeval_eq_span_range_pow (k := k) v D).le ⟨_, hQ, rfl⟩
  rwa [AlgHom.toLinearMap_apply, hQv] at this

end TauCeti

namespace Ideal

open MvPolynomial

/-- An element of `K * Iᵛ`, where `I` is generated by the family `a`, is exactly the value at `a`
of a homogeneous polynomial of degree `ν` whose coefficients lie in `K`. For `K = ⊤` this is
`Ideal.mem_span_pow_iff_exists_isHomogeneous`. -/
theorem mem_mul_span_pow_iff_exists_isHomogeneous {ι R : Type*} [CommSemiring R] (K : Ideal R)
    (a : ι → R) (ν : ℕ) (y : R) :
    y ∈ K * span (Set.range a) ^ ν ↔
      ∃ F : MvPolynomial ι R, F.IsHomogeneous ν ∧ (∀ e, F.coeff e ∈ K) ∧ F.eval a = y := by
  constructor
  · intro hy
    refine Submodule.mul_induction_on hy (fun k hk z hz ↦ ?_) ?_
    · obtain ⟨P, hP, rfl⟩ := (mem_span_pow_iff_exists_isHomogeneous a z).mp hz
      exact ⟨C k * P, hP.C_mul k, fun e ↦ by simpa using K.mul_mem_right _ hk, by simp⟩
    · rintro _ _ ⟨F, hF, hFK, rfl⟩ ⟨G, hG, hGK, rfl⟩
      exact ⟨F + G, hF.add hG, fun e ↦ by simpa using K.add_mem (hFK e) (hGK e), by simp⟩
  · rintro ⟨F, hF, hFK, rfl⟩
    rw [F.as_sum, map_sum]
    refine Ideal.sum_mem _ fun e he ↦ ?_
    rw [← mul_one (F.coeff e), ← C_mul_monomial, eval_mul, eval_C]
    refine mul_mem_mul (hFK e) ((mem_span_pow_iff_exists_isHomogeneous a _).mpr
      ⟨monomial e 1, isHomogeneous_monomial 1 ?_, rfl⟩)
    rw [Finsupp.degree_eq_weight_one]
    exact hF (mem_support_iff.mp he)

/-- Let `J` be the ideal generated by a family `a` that is quasi-regular, in the sense that a
homogeneous polynomial `F` of degree `ν` with `F(a) ∈ Jᵛ⁺¹` has all its coefficients in `J`. If `x`
is a nonzerodivisor modulo `J`, then `x` is a nonzerodivisor modulo every power `Jᵘ`. -/
theorem mem_span_pow_of_mul_mem_span_pow {ι R : Type*} [CommSemiring R] {a : ι → R}
    (hQ : ∀ {ν : ℕ} {F : MvPolynomial ι R}, F.IsHomogeneous ν →
      F.eval a ∈ span (Set.range a) ^ (ν + 1) → ∀ e, F.coeff e ∈ span (Set.range a))
    {x : R} (hx : ∀ y, x * y ∈ span (Set.range a) → y ∈ span (Set.range a)) (μ : ℕ) {y : R}
    (hy : x * y ∈ span (Set.range a) ^ μ) : y ∈ span (Set.range a) ^ μ := by
  induction μ generalizing y with
  | zero => simp
  | succ μ ih =>
    obtain ⟨P, hP, rfl⟩ := (mem_span_pow_iff_exists_isHomogeneous a y).mp
      (ih (pow_le_pow_right (Nat.le_succ μ) hy))
    have hc := hQ (hP.C_mul x) (by simpa using hy)
    rw [pow_succ']
    exact (mem_mul_span_pow_iff_exists_isHomogeneous _ a μ _).mpr
      ⟨P, hP, fun e ↦ hx _ (by simpa using hc e), rfl⟩

end Ideal

/-- The value of a homogeneous polynomial of degree `ν` at a family of elements of an ideal `I`
lies in `Iᵛ`. -/
theorem MvPolynomial.IsHomogeneous.eval_mem_pow {ι R : Type*} [CommSemiring R] {I : Ideal R}
    {a : ι → R} (ha : ∀ i, a i ∈ I) {ν : ℕ} {F : MvPolynomial ι R} (hF : F.IsHomogeneous ν) :
    F.eval a ∈ I ^ ν :=
  Ideal.pow_right_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr ha)) ν
    ((Ideal.mem_span_pow_iff_exists_isHomogeneous a _).mpr ⟨F, hF, rfl⟩)

/-- Every monomial in the support of a homogeneous polynomial of degree `ν`, evaluated at a family
of elements of an ideal `I`, lies in `I ^ ν`. -/
theorem MvPolynomial.IsHomogeneous.prod_pow_mem_pow {ι R : Type*} [CommSemiring R] [Fintype ι]
    {I : Ideal R} {t : ι → R} (ht : ∀ i, t i ∈ I) {ν : ℕ} {F : MvPolynomial ι R}
    (hF : F.IsHomogeneous ν) {e : ι →₀ ℕ} (he : e ∈ F.support) :
    (∏ j, t j ^ e j) ∈ I ^ ν := by
  have hdeg : ∑ j, e j = ν := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hF (mem_support_iff.mp he)
  rw [← hdeg, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun j _ ↦ Ideal.pow_mem_pow (ht j) (e j)

/-- A homogeneous polynomial of degree `ν + 1` in `n + 1` variables is `G + H * X_last`, with `G`
homogeneous of degree `ν + 1` in the first `n` variables and `H` homogeneous of degree `ν`. -/
theorem MvPolynomial.IsHomogeneous.exists_eq_rename_castSucc_add_mul_X_last {R : Type*}
    [CommSemiring R] {n ν : ℕ} {F : MvPolynomial (Fin (n + 1)) R} (hF : F.IsHomogeneous (ν + 1)) :
    ∃ G : MvPolynomial (Fin n) R, G.IsHomogeneous (ν + 1) ∧ ∃ H, H.IsHomogeneous ν ∧
      F = rename Fin.castSucc G + H * X (Fin.last n) := by
  obtain ⟨H, hH, hEq⟩ := hF.exists_eq_rename_killCompl_add_X_mul (Fin.castSucc_injective n)
    (i := Fin.last n) (by
      rw [Fin.range_castSucc]; ext j; simp [← Fin.lt_last_iff_ne_last, Fin.lt_def])
  exact ⟨F.killCompl (Fin.castSucc_injective n), hF.killCompl _, H, hH,
    by rwa [mul_comm (X (Fin.last n))] at hEq⟩

/-- Along any surjective ring homomorphism, every homogeneous polynomial over the codomain lifts to
a homogeneous polynomial of the same degree. -/
theorem MvPolynomial.IsHomogeneous.exists_map_eq {A B σ : Type*} [CommSemiring A] [CommSemiring B]
    {f : A →+* B} (hf : Function.Surjective f) {i : ℕ} {q : MvPolynomial σ B}
    (hq : q.IsHomogeneous i) :
    ∃ p : MvPolynomial σ A, p.IsHomogeneous i ∧ MvPolynomial.map f p = q := by
  obtain ⟨r, rfl⟩ := MvPolynomial.map_surjective f hf q
  refine ⟨MvPolynomial.homogeneousComponent i r,
    MvPolynomial.homogeneousComponent_isHomogeneous i r, ?_⟩
  rw [MvPolynomial.map_homogeneousComponent, MvPolynomial.homogeneousComponent_eq_self hq]

/-- Evaluating a homogeneous polynomial of degree `i` at elements that shift a module grading by
`r` shifts the grading by `i • r`. -/
theorem MvPolynomial.IsHomogeneous.aeval_smul_mem {A B σ M ι : Type*} [CommSemiring A]
    [CommSemiring B] [Algebra A B] [AddCommMonoid M] [Module A M] [Module B M]
    [IsScalarTower A B M] [AddCommMonoid ι] {f : σ → B} {ℳ : ι → Submodule A M} {r : ι}
    (hf : ∀ (s : σ) (j : ι) (m : M), m ∈ ℳ j → f s • m ∈ ℳ (j + r))
    {i : ℕ} {j : ι} {p : MvPolynomial σ A} (hp : p.IsHomogeneous i)
    {m : M} (hm : m ∈ ℳ j) :
    (MvPolynomial.aeval f p) • m ∈ ℳ (j + i • r) := by
  have hpow (s : σ) (k : ℕ) (d : ι) (x : M) (hx : x ∈ ℳ d) :
      (f s ^ k) • x ∈ ℳ (d + k • r) := by
    induction k generalizing d x with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', mul_smul]
      have h1 := hf s (d + k • r) _ (ih d x hx)
      rwa [add_assoc, ← succ_nsmul] at h1
  have hprod (d : σ →₀ ℕ) (a : ι) (x : M) (hx : x ∈ ℳ a) :
      (d.prod fun s k ↦ f s ^ k) • x ∈ ℳ (a + (Finsupp.weight (1 : σ → ℕ) d) • r) := by
    induction d using Finsupp.induction generalizing a x with
    | zero => simpa using hx
    | single_add s k d _ _ ih =>
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun s k ↦ f s ^ k) (pow_zero (f s)), mul_smul]
      have h1 := hpow s k _ _ (ih a x hx)
      have hwt : (Finsupp.weight (1 : σ → ℕ) (Finsupp.single s k + d)) • r =
          (Finsupp.weight (1 : σ → ℕ) d) • r + k • r := by
        rw [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one, add_comm, add_nsmul]
      rwa [add_assoc, ← hwt] at h1
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq =>
    rw [map_add, add_smul]
    exact (ℳ (j + i • r)).add_mem hp hq
  | monomial d a hd =>
    rw [MvPolynomial.aeval_monomial, mul_smul, algebraMap_smul]
    exact (ℳ (j + i • r)).smul_mem a (hd ▸ hprod d j m hm)
