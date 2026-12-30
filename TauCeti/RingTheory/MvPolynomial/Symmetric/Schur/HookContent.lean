/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.Combinatorics.Young.Content.Polynomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Ring.QPochhammer.Basic
import TauCeti.Combinatorics.Young.HookLength.BetaNumbers
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# The hook-content formula

The **principal specialization** of a polynomial in the variables `x₀, …, x_{n-1}` evaluates it at
the geometric progression `xᵢ = qⁱ`. For the Schur polynomial `s_μ` of a Young diagram `μ` it is
given by the **hook-content formula**

`s_μ(1, q, …, q^{n-1}) = q^{n(μ)} ∏_{(i, j) ∈ μ} [n + j - i]_q / [h(i, j)]_q`,

where `[m]_q = 1 + q + ⋯ + q^{m-1}` is the `q`-integer `TauCeti.QCrys.qInteger q m`, `h(i, j)` is
the hook length of the cell `(i, j)`, `j - i` is its content, and `n(μ) = ∑_{(i, j) ∈ μ} i`. This
file proves it in the division-free form
`TauCeti.aeval_pow_diagramSchurPoly_mul_prod_qInteger_hookLength`, at every element `q` of every
commutative semiring. No bound on the number of rows is needed: when `μ` has more than `n` rows,
`s_μ` vanishes in `n` variables and the cell `(n, 0)` contributes the factor `[0]_q = 0`. At
`q = 1` both sides count: `s_μ(1, …, 1)` is the number of semistandard tableaux of shape `μ` with
entries below `n`, and the formula becomes the classical hook-content formula for that number.

## The route

Write `βᵢ = μ.rowLen i + (n - 1 - i)` for the beta-numbers of `μ` (`YoungDiagram.betaNumber`) and
`δᵢ = n - 1 - i` for those of the empty diagram. Jacobi's bialternant formula
`s_μ · a_δ = a_β` (`TauCeti.diagramSchurPoly_mul_alternant`) is evaluated at `xᵢ = qⁱ`, where both
alternants become Vandermonde products (`TauCeti.aeval_pow_alternant`), and
`q^{βⱼ} - q^{βᵢ} = (1 - q) q^{βⱼ} [βᵢ - βⱼ]_q` for `i < j`. In the polynomial ring `ℤ[q]`, which
is a domain, the common factor `∏_{i < j} (1 - q) q^{δⱼ}` cancels and leaves
`s_μ(1, …, q^{n-1}) · ∏_{i<j} [δᵢ - δⱼ]_q = q^{n(μ)} ∏_{i<j} [βᵢ - βⱼ]_q`. Three products of
`q`-integers then meet, each an instance of an identity valid for any function of the natural
numbers:

* the hooks, `YoungDiagram.prod_apply_hookLength_mul_prod_apply_betaNumber_sub`:
  `∏_{c ∈ μ} [h(c)]_q · ∏_{i<j} [βᵢ - βⱼ]_q = ∏_i [βᵢ]_q!`;
* the same identity for the empty diagram, `∏_{i<j} [δᵢ - δⱼ]_q = ∏_i [δᵢ]_q!`;
* the contents, `YoungDiagram.prod_cells_apply_add_sub_mul_prod_range_eq_prod_range_betaNumber`:
  `∏_{(i, j) ∈ μ} [n + j - i]_q · ∏_i [δᵢ]_q! = ∏_i [βᵢ]_q!`.

Cancelling `∏_i [δᵢ]_q!` gives the formula in `ℤ[q]`. It passes to `ℕ[q]`, whose map to `ℤ[q]`
is injective, and from there to any commutative semiring by evaluation at `q`.

## Main results

* `TauCeti.aeval_pow_diagramSchurPoly_mul_prod_qInteger_hookLength`: **the hook-content
  formula** `s_μ(1, q, …, q^{n-1}) ∏_{c ∈ μ} [h(c)]_q = q^{n(μ)} ∏_{(i, j) ∈ μ} [n + j - i]_q`.
* `TauCeti.aeval_one_diagramSchurPoly_mul_prod_hookLength`: the formula at `q = 1`, in any
  commutative semiring, `s_μ(1, …, 1) ∏_{c ∈ μ} h(c) = ∏_{(i, j) ∈ μ} (n + j - i)`.
* `TauCeti.aeval_one_diagramSchurPoly_mul_prod_hookLength_eq_aeval_contentPolynomial`: the same in
  any commutative ring, `s_μ(1, …, 1) ∏_{c ∈ μ} h(c) = c_μ(n)`, where
  `c_μ = ∏_{(i, j) ∈ μ} (X + j - i)` is the content polynomial `YoungDiagram.contentPolynomial`.
* `YoungDiagram.aeval_natCast_hookContentPolynomial_eq_aeval_diagramSchurPoly`: `s_μ(1, …, 1)` in
  `n` variables is the value at `n` of one polynomial with rational coefficients,
  `YoungDiagram.hookContentPolynomial`, in every commutative `ℚ`-algebra;
  `YoungDiagram.eval_natCast_hookContentPolynomial_eq_aeval_diagramSchurPoly` is the case of `ℚ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 3, Example 1, where the principal specialization of `s_λ` is computed from the
  bialternant formula, and Section 1, Example 1, for the beta-numbers and hook lengths.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Theorem 7.21.2 and Corollary 7.21.4.
* C. Defant (AxiomProver), `EnumerativeCombinatorics/PlanePartition/HookContent.lean` in the
  repository AxiomMath/EnumerativeCombinatorics, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`
  (Apache 2.0): the statements at `q = 1` follow its
  `evalOnes_schurFun_eq_prod_content_div_hookLength` and
  `exists_polynomial_evalOnes_schurFun_zeros_int`.
-/

public section

open MvPolynomial Finset

namespace TauCeti

open QCrys

/-- The Vandermonde product of a geometric progression `q ^ αᵢ` along a decreasing sequence `α`
splits into the `q`-integers of the differences, a power of `q` and a power of `1 - q`. -/
private theorem aeval_pow_alternant_eq_mul_prod_qInteger {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (q : A) (n : ℕ) {α : ℕ → ℕ} (hα : ∀ i j, i < j → j < n → α j ≤ α i) :
    aeval (fun i : Fin n => q ^ (i : ℕ)) (alternant (Fin n) R fun j => α j) =
      (∏ i ∈ range n, ∏ _j ∈ Ico (i + 1) n, (1 - q)) *
        q ^ (∑ i ∈ range n, ∑ j ∈ Ico (i + 1) n, α j) *
          ∏ i ∈ range n, ∏ j ∈ Ico (i + 1) n, qInteger q (α i - α j) := by
  rw [aeval_pow_alternant]
  simp only [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
  obtain ⟨hij, hjn⟩ := mem_Ico.mp hj
  exact pow_sub_pow_eq_one_sub_mul_pow_mul_qInteger q (hα i j (by omega) hjn)

/-- The beta-number exponent of the Vandermonde product: summing `βⱼ` over the pairs `i < j < n`
gives the staircase sum plus `n(μ) = ∑_{(i, j) ∈ μ} i`. -/
private theorem sum_sum_betaNumber (μ : YoungDiagram) {n : ℕ} (hμ : μ.colLen 0 ≤ n) :
    ∑ i ∈ range n, ∑ j ∈ Ico (i + 1) n, μ.betaNumber n j =
      ∑ c ∈ μ.cells, c.1 +
        ∑ i ∈ range n, ∑ j ∈ Ico (i + 1) n, (⊥ : YoungDiagram).betaNumber n j := by
  simp only [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_bot, zero_add, sum_add_distrib]
  congr 1
  -- `∑_{(i, j) ∈ μ} i` is read row by row, and `∑_{i < j < n} λⱼ` column by column
  rw [μ.sum_cells_fst_eq_sum_range hμ, range_eq_Ico, sum_Ico_Ico_comm']
  exact sum_congr rfl fun j _ => by simp [sum_const]

/-- The product `∏_{i<j<n} [νᵢ - νⱼ]_q` of the `q`-integers of the differences of the
beta-numbers `νᵢ` of a diagram `ν`. -/
private def prodQIntegerBetaNumberSub {A : Type*} [CommSemiring A] (q : A) (n : ℕ)
    (ν : YoungDiagram) : A :=
  ∏ i ∈ range n, ∏ j ∈ Ico (i + 1) n, qInteger q (ν.betaNumber n i - ν.betaNumber n j)

/-- **The bialternant formula at `xᵢ = qⁱ` in `ℤ[q]`**, after cancelling the factors `1 - q` and
the powers of `q` that the two Vandermonde products share: for a diagram with at most `n` rows,
`s_μ(1, q, …, q^{n-1}) ∏_{i<j<n} [δᵢ - δⱼ]_q = q^{n(μ)} ∏_{i<j<n} [βᵢ - βⱼ]_q`, with `β` the
beta-numbers of `μ` and `δ` those of the empty diagram. -/
private theorem aeval_X_pow_diagramSchurPoly_mul_prod_qInteger_betaNumber_sub (n : ℕ)
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    aeval (fun i : Fin n => (Polynomial.X : Polynomial ℤ) ^ (i : ℕ)) (diagramSchurPoly n ℤ μ) *
        prodQIntegerBetaNumberSub Polynomial.X n ⊥ =
      Polynomial.X ^ (∑ c ∈ μ.cells, c.1) * prodQIntegerBetaNumberSub Polynomial.X n μ := by
  set q : Polynomial ℤ := Polynomial.X
  set E : Polynomial ℤ := ∏ i ∈ range n, ∏ _j ∈ Ico (i + 1) n, (1 - q)
  set S : ℕ := ∑ i ∈ range n, ∑ j ∈ Ico (i + 1) n, (⊥ : YoungDiagram).betaNumber n j
  set D : YoungDiagram → Polynomial ℤ := prodQIntegerBetaNumberSub q n
  have hanti : ∀ ν : YoungDiagram, ∀ i j, i < j → j < n → ν.betaNumber n j ≤ ν.betaNumber n i :=
    fun ν _ _ hij hj => (ν.betaNumber_lt_betaNumber hij hj).le
  -- the bialternant formula `s_μ a_δ = a_β`, with `δ` the beta-numbers of the empty diagram
  have h := congrArg (aeval fun i : Fin n => q ^ (i : ℕ))
    (diagramSchurPoly_mul_alternant (R := ℤ) n μ hμ)
  have hδ : (fun j : Fin n => n - 1 - (j : ℕ)) = fun j : Fin n =>
      (⊥ : YoungDiagram).betaNumber n j := by
    simp
  rw [map_mul, hδ, aeval_pow_alternant_eq_mul_prod_qInteger q n (hanti ⊥),
    aeval_pow_alternant_eq_mul_prod_qInteger q n (hanti μ), sum_sum_betaNumber μ hμ,
    pow_add] at h
  -- both Vandermonde products carry the nonzero factor `E * q ^ S`
  have hE : E * q ^ S ≠ 0 := by
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ => ?_)
      (pow_ne_zero _ Polynomial.X_ne_zero)
    refine sub_ne_zero.mpr ?_
    rw [← Polynomial.C_1]
    exact (Polynomial.X_ne_C 1).symm
  refine mul_left_cancel₀ hE ?_
  calc E * q ^ S * (aeval (fun i : Fin n => q ^ (i : ℕ)) (diagramSchurPoly n ℤ μ) * D ⊥)
      = aeval (fun i : Fin n => q ^ (i : ℕ)) (diagramSchurPoly n ℤ μ) * (E * q ^ S * D ⊥) :=
        mul_left_comm _ _ _
    _ = E * (q ^ (∑ c ∈ μ.cells, c.1) * q ^ S) * D μ := h
    _ = E * q ^ S * (q ^ (∑ c ∈ μ.cells, c.1) * D μ) := by ac_rfl

/-- **The hook-content formula in `ℤ[q]`**, for a diagram with at most `n` rows. -/
private theorem aeval_X_pow_diagramSchurPoly_mul_prod_qInteger_hookLength_int (n : ℕ)
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    aeval (fun i : Fin n => (Polynomial.X : Polynomial ℤ) ^ (i : ℕ)) (diagramSchurPoly n ℤ μ) *
        ∏ c ∈ μ.cells, qInteger Polynomial.X (μ.hookLength c) =
      Polynomial.X ^ (∑ c ∈ μ.cells, c.1) *
        ∏ c ∈ μ.cells, qInteger Polynomial.X (n + c.2 - c.1) := by
  set q : Polynomial ℤ := Polynomial.X
  set D : YoungDiagram → Polynomial ℤ := prodQIntegerBetaNumberSub q n
  -- the products `∏_i [νᵢ]_q!` of the `q`-factorials of the beta-numbers of `ν`
  set F : YoungDiagram → Polynomial ℤ := fun ν =>
    ∏ i ∈ range n, qFactorial q (ν.betaNumber n i)
  set H := ∏ c ∈ μ.cells, qInteger q (μ.hookLength c)
  set C := ∏ c ∈ μ.cells, qInteger q (n + c.2 - c.1)
  have hsD := aeval_X_pow_diagramSchurPoly_mul_prod_qInteger_betaNumber_sub n μ hμ
  -- the hook identities for `μ` and for the empty diagram, and the content identity
  have hhook : H * D μ = F μ := by
    simpa only [D, F, prodQIntegerBetaNumberSub, qFactorial_eq_prod_range_qInteger] using
      μ.prod_apply_hookLength_mul_prod_apply_betaNumber_sub (qInteger q) hμ
  have hbot : D ⊥ = F ⊥ := by
    simpa [D, F, prodQIntegerBetaNumberSub, qFactorial_eq_prod_range_qInteger] using
      (⊥ : YoungDiagram).prod_apply_hookLength_mul_prod_apply_betaNumber_sub (qInteger q) (r := n)
        (by simp)
  have hcontent : C * F ⊥ = F μ := by
    simpa only [F, qFactorial_eq_prod_range_qInteger, YoungDiagram.betaNumber_bot] using
      μ.prod_cells_apply_add_sub_mul_prod_range_eq_prod_range_betaNumber hμ (qInteger q)
  -- cancel the nonzero product `F ⊥ = ∏_i [δᵢ]_q!`, each factor being `1` at `q = 0`
  have hF : F ⊥ ≠ 0 := prod_ne_zero_iff.mpr fun _ _ h0 => by
    simpa [q] using congrArg (Polynomial.eval 0) h0
  refine mul_right_cancel₀ hF ?_
  calc aeval (fun i : Fin n => q ^ (i : ℕ)) (diagramSchurPoly n ℤ μ) * H * F ⊥
      = H * (aeval (fun i : Fin n => q ^ (i : ℕ)) (diagramSchurPoly n ℤ μ) * D ⊥) := by
        rw [← hbot, mul_right_comm, mul_comm]
    _ = q ^ (∑ c ∈ μ.cells, c.1) * (H * D μ) := by rw [hsD, mul_left_comm]
    _ = q ^ (∑ c ∈ μ.cells, c.1) * C * F ⊥ := by rw [hhook, ← hcontent, mul_assoc]

/-- **The hook-content formula in `ℕ[q]`**: the `ℤ[q]` identity, read back along the injective
map `ℕ[q] → ℤ[q]`. -/
private theorem aeval_X_pow_diagramSchurPoly_mul_prod_qInteger_hookLength_nat (n : ℕ)
    (μ : YoungDiagram) :
    aeval (fun i : Fin n => (Polynomial.X : Polynomial ℕ) ^ (i : ℕ)) (diagramSchurPoly n ℕ μ) *
        ∏ c ∈ μ.cells, qInteger Polynomial.X (μ.hookLength c) =
      Polynomial.X ^ (∑ c ∈ μ.cells, c.1) *
        ∏ c ∈ μ.cells, qInteger Polynomial.X (n + c.2 - c.1) := by
  by_cases hμ : μ.colLen 0 ≤ n
  · let φ : Polynomial ℕ →ₐ[ℕ] Polynomial ℤ := Polynomial.mapAlg ℕ ℤ
    have hφ : Function.Injective φ := fun p p' h => by
      simp only [φ, Polynomial.mapAlg_eq_map] at h
      exact Polynomial.map_injective _ (algebraMap ℕ ℤ).injective_nat h
    have hφX : φ Polynomial.X = Polynomial.X := by
      rw [Polynomial.mapAlg_eq_map, Polynomial.map_X]
    refine hφ ?_
    have hs : φ (aeval (fun i : Fin n => (Polynomial.X : Polynomial ℕ) ^ (i : ℕ))
        (diagramSchurPoly n ℕ μ)) =
          aeval (fun i : Fin n => (Polynomial.X : Polynomial ℤ) ^ (i : ℕ))
            (diagramSchurPoly n ℤ μ) := by
      rw [comp_aeval_apply, ← map_diagramSchurPoly (N := n) (μ := μ) (algebraMap ℕ ℤ),
        aeval_map_algebraMap]
      simp only [map_pow, hφX]
    simp only [map_mul, map_prod, map_pow, map_qInteger, hs, hφX]
    exact aeval_X_pow_diagramSchurPoly_mul_prod_qInteger_hookLength_int n μ hμ
  · -- more than `n` rows: `s_μ` vanishes in `n` variables, and the cell `(n, 0)` gives `[0]_q`
    rw [diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hμ), map_zero, zero_mul,
      prod_eq_zero (i := (n, 0)) (μ.mem_iff_lt_colLen.mpr (not_le.mp hμ))
        (by simp), mul_zero]

/-- **The hook-content formula.** The principal specialization `xᵢ ↦ qⁱ` of the Schur polynomial
of a Young diagram `μ` in `n` variables, times the product of the `q`-integers of the hook lengths
of `μ`, is `q^{n(μ)}` times the product over the cells `(i, j)` of `μ` of the `q`-integers
`[n + j - i]_q`, where `n(μ) = ∑_{(i, j) ∈ μ} i`. This holds at every element `q` of every
commutative `R`-algebra, with natural-number subtraction in `n + j - i`: a diagram with more than
`n` rows has the cell `(n, 0)`, whose factor is `[0]_q = 0`. -/
theorem aeval_pow_diagramSchurPoly_mul_prod_qInteger_hookLength {R A : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] (n : ℕ) (μ : YoungDiagram) (q : A) :
    aeval (fun i : Fin n => q ^ (i : ℕ)) (diagramSchurPoly n R μ) *
        ∏ c ∈ μ.cells, qInteger q (μ.hookLength c) =
      q ^ (∑ c ∈ μ.cells, c.1) * ∏ c ∈ μ.cells, qInteger q (n + c.2 - c.1) := by
  have h := congrArg (Polynomial.aeval q)
    (aeval_X_pow_diagramSchurPoly_mul_prod_qInteger_hookLength_nat n μ)
  simp only [map_mul, map_prod, map_pow, map_qInteger, Polynomial.aeval_X,
    comp_aeval_apply] at h
  rwa [← map_diagramSchurPoly (N := n) (μ := μ) (algebraMap ℕ R), aeval_map_algebraMap]

/-- **The hook-content formula at `q = 1`.** The value of the Schur polynomial of a Young diagram
`μ` in `n` variables at `(1, …, 1)`, times the product of the hook lengths of `μ`, is the product
over the cells `(i, j)` of `μ` of `n + j - i`, with subtraction in the natural numbers. -/
theorem aeval_one_diagramSchurPoly_mul_prod_hookLength {R A : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] (n : ℕ) (μ : YoungDiagram) :
    aeval (fun _ : Fin n => (1 : A)) (diagramSchurPoly n R μ) *
        ∏ c ∈ μ.cells, (μ.hookLength c : A) =
      ((∏ c ∈ μ.cells, (n + c.2 - c.1) : ℕ) : A) := by
  simpa using aeval_pow_diagramSchurPoly_mul_prod_qInteger_hookLength (R := R) n μ (1 : A)

/-- **The hook-content formula at `q = 1`, through the content polynomial.** The value of the Schur
polynomial of a Young diagram `μ` in `n` variables at `(1, …, 1)`, times the product of the hook
lengths of `μ`, is the value at `n` of the content polynomial of `μ`. -/
theorem aeval_one_diagramSchurPoly_mul_prod_hookLength_eq_aeval_contentPolynomial {R A : Type*}
    [CommSemiring R] [CommRing A] [Algebra R A] (n : ℕ) (μ : YoungDiagram) :
    aeval (fun _ : Fin n => (1 : A)) (diagramSchurPoly n R μ) *
        ∏ c ∈ μ.cells, (μ.hookLength c : A) =
      Polynomial.aeval (n : A) μ.contentPolynomial := by
  rw [aeval_one_diagramSchurPoly_mul_prod_hookLength, μ.natCast_prod_cells_add_sub,
    μ.aeval_contentPolynomial]

end TauCeti

/-- The value of the hook-content polynomial of a Young diagram `μ` at a natural number `n`, in a
commutative `ℚ`-algebra, is the value at `(1, …, 1)` of the Schur polynomial of `μ` in `n`
variables. No bound on the number of rows is needed: when `μ` has more than `n` rows, both values
are `0`. -/
theorem YoungDiagram.aeval_natCast_hookContentPolynomial_eq_aeval_diagramSchurPoly (R : Type*)
    {A : Type*} [CommSemiring R] [CommRing A] [Algebra ℚ A] [Algebra R A] (μ : YoungDiagram)
    (n : ℕ) :
    Polynomial.aeval (n : A) μ.hookContentPolynomial =
      aeval (fun _ : Fin n => (1 : A)) (TauCeti.diagramSchurPoly n R μ) := by
  have h : ∏ c ∈ μ.cells, (μ.hookLength c : ℚ) ≠ 0 := by exact_mod_cast μ.prod_hookLength_pos.ne'
  rw [μ.aeval_hookContentPolynomial, inv_smul_eq_iff₀ h, ← μ.aeval_contentPolynomial,
    ← TauCeti.aeval_one_diagramSchurPoly_mul_prod_hookLength_eq_aeval_contentPolynomial (R := R)]
  simp [Algebra.smul_def, mul_comm]

/-- The value of the hook-content polynomial of a Young diagram `μ` at a natural number `n` is the
value at `(1, …, 1)` of the Schur polynomial of `μ` in `n` variables, as rational numbers. -/
theorem YoungDiagram.eval_natCast_hookContentPolynomial_eq_aeval_diagramSchurPoly (R : Type*)
    [CommSemiring R] [Algebra R ℚ] (μ : YoungDiagram) (n : ℕ) :
    μ.hookContentPolynomial.eval (n : ℚ) =
      aeval (fun _ : Fin n => (1 : ℚ)) (TauCeti.diagramSchurPoly n R μ) := by
  rw [← Polynomial.coe_aeval_eq_eval,
    μ.aeval_natCast_hookContentPolynomial_eq_aeval_diagramSchurPoly R]
