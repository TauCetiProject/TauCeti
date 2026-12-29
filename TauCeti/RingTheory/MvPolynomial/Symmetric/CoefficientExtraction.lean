/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.RingTheory.AlgebraicIndependent.Basic
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# Extracting polynomials in the coefficients from vanishing linear forms

Let `c (i, σ) : A → K` be functions, indexed by `i ∈ ι` and `σ ∈ S`, that are algebraically
independent over a commutative ring `K`, and let `x j σ` be multisets of `a` elements of a
commutative `K`-algebra `R`. If a linear form `L` on `J → R` kills the families
`j ↦ ∏_{i, σ} ∏_{t ∈ x j σ} (1 - c (i, σ) α · t)` for every `α ∈ A`, then it kills
`j ↦ ∏_σ q_σ(x j σ)` for all polynomials `q_σ` of total degree at most `|ι|` in the coefficients
`c_0, …, c_{a-1}` of `∏_{t ∈ x j σ} (X - t)`. The `q_σ` may have coefficients in any commutative
semiring `k` over which `K` is an algebra, such as `ℤ` or `K` itself.

The local terms `TauCeti.localTerm` of a CM type contain products of this shape, in which
`c (i, σ) α = σ (α_i)` for a tuple `α` of algebraic integers and the complex embeddings `σ` of a
number field; for `α` running over the multiples of a fixed nonzero integer these functions are
algebraically independent by `TauCeti.algebraicIndependent_embedding_mul`. The extraction then turns
the vanishing, for all `α`, of a weighted sum of coefficients of local terms into the vanishing of
the same sum with these products replaced by values of polynomials in the coefficients. For
alternant quotients the resulting sums over the marks are evaluated by
`TauCeti.sum_lagrangeBasis_comp_mul_prod_aeval_coeff_localTermRootPolynomials`.

## Main results

* `AlgebraicIndependent.map_prod_esymm_eq_zero`: `L` kills the products of signed elementary
  symmetric functions.
* `TauCeti.aeval_coeff_mem_pow_span_esymm`: a polynomial of total degree at most `d` in the
  coefficients lies in the `d`-th power of the span of the signed elementary symmetric functions.
* `AlgebraicIndependent.map_prod_aeval_coeff_eq_zero`: the extraction.

## Provenance

Adapted from `New.Variety.map_prod_esymm_eq_zero`, `New.Variety.rootCoeffEval_mem_pow_span_esymm`
and `New.Variety.map_prod_rootCoeffEval_eq_zero` in `src/Lib/General/Combinatorics.lean` of the
community repository `https://github.com/leanprover-community/riemann-hypothesis` at commit
`bc0e48a9c6` (Apache 2.0), which descends from `https://github.com/lsernau/grh-lean`, Copyright
2026 Anthropic, PBC. The source evaluates through `New.Variety.rootCoeffEval`; here the evaluation
at the coefficients is written out with `MvPolynomial.aeval`.
-/

public section

open Polynomial Finset Submodule

namespace TauCeti

variable {a : ℕ} {ι S K R : Type*} [Fintype S] [CommRing K] [CommRing R] [Algebra K R]

/-- Let the functions `c (i, σ) : A → K` be algebraically independent over `K`, and let each
multiset `x j σ` have `a` elements. If a linear form `L` kills the family
`j ↦ ∏_{i, σ} ∏_{t ∈ x j σ} (1 - c (i, σ) α * t)` for every `α`, then it kills each product
`j ↦ ∏_{i, σ} (-1) ^ k e_k(x j σ)` of signed elementary symmetric functions, where `k = y (i, σ)`
is any choice of degrees `0 ≤ k ≤ a`. -/
theorem _root_.AlgebraicIndependent.map_prod_esymm_eq_zero [Fintype ι] {A : Type*}
    {c : ι × S → A → K} (hc : AlgebraicIndependent K c) {J : Type*} {x : J → S → Multiset R}
    (hx : ∀ (j : J) (σ : S), Multiset.card (x j σ) = a) (L : (J → R) →ₗ[K] K)
    (hL : ∀ α : A, L (fun j : J ↦
      ∏ i : ι, ∏ σ : S, ((x j σ).map fun t : R ↦ 1 - algebraMap K R (c (i, σ) α) * t).prod) = 0)
    (y : ι × S → Fin a.succ) :
    L (∏ p : ι × S, fun j : J ↦ (-1) ^ (y p).val * (x j p.2).esymm (y p)) = 0 := by
  classical
  let e (σ : S) (k : Fin a.succ) (j : J) : R := (-1) ^ k.val * (x j σ).esymm k
  -- Vieta's formula at `X = 1` for the multiset `b • x j σ`.
  have vieta (j : J) (σ : S) (b : K) :
      ((x j σ).map fun t ↦ 1 - b • t).prod = ∑ k : Fin a.succ, b ^ k.val • e σ k j := by
    simpa [sum_range, hx, ← Multiset.pow_smul_esymm, e] using
      Multiset.prod_map_sub_eq_sum_esymm ((x j σ).map fun t ↦ b • t) 1
  have expand (α : A) :
      L (∑ y : ι × S → Fin a.succ, (∏ p, c p α ^ (y p).val) • ∏ p, e p.2 (y p)) = 0 := by
    rw [← hL α]
    refine congrArg L (_root_.funext fun j ↦ ?_)
    simp_rw [← Algebra.smul_def, vieta, ← Fintype.prod_prod_type']
    simp [prod_univ_sum, prod_smul]
  -- The expanded relation is a linear combination of distinct monomials in the `c (i, σ)`.
  have h_indep : LinearIndependent K fun (y : ι × S → Fin a.succ) (α : A) ↦
      ∏ p, c p α ^ (y p).val := by
    have h := hc.linearIndependent_prod_pow.comp
      (fun y : ι × S → Fin a.succ ↦ Finsupp.equivFunOnFinite.symm (Fin.val ∘ y))
      (Finsupp.equivFunOnFinite.symm.injective.comp Fin.val_injective.comp_left)
    convert h using 1
    ext y α
    simp [Finsupp.prod_fintype]
  refine Fintype.linearIndependent_iff.1 h_indep
    (fun y ↦ L (∏ p : ι × S, e p.2 (y p))) ?_ y
  ext α
  simpa [mul_comm] using expand α

variable {k : Type*} [CommSemiring k] [Algebra k K] [Algebra k R] [IsScalarTower k K R]

/-- Let each multiset `x j` have `a` elements. Evaluating a polynomial of total degree at most `d`
at the coefficients `c_0, …, c_{a-1}` of `∏_{t ∈ x j} (X - t)` gives, as a function of `j`, an
element of the `d`-th power of the span of the signed elementary symmetric functions
`j ↦ (-1) ^ i e_i(x j)`, for `0 ≤ i ≤ a`. -/
theorem aeval_coeff_mem_pow_span_esymm {J : Type*} {x : J → Multiset R}
    (hx : ∀ j : J, Multiset.card (x j) = a) {q : MvPolynomial (Fin a) k} {d : ℕ}
    (h_deg : q.totalDegree ≤ d) :
    (fun j ↦ MvPolynomial.aeval (fun i : Fin a ↦ ((x j).map fun t ↦ X - C t).prod.coeff i) q) ∈
      (span K (.range fun i : Fin a.succ ↦ fun j : J ↦ (-1) ^ i.val * (x j).esymm i)) ^ d := by
  classical
  set e : Fin a.succ → J → R := fun i j ↦ (-1) ^ i.val * (x j).esymm i
  set M : Submodule K (J → R) := span K (.range e)
  -- The zeroth elementary symmetric function is `1`, so monomials of smaller degree can be padded.
  have one_le_M : 1 ≤ M :=
    one_le.2 (subset_span ⟨0, _root_.funext fun j ↦ by simp [e, Multiset.esymm]⟩)
  have eval_eq : (fun j ↦
      MvPolynomial.aeval (fun i : Fin a ↦ ((x j).map fun t ↦ X - C t).prod.coeff i) q) =
      ∑ m ∈ q.support, q.coeff m • ∏ i : Fin a, e i.castSucc.rev ^ m i := by
    ext j
    simp [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂_eq', Multiset.prod_X_sub_C_coeff, hx,
      e, Algebra.smul_def]
  rw [eval_eq]
  refine sum_mem fun m hm ↦ smul_of_tower_mem _ _ ?_
  have monomial_mem : ∏ i : Fin a, e i.castSucc.rev ^ m i ∈ M ^ ∑ i, m i := by
    simpa using SetLike.prod_pow_mem_graded (fun l : ℕ ↦ M ^ l) 1
      (fun i : Fin a ↦ e i.castSucc.rev) m (by simp [M, mem_span_of_mem])
  exact pow_le_pow_right one_le_M
    (by simpa [Finsupp.sum_fintype] using (MvPolynomial.le_totalDegree hm).trans h_deg) monomial_mem

/-- **Extraction of polynomials in the coefficients.** Let the functions `c (i, σ) : A → K` be
algebraically independent over `K`, let each polynomial `q σ` have total degree at most `|ι|`, and
let each multiset `x j σ` have `a` elements. If a linear form `L` kills the family
`j ↦ ∏_{i, σ} ∏_{t ∈ x j σ} (1 - c (i, σ) α * t)` for every `α`, then it kills
`j ↦ ∏_σ q σ (c_0, …, c_{a-1})`, where the `c_k` are the coefficients of `∏_{t ∈ x j σ} (X - t)`. -/
theorem _root_.AlgebraicIndependent.map_prod_aeval_coeff_eq_zero [Fintype ι] {A : Type*}
    {c : ι × S → A → K} (hc : AlgebraicIndependent K c) {q : S → MvPolynomial (Fin a) k}
    (h_deg : ∀ σ : S, (q σ).totalDegree ≤ Fintype.card ι) {J : Type*} {x : J → S → Multiset R}
    (hx : ∀ (j : J) (σ : S), Multiset.card (x j σ) = a) (L : (J → R) →ₗ[K] K)
    (hL : ∀ α : A, L (fun j : J ↦
      ∏ i : ι, ∏ σ : S, ((x j σ).map fun t : R ↦ 1 - algebraMap K R (c (i, σ) α) * t).prod) = 0) :
    L (fun j : J ↦ ∏ σ : S,
      MvPolynomial.aeval (fun i : Fin a ↦ ((x j σ).map fun t ↦ X - C t).prod.coeff i) (q σ)) =
        0 := by
  classical
  let e (σ : S) (i : Fin a.succ) (j : J) : R := (-1) ^ i.val * (x j σ).esymm i
  let M (σ : S) : Submodule K (J → R) := span K (.range (e σ))
  -- Coefficient extraction puts the product of the spans in the kernel of `L`.
  have le_ker : ∏ σ : S, ∏ _ : ι, M σ ≤ LinearMap.ker L := by
    rw [← Fintype.prod_prod_type_right' fun (_ : ι) (σ : S) ↦ M σ, prod_span, span_le]
    -- The product of the ranges of the `e p.2` is the range of `y ↦ ∏ p, e p.2 (y p)`.
    open scoped Pointwise in
    have h_range : ∏ p : ι × S, Set.range (e p.2) =
        Set.range fun y : ι × S → Fin a.succ ↦ ∏ p, e p.2 (y p) := by
      rw [← Set.image_fintype_prod_pi, ← Set.range_piMap, ← Set.range_comp]
      rfl
    rw [h_range, Set.range_subset_iff]
    exact fun y ↦ LinearMap.mem_ker.2 (hc.map_prod_esymm_eq_zero hx L hL y)
  -- The degree bound puts each evaluated polynomial in the corresponding power of its span.
  have eval_mem (σ : S) : (fun j ↦ MvPolynomial.aeval
      (fun i : Fin a ↦ ((x j σ).map fun t ↦ X - C t).prod.coeff i) (q σ)) ∈ ∏ _ : ι, M σ := by
    simpa only [M, e, Finset.prod_const, Finset.card_univ] using
      aeval_coeff_mem_pow_span_esymm (K := K) (fun j ↦ hx j σ) (h_deg σ)
  simpa [Finset.prod_fn] using le_ker
    (Finset.prod_hom_rel (r := fun f N ↦ f ∈ N) ⟨1, by simp⟩ fun σ _ _ ↦ mul_mem_mul (eval_mem σ))

end TauCeti
