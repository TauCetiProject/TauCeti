/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Extracting polynomials in the coefficients from vanishing linear forms

Let `c (i, σ) : A → K` be functions, indexed by `i ∈ ι` and `σ ∈ S`, that are algebraically
independent over a field `K`, and let `x j σ` be multisets of `a` elements of a `K`-algebra `R`.
If a linear form `L` on `J → R` kills the families
`j ↦ ∏_{i, σ} ∏_{t ∈ x j σ} (1 - c (i, σ) α · t)` for every `α ∈ A`, then it kills
`j ↦ ∏_σ q_σ(x j σ)` for all integer polynomials `q_σ` of total degree at most `|ι|` in the
coefficients `c_0, …, c_{a-1}` of `∏_{t ∈ x j σ} (X - t)`. The functions `α ↦ σ (2 α_i)` on
`(𝓞_E)^ι`, for a number field `E` and its complex embeddings `σ`, are algebraically independent
over `ℂ`.

## Main results

* `TauCeti.algebraicIndependent_embedding_two_mul`: the functions `α ↦ σ (2 α_i)` are
  algebraically independent over `ℂ`.
* `TauCeti.map_prod_esymm_eq_zero`: `L` kills the products of signed elementary symmetric
  functions.
* `TauCeti.aeval_coeff_mem_pow_span_esymm`: a polynomial of total degree at most `d` in the
  coefficients lies in the `d`-th power of the span of the signed elementary symmetric functions.
* `TauCeti.map_prod_aeval_coeff_eq_zero`: the extraction.

## Provenance

Adapted from `New.Variety.algebraicIndependent_embedding_two_mul`,
`New.Variety.linearIndependent_prod_pow_of_algebraicIndependent`,
`New.Variety.map_prod_esymm_eq_zero`, `New.Variety.rootCoeffEval_mem_pow_span_esymm` and
`New.Variety.map_prod_rootCoeffEval_eq_zero` in `src/Lib/General/Combinatorics.lean` of the
community repository `https://github.com/leanprover-community/riemann-hypothesis` at commit
`bc0e48a9c6` (Apache 2.0), which descends from `https://github.com/lsernau/grh-lean`, Copyright
2026 Anthropic, PBC. The source evaluates through `New.Variety.rootCoeffEval`; here the evaluation
at the coefficients is written out with `MvPolynomial.aeval`.
-/

public section

open Polynomial Finset Submodule

namespace TauCeti

variable {a : ℕ} {ι S K R : Type*} [Fintype S] [Field K] [CommRing R] [Algebra K R]

open MvPolynomial NumberField RingOfIntegers Finsupp in
/-- For a number field `E` and a type `ι`, the doubled coordinate functions `α ↦ σ (2 α_i)` on
`(𝓞 E)^ι`, indexed by the pairs `(i, σ)` of an index and a complex embedding, are algebraically
independent over `ℂ`. -/
theorem algebraicIndependent_embedding_two_mul {E : Type*} [Field E] [NumberField E] :
    AlgebraicIndependent ℂ fun (p : ι × (E →+* ℂ)) (α : ι → 𝓞 E) ↦ p.2 (2 * α p.1 : 𝓞 E) := by
  -- Write `α_i` in an integral basis of `𝓞 E`. A relation `P` becomes a polynomial in the
  -- coordinates that vanishes at all natural numbers, hence is zero; the change of variables is
  -- invertible over `ℂ` because the embedded integral basis `b` is a basis of `(E →+* ℂ) → ℂ`.
  refine algebraicIndependent_iff.2 fun P hP ↦ ?_
  let I : Type _ := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  let b : Module.Basis I ℂ ((E →+* ℂ) → ℂ) := canonicalEmbedding.latticeBasis E
  -- `coord (i, σ)` is `σ (2 α_i)` as a linear form in the coordinates of `α_i`.
  let coord : ι × (E →+* ℂ) → MvPolynomial (ι × I) ℂ :=
    fun (i, σ) ↦ 2 • ∑ k : I, .X (i, k) * .C (b k σ)
  have h_nat (z : ι × I → ℕ) :
      MvPolynomial.aeval (fun p ↦ (z p : ℂ)) (MvPolynomial.aeval coord P) = 0 := by
    let α (i : ι) : 𝓞 E := ∑ k : I, (z (i, k) : 𝓞 E) * basis E k
    have hPα : MvPolynomial.aeval (fun p : ι × (E →+* ℂ) ↦ p.2 (2 * α p.1 : 𝓞 E)) P = 0 := by
      simpa [comp_aeval_apply] using congrArg (Pi.evalAlgHom ℂ _ α) hP
    have hb (k : I) (σ : E →+* ℂ) : b k σ = σ (basis E k) := by simp [b, I]
    simpa [comp_aeval_apply, α, hb, coord, two_mul] using hPα
  have h_zero : MvPolynomial.aeval coord P = 0 := by
    refine funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → ℂ))
      (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective) fun x hx ↦ ?_
    choose z hz using fun p : ι × I ↦ hx p (Set.mem_univ p)
    rw [← _root_.funext hz, ← aeval_eq_eval, _root_.map_zero]
    exact h_nat z
  -- To evaluate `P` at `v`, take as coordinates those of `v (i, ·) / 2` in the basis `b`.
  refine MvPolynomial.funext fun v ↦ ?_
  let y (p : ι × I) : ℂ := b.repr (fun σ ↦ v (p.1, σ) / 2) p.2
  have h_coord (p : ι × (E →+* ℂ)) : MvPolynomial.aeval y (coord p) = v p := by
    have h_repr : ∑ k : I, y (p.1, k) * b k p.2 = v p / 2 := by
      simpa [y] using congrFun (b.sum_repr fun σ ↦ v (p.1, σ) / 2) p.2
    simp [coord, two_mul, h_repr]
  simpa [comp_aeval_apply, h_coord] using congrArg (MvPolynomial.aeval y) h_zero

open MvPolynomial Finsupp in
/-- If `c : α → A → K` is algebraically independent over `K`, then the monomials
`pt ↦ ∏ p, c p pt ^ (y p)` indexed by `y : α → Fin (a + 1)` are `K`-linearly independent. -/
private theorem linearIndependent_prod_pow_of_algebraicIndependent {α A : Type*} [Fintype α]
    {c : α → A → K} (hc : AlgebraicIndependent K c) (a : ℕ) :
    LinearIndependent K fun (y : α → Fin a.succ) (pt : A) ↦ ∏ p : α, c p pt ^ (y p).val := by
  let expo (y : α → Fin a.succ) : α →₀ ℕ := equivFunOnFinite.symm (Fin.val ∘ y)
  have h_indep : LinearIndependent K fun y : α → Fin a.succ ↦
      MvPolynomial.aeval c (monomial (expo y) (1 : K)) :=
    ((basisMonomials α K).linearIndependent.map_injOn (MvPolynomial.aeval c).toLinearMap
      hc.injOn).comp expo (equivFunOnFinite.symm.injective.comp Fin.val_injective.comp_left)
  have h_eq : (fun y : α → Fin a.succ ↦ MvPolynomial.aeval c (monomial (expo y) (1 : K))) =
      fun y pt ↦ ∏ p : α, c p pt ^ (y p).val := by
    ext y pt
    simp [expo, MvPolynomial.aeval_monomial]
  exact h_eq ▸ h_indep

/-- If a linear form kills the products of `1 - c (i, σ) α * t` for every `α`, algebraic
independence of the functions `c (i, σ)` forces it to kill each product of signed elementary
symmetric functions. These products are the coefficients of the expanded family. -/
theorem map_prod_esymm_eq_zero [Fintype ι] {A : Type*} {c : ι × S → A → K}
    (hc : AlgebraicIndependent K c) {J : Type*} {x : J → S → Multiset R}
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
    simpa [eval_multiset_prod, sum_range, eval_finsetSum, hx, ← Multiset.pow_smul_esymm] using
      congrArg (Polynomial.eval 1) ((x j σ).map fun t ↦ b • t).prod_X_sub_X_eq_sum_esymm
  have expand (α : A) :
      L (∑ y : ι × S → Fin a.succ, (∏ p, c p α ^ (y p).val) • ∏ p, e p.2 (y p)) = 0 := by
    rw [← hL α]
    refine congrArg L (_root_.funext fun j ↦ ?_)
    simp_rw [← Algebra.smul_def, vieta, ← Fintype.prod_prod_type']
    simp [prod_univ_sum, prod_smul]
  -- The expanded relation is a linear combination of distinct monomials in the `c (i, σ)`.
  refine Fintype.linearIndependent_iff.1
    (linearIndependent_prod_pow_of_algebraicIndependent hc a)
    (fun y ↦ L (∏ p : ι × S, e p.2 (y p))) ?_ y
  ext α
  simpa [mul_comm] using expand α

/-- Evaluating a polynomial of total degree at most `d` at the coefficients of
`∏_{t ∈ x j} (X - t)` gives an element of the `d`-th power of the span of the signed elementary
symmetric functions. The zeroth elementary symmetric function supplies `1`, so monomials of smaller
degree can be padded. -/
theorem aeval_coeff_mem_pow_span_esymm {J : Type*} {x : J → Multiset R}
    (hx : ∀ j : J, Multiset.card (x j) = a) {q : MvPolynomial (Fin a) ℤ} {d : ℕ}
    (h_deg : q.totalDegree ≤ d) :
    (fun j ↦ MvPolynomial.aeval (fun i : Fin a ↦ ((x j).map fun t ↦ X - C t).prod.coeff i) q) ∈
      (span K (.range fun k : Fin a.succ ↦ fun j : J ↦ (-1) ^ k.val * (x j).esymm k)) ^ d := by
  classical
  let e (k : Fin a.succ) (j : J) : R := (-1) ^ k.val * (x j).esymm k
  let M : Submodule K (J → R) := span K (.range e)
  have one_le_M : 1 ≤ M :=
    one_le.2 (subset_span ⟨0, _root_.funext fun j ↦ by simp [e, Multiset.esymm]⟩)
  have eval_eq : (fun j ↦
      MvPolynomial.aeval (fun i : Fin a ↦ ((x j).map fun t ↦ X - C t).prod.coeff i) q) =
      ∑ m ∈ q.support, q.coeff m • ∏ k : Fin a, e k.castSucc.rev ^ m k := by
    ext j
    simp [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂_eq', Multiset.prod_X_sub_C_coeff, hx,
      e]
  change _ ∈ M ^ d
  rw [eval_eq]
  refine sum_mem fun m hm ↦ zsmul_mem ?_ _
  have monomial_mem : ∏ k : Fin a, e k.castSucc.rev ^ m k ∈ M ^ ∑ k, m k := by
    simpa using SetLike.prod_pow_mem_graded (fun l : ℕ ↦ M ^ l) 1
      (fun k : Fin a ↦ e k.castSucc.rev) m (by simp [M, mem_span_of_mem])
  exact pow_le_pow_right one_le_M
    (by simpa [Finsupp.sum_fintype] using (MvPolynomial.le_totalDegree hm).trans h_deg) monomial_mem

/-- **Extraction of polynomials in the coefficients.** Let the functions `c (i, σ) : A → K` be
algebraically independent over `K`, let each polynomial `q σ` have total degree at most `|ι|`, and
let each multiset `x j σ` have `a` elements. If a linear form `L` kills the family
`j ↦ ∏_{i, σ} ∏_{t ∈ x j σ} (1 - c (i, σ) α * t)` for every `α`, then it kills
`j ↦ ∏_σ q σ (c_0, …, c_{a-1})`, where the `c_k` are the coefficients of `∏_{t ∈ x j σ} (X - t)`. -/
theorem map_prod_aeval_coeff_eq_zero [Fintype ι] {A : Type*} {q : S → MvPolynomial (Fin a) ℤ}
    (h_deg : ∀ σ : S, (q σ).totalDegree ≤ Fintype.card ι) {c : ι × S → A → K}
    (hc : AlgebraicIndependent K c) {J : Type*} {x : J → S → Multiset R}
    (hx : ∀ (j : J) (σ : S), Multiset.card (x j σ) = a) (L : (J → R) →ₗ[K] K)
    (hL : ∀ α : A, L (fun j : J ↦
      ∏ i : ι, ∏ σ : S, ((x j σ).map fun t : R ↦ 1 - algebraMap K R (c (i, σ) α) * t).prod) = 0) :
    L (fun j : J ↦ ∏ σ : S,
      MvPolynomial.aeval (fun i : Fin a ↦ ((x j σ).map fun t ↦ X - C t).prod.coeff i) (q σ)) =
        0 := by
  classical
  let e (σ : S) (k : Fin a.succ) (j : J) : R := (-1) ^ k.val * (x j σ).esymm k
  let M (σ : S) : Submodule K (J → R) := span K (.range (e σ))
  -- Coefficient extraction puts the product of the spans in the kernel of `L`.
  have le_ker : ∏ σ : S, ∏ _ : ι, M σ ≤ LinearMap.ker L := by
    rw [← Fintype.prod_prod_type_right' fun (_ : ι) (σ : S) ↦ M σ]
    simpa [M, e, prod_span, span_le, ← Set.image_fintype_prod_pi, ← Set.range_piMap,
      Set.range_subset_iff] using map_prod_esymm_eq_zero hc hx L hL
  -- The degree bound puts each evaluated polynomial in the corresponding power of its span.
  have eval_mem (σ : S) : (fun j ↦ MvPolynomial.aeval
      (fun i : Fin a ↦ ((x j σ).map fun t ↦ X - C t).prod.coeff i) (q σ)) ∈ ∏ _ : ι, M σ := by
    simpa only [M, e, Finset.prod_const, Finset.card_univ] using
      aeval_coeff_mem_pow_span_esymm (K := K) (fun j ↦ hx j σ) (h_deg σ)
  simpa [Finset.prod_fn] using le_ker
    (Finset.prod_hom_rel (r := fun f N ↦ f ∈ N) ⟨1, by simp⟩ fun σ _ _ ↦ mul_mem_mul (eval_mem σ))

end TauCeti
