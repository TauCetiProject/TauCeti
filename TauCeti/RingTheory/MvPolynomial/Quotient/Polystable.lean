/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.Algebra.Homology.TotallyAcyclic.Ext
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.Resolution
public import TauCeti.RingTheory.MvPolynomial.Cartier
public import TauCeti.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import TauCeti.RingTheory.MvPolynomial.Quotient.Basic
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Root stages of a polystable block and their projection-trace duality

For a commutative ring `R`, a nonempty finite type `σ` and `ϖ : R`, the **polystable block**
`TauCeti.PolystableBlock R σ ϖ` is `R[X_i : i ∈ σ] / (∏ i, X_i - ϖ)`. For `n > 0`, substituting
`X_i ↦ X_i ^ n` defines the **root map**
`TauCeti.PolystableBlock.rootMap n ϖ : PolystableBlock R σ (ϖ ^ n) → PolystableBlock R σ ϖ`,
which adjoins `n`-th roots of the coordinates and of the parameter. Its target, regarded as a
module over its source, is the **root stage** `TauCeti.PolystableBlock.RootStage σ n ϖ`.

For nonempty `σ` the block is a free `R`-module, and it is reduced when `R` is. Both are instances
below, deduced from the fact that `∏ X_i` is the leading monomial of the relation. The same fact
shows that the classes of the monomials with some zero exponent are linearly independent over `R`
(`TauCeti.PolystableBlock.linearIndependent_mk_monomial_of_exists_eq_zero`).

The quotient of the block by a nonempty set of coordinates is a polynomial ring over `R ⧸ (ϖ)` in
the other coordinates (`TauCeti.PolystableBlock.quotientSpanXImageEquiv`). The regularity of the
block is in `TauCeti.RingTheory.MvPolynomial.Quotient.Polystable.Regular`.

Every element of the block is represented by monomials whose exponents have minimum zero. Grouping
these exponents by their class modulo `n` and modulo the diagonal `(1, …, 1)` decomposes the root
stage into submodules over the base, and the summand of the trivial class is the image of the base.
The **projection trace**
`TauCeti.PolystableBlock.projectionTrace n ϖ : RootStage σ n ϖ → PolystableBlock R σ (ϖ ^ n)`
is the projection onto that summand: on a monomial with exponent `n • d + (k, …, k)`, `k < n`, it
gives `ϖ ^ k X ^ d` (`TauCeti.PolystableBlock.projectionTrace_toRootStage_mk_monomial`), and it
kills the monomials whose exponents are not congruent to a multiple of the diagonal modulo `n`
(`TauCeti.PolystableBlock.projectionTrace_toRootStage_mk_monomial_eq_zero`). It is linear over the
base and retracts the root map (`TauCeti.PolystableBlock.projectionTrace_toRootStage_rootMap`).

For nonempty `σ` and `n > 0`, the root stage is self-dual over the base through this trace, with
no higher extensions:

* the **projection pairing** `TauCeti.PolystableBlock.projectionPairing`,
  `(x, y) ↦ projectionTrace n ϖ (x y)`, is perfect (its `LinearMap.IsPerfPair` instance): every
  linear functional on the root stage is `projectionTrace n ϖ (x * -)` for a unique `x`;
* `TauCeti.PolystableBlock.subsingleton_ext_rootStage`: `Ext^k (RootStage σ n ϖ, Q) = 0` for every
  `k > 0` and every projective module `Q` over the base, since the root stage is
  Gorenstein-projective (`TauCeti.PolystableBlock.isGorensteinProjective_rootStage`).

The root stage need not be projective over the base, and the base need not be regular: with
`σ = {0, 1}` and `ϖ = 0` the base is the coordinate ring of a node.

With `R = 𝔽_p`, `ϖ = 0` and `n = p ^ m` this is the characteristic-`p` situation of
`TauCeti.RingTheory.MvPolynomial.Quotient.RootTrace`, where the root map is the `m`-fold Frobenius.

## Implementation notes

Write `S = R[X_i]`, `w = ∏ X_i - ϖ ^ n` and `g = ∏ X_i - ϖ`, so that the base is `S/(w)` and the
root stage is `S/(g)`, and let `h = ∑_{i < n} (∏ X_j) ^ i ϖ ^ (n - 1 - i)`, so that
`h g = expand n w`. Along `expand n`, `S` is free over itself (`TauCeti.MvPolynomial.basisExpand`).

* Multiplication by `g` is injective on this free `S`-module, with cokernel the root stage, so
  the root stage is Gorenstein-projective over `S/(w)` by Eisenbud's matrix factorization
  construction
  (`TauCeti.MatrixFactorization.isGorensteinProjective_restrictScalars_quotientMap`).
* On polynomials the projection trace is `f ↦ cartier R n ρ (h f)` with `ρ = (n - 1, …, n - 1)`.
  The top-offset Cartier pairing over `expand n` is perfect
  (`TauCeti.MvPolynomial.exists_eq_cartier_mul`,
  `MvPolynomial.mem_map_expand_of_forall_cartier_mul_mem`), and cancelling the
  non-zero-divisors `g` and `h` transports this to the quotients.

## References

* B. Zavyalov, *Mod-p Poincaré Duality in p-adic Analytic Geometry*, §4.3
  (the projection traces of the root stages of a polystable chart, Definition 4.3.3, and their
  derived duality), [arXiv:2111.01830v3](https://arxiv.org/abs/2111.01830v3). Zavyalov derives
  the duality over `𝒪_C` from the characteristic-`p` case by derived Nakayama; the argument here
  is the direct one sketched above.
* D. Eisenbud, *Homological algebra on a complete intersection, with an application to group
  representations*, Trans. Amer. Math. Soc. **260** (1980), §5.
-/

public section

namespace TauCeti

open _root_.MvPolynomial CategoryTheory

/-- The **polystable block** `R[X_i : i ∈ σ] / (∏ i, X_i - ϖ)`: the coordinate ring of a single
block of a standard polystable chart with parameter `ϖ`. -/
abbrev PolystableBlock (R σ : Type*) [CommRing R] [Fintype σ] (ϖ : R) : Type _ :=
  MvPolynomial σ R ⧸ Ideal.span {∏ i : σ, (X i : MvPolynomial σ R) - C ϖ}

namespace PolystableBlock

variable {R σ : Type*} [CommRing R] [Fintype σ] (n : ℕ) (ϖ : R)

local notation "P" => MvPolynomial σ R
local notation "Φ" a => (∏ i : σ, (X i : MvPolynomial σ R) - C a)
local notation "π" a => Ideal.Quotient.mk (Ideal.span {∏ i : σ, (X i : MvPolynomial σ R) - C a})
local notation "ρ" => (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ n - 1)

private theorem expand_eq_pow_sub_pow :
    expand n (Φ (ϖ ^ n)) = (∏ i : σ, (X i : P)) ^ n - C ϖ ^ n := by
  simp [map_prod, Finset.prod_pow]

private theorem span_le_comap_expand :
    Ideal.span {Φ (ϖ ^ n)} ≤ (Ideal.span {Φ ϖ}).comap (expand n : P →ₐ[R] P) :=
  (Ideal.span_singleton_le_iff_mem _).2 <| Ideal.mem_span_singleton.2 <| by
    rw [RingHom.coe_coe, expand_eq_pow_sub_pow]
    exact sub_dvd_pow_sub_pow _ _ n

/-- The **root map** `X_i ↦ X_i ^ n` from the block with parameter `ϖ ^ n` to the block with
parameter `ϖ`. -/
noncomputable def rootMap : PolystableBlock R σ (ϖ ^ n) →ₐ[R] PolystableBlock R σ ϖ :=
  Ideal.quotientMapₐ _ (expand n) (span_le_comap_expand n ϖ)

/-- The root map substitutes `X_i ^ n` for `X_i` in polynomial representatives. -/
@[simp]
theorem rootMap_mk (f : P) : rootMap n ϖ ((π (ϖ ^ n)) f) = (π ϖ) (expand n f) :=
  (rfl)

variable (σ) in
/-- The **`n`-th root stage** of the block with parameter `ϖ`: the ring
`PolystableBlock R σ ϖ`, regarded as a module over `PolystableBlock R σ (ϖ ^ n)` through
`rootMap n ϖ`. -/
def RootStage (_n : ℕ) (ϖ : R) : Type _ := PolystableBlock R σ ϖ

noncomputable instance : AddCommGroup (RootStage σ n ϖ) :=
  inferInstanceAs (AddCommGroup (PolystableBlock R σ ϖ))

/-- Regard an element of the block as an element of its `n`-th root stage. -/
noncomputable def toRootStage : PolystableBlock R σ ϖ ≃+ RootStage σ n ϖ :=
  AddEquiv.refl _

/-- The root stage is a module over the base through the root map. -/
noncomputable instance : Module (PolystableBlock R σ (ϖ ^ n)) (RootStage σ n ϖ) :=
  letI := Module.compHom (PolystableBlock R σ ϖ) (rootMap (σ := σ) n ϖ).toRingHom
  (toRootStage (σ := σ) n ϖ).symm.module _

/-- The base acts on the root stage by multiplication after the root map. -/
@[simp]
theorem smul_toRootStage (a : PolystableBlock R σ (ϖ ^ n)) (b : PolystableBlock R σ ϖ) :
    a • toRootStage n ϖ b = toRootStage n ϖ (rootMap n ϖ a * b) :=
  (rfl)

/-- Scalars of the coefficient ring act on the root stage through the base. -/
theorem toRootStage_smul (r : R) (b : PolystableBlock R σ ϖ) :
    toRootStage n ϖ (r • b) = algebraMap R (PolystableBlock R σ (ϖ ^ n)) r • toRootStage n ϖ b := by
  rw [smul_toRootStage, AlgHom.commutes, ← Algebra.smul_def]

/-- The product of the coordinates is the parameter in the block. -/
theorem mk_prod_X : (π ϖ) (∏ i : σ, (X i : P)) = (π ϖ) (C ϖ) :=
  Ideal.Quotient.eq.2 (Ideal.subset_span rfl)

/-! ### Quotients by coordinates -/

section QuotientSpanXImage

variable {ϖ} {s : Set σ}

/-- Modulo a coordinate, the relation of the block becomes `ϖ = 0`. -/
private theorem span_sup_span_X_image (hs : s.Nonempty) :
    Ideal.span {Φ ϖ} ⊔ Ideal.span (X '' s) = Ideal.span (X '' s) ⊔ Ideal.span {C ϖ} := by
  obtain ⟨i, hi⟩ := hs
  have hprod : ∏ i : σ, (X i : P) ∈ Ideal.span (X '' s) :=
    Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      (Ideal.subset_span (Set.mem_image_of_mem _ hi))
  rw [sup_comm]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    rw [Ideal.span_singleton_le_iff_mem]
  · exact sub_mem (Ideal.mem_sup_left hprod)
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  · exact (Submodule.sub_mem_iff_right _ (Ideal.mem_sup_left hprod)).1
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

omit [Fintype σ] in
/-- Discarding the coordinates in `s` maps the ideal generated by `ϖ` to the ideal generated by
`ϖ`. -/
private theorem map_C_span_singleton :
    (Ideal.span {ϖ}).map (C : R →+* MvPolynomial {i // i ∉ s} R) =
      ((Ideal.span {C ϖ}).map (Ideal.Quotient.mk (Ideal.span (X '' s)))).map
        (MvPolynomial.quotientSpanXImageEquiv R s : _ →+* _) := by
  simp [Ideal.map_span, MvPolynomial.quotientSpanXImageEquiv_mk]

/-- **Quotients of a polystable block by coordinates.** The quotient of the block
`R[X_i : i ∈ σ] / (∏ i, X_i - ϖ)` by the coordinates in a nonempty set `s` is the polynomial ring
over `R ⧸ (ϖ)` in the remaining coordinates. For `s = {i}` this is the coordinate ring of the
closed subscheme `X_i = 0`. -/
noncomputable def quotientSpanXImageEquiv (hs : s.Nonempty) :
    (PolystableBlock R σ ϖ ⧸ Ideal.span ((fun i ↦ (π ϖ) (X i)) '' s)) ≃ₐ[R]
      MvPolynomial {i : σ // i ∉ s} (R ⧸ Ideal.span {ϖ}) :=
  (Ideal.quotientEquivAlgOfEq R (by rw [Ideal.map_span, Set.image_image])).trans <|
  (DoubleQuot.quotQuotEquivQuotSupₐ R (Ideal.span {Φ ϖ}) (Ideal.span (X '' s))).trans <|
  (Ideal.quotientEquivAlgOfEq R (span_sup_span_X_image hs)).trans <|
  (DoubleQuot.quotQuotEquivQuotSupₐ R (Ideal.span (X '' s)) (Ideal.span {C ϖ})).symm.trans <|
  (Ideal.quotientEquivAlg _ _ (MvPolynomial.quotientSpanXImageEquiv R s) map_C_span_singleton).trans
    (quotientEquivQuotientMvPolynomial (Ideal.span {ϖ})).symm

/-- On a representative polynomial, `quotientSpanXImageEquiv` discards the variables in `s` and
reduces the coefficients modulo `ϖ`. -/
-- Not `@[simp]`, like `MvPolynomial.quotientSpanXImageEquiv_mk`.
theorem quotientSpanXImageEquiv_mk_mk (hs : s.Nonempty) (p : P) :
    quotientSpanXImageEquiv hs (Ideal.Quotient.mk _ ((π ϖ) p)) =
      map (Ideal.Quotient.mk _) (killCompl (Subtype.val_injective (p := (· ∉ s))) p) := by
  simp only [quotientSpanXImageEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    DoubleQuot.coe_quotQuotEquivQuotSupₐ, DoubleQuot.coe_quotQuotEquivQuotSupₐ_symm]
  rw [← RingHom.comp_apply, ← DoubleQuot.quotQuotMk, DoubleQuot.quotQuotEquivQuotSup_quotQuotMk,
    Ideal.quotientEquivAlgOfEq_mk, DoubleQuot.quotQuotEquivQuotSup_symm_quotQuotMk,
    DoubleQuot.quotQuotMk, RingHom.comp_apply, Ideal.quotientEquivAlg_mk,
    MvPolynomial.quotientSpanXImageEquiv_mk, quotientEquivQuotientMvPolynomial_symm_mk]

/-- A coordinate outside `s` maps to the corresponding variable. -/
@[simp]
theorem quotientSpanXImageEquiv_mk_mk_X_of_notMem (hs : s.Nonempty) {i : σ} (hi : i ∉ s) :
    quotientSpanXImageEquiv hs (Ideal.Quotient.mk _ ((π ϖ) (X i))) = X ⟨i, hi⟩ := by
  rw [quotientSpanXImageEquiv_mk_mk, ← MvPolynomial.quotientSpanXImageEquiv_mk,
    MvPolynomial.quotientSpanXImageEquiv_mk_X_of_notMem hi, map_X]

/-- A coordinate in `s` maps to zero. -/
@[simp]
theorem quotientSpanXImageEquiv_mk_mk_X_of_mem (hs : s.Nonempty) {i : σ} (hi : i ∈ s) :
    quotientSpanXImageEquiv hs (Ideal.Quotient.mk _ ((π ϖ) (X i))) = 0 := by
  rw [quotientSpanXImageEquiv_mk_mk, ← MvPolynomial.quotientSpanXImageEquiv_mk,
    MvPolynomial.quotientSpanXImageEquiv_mk_X_of_mem hi, map_zero]

/-- The inverse of `quotientSpanXImageEquiv` sends the reduction modulo `ϖ` of a polynomial in the
remaining variables to its class. -/
theorem quotientSpanXImageEquiv_symm_map_mk (hs : s.Nonempty) (q : MvPolynomial {i // i ∉ s} R) :
    (quotientSpanXImageEquiv (ϖ := ϖ) hs).symm (map (Ideal.Quotient.mk _) q) =
      Ideal.Quotient.mk _ ((π ϖ) (rename Subtype.val q)) := by
  rw [AlgEquiv.symm_apply_eq, quotientSpanXImageEquiv_mk_mk,
    killCompl_rename_app Subtype.val_injective]

/-- The inverse of `quotientSpanXImageEquiv` sends a variable to the class of the corresponding
coordinate. -/
@[simp]
theorem quotientSpanXImageEquiv_symm_X (hs : s.Nonempty) (i : {i // i ∉ s}) :
    (quotientSpanXImageEquiv (ϖ := ϖ) hs).symm (X i) =
      Ideal.Quotient.mk _ ((π ϖ) (X i.val)) := by
  rw [AlgEquiv.symm_apply_eq, quotientSpanXImageEquiv_mk_mk_X_of_notMem hs i.property]

end QuotientSpanXImage

/-! ### Freeness and reducedness -/

/-- For the lexicographic order the leading term of `∏ X_i - ϖ` is the squarefree monomial
`∏ X_i`, so this relation is a Gröbner basis. -/
private theorem isGroebnerBasis_lex [LinearOrder σ] [Nonempty σ] [Nontrivial R] :
    MonomialOrder.lex.IsGroebnerBasis {Φ ϖ} (Ideal.span {Φ ϖ}) ∧
      MonomialOrder.lex.Monic (Φ ϖ) ∧
        MonomialOrder.lex.degree (Φ ϖ) = Finsupp.equivFunOnFinite.symm fun _ ↦ 1 := by
  have hprod : (∏ i : σ, X i : P) = monomial (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) 1 := by
    simpa using prod_X_pow_eq_monomial_equivFunOnFinite_symm (R := R) (σ := σ) 1
  have hdeg : MonomialOrder.lex.degree (∏ i : σ, X i : P) =
      Finsupp.equivFunOnFinite.symm fun _ ↦ 1 := by
    classical rw [hprod, MonomialOrder.degree_monomial, ite_eq_right one_ne_zero]
  have hlt : MonomialOrder.lex.toSyn (MonomialOrder.lex.degree (C ϖ : P)) <
      MonomialOrder.lex.toSyn (MonomialOrder.lex.degree (∏ i : σ, X i : P)) := by
    rw [MonomialOrder.degree_C, map_zero, MonomialOrder.toSyn_lt_iff_ne_zero, hdeg, ne_eq,
      EmbeddingLike.map_eq_zero_iff]
    exact fun h ↦ by simpa using DFunLike.congr_fun h (Classical.arbitrary σ)
  have hmonic : MonomialOrder.lex.Monic (Φ ϖ) := by
    rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff_sub_of_lt hlt, hprod]
    exact MonomialOrder.monic_monomial_one
  refine ⟨MonomialOrder.isGroebnerBasis_singleton ?_, hmonic, ?_⟩
  · rw [hmonic.leadingCoeff_eq_one]
    exact one_mem _
  · rw [MonomialOrder.degree_sub_of_lt hlt, hdeg]

/-- The block in at least one variable is free over the coefficient ring. -/
instance [Nonempty σ] : Module.Free R (PolystableBlock R σ ϖ) := by
  cases subsingleton_or_nontrivial R
  · infer_instance
  · let : LinearOrder σ := .lift' _ (Fintype.equivFin σ).injective
    obtain ⟨hG, hmonic, -⟩ := isGroebnerBasis_lex (σ := σ) ϖ
    refine .of_basis (hG.basisQuotient ?_)
    rintro _ rfl -
    simp [hmonic.leadingCoeff_eq_one]

/-- The block in at least one variable over a reduced ring is reduced. -/
instance [Nonempty σ] [IsReduced R] : IsReduced (PolystableBlock R σ ϖ) := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (PolystableBlock R σ ϖ)
    infer_instance
  · let : LinearOrder σ := .lift' _ (Fintype.equivFin σ).injective
    obtain ⟨hG, hmonic, hdeg⟩ := isGroebnerBasis_lex (σ := σ) ϖ
    refine (Ideal.isRadical_iff_quotient_reduced _).1 (hG.isRadical ?_ ?_)
    · rintro _ rfl -
      simp [hmonic.leadingCoeff_eq_one]
    · rintro _ rfl - i
      simp [hdeg]

/-- **The normalized monomials are linearly independent.** In the block, the classes of the
monomials with some zero exponent are linearly independent over the coefficient ring. -/
theorem linearIndependent_mk_monomial_of_exists_eq_zero :
    LinearIndependent R fun d : {d : σ →₀ ℕ // ∃ i, d i = 0} ↦ (π ϖ) (monomial (d : σ →₀ ℕ) 1) := by
  cases isEmpty_or_nonempty σ
  · -- Without coordinates no exponent vector has a zero entry.
    have : IsEmpty {d : σ →₀ ℕ // ∃ i, d i = 0} := ⟨fun ⟨_, i, _⟩ ↦ isEmptyElim i⟩
    exact linearIndependent_empty_type
  cases subsingleton_or_nontrivial R
  · exact linearIndependent_of_subsingleton
  let : LinearOrder σ := .lift' _ (Fintype.equivFin σ).injective
  obtain ⟨hG, hmonic, hdeg⟩ := isGroebnerBasis_lex (σ := σ) ϖ
  have hunit : ∀ g ∈ ({Φ ϖ} : Set P), g ≠ 0 → IsUnit (MonomialOrder.lex.leadingCoeff g) := by
    rintro _ rfl -
    simp [hmonic.leadingCoeff_eq_one]
  -- The standard monomials are the exponents not above `(1, …, 1)`: those with a zero entry.
  have hstd (d : σ →₀ ℕ) (hd : ∃ i, d i = 0) :
      d ∈ MonomialOrder.lex.standardMonomials (Ideal.span {Φ ϖ}) := by
    obtain ⟨i, hi⟩ := hd
    rw [hG.mem_standardMonomials_iff]
    rintro _ rfl - hle
    simpa [hdeg, hi] using hle i
  have := (hG.basisQuotient hunit).linearIndependent.comp
    (fun d : {d : σ →₀ ℕ // ∃ i, d i = 0} ↦ ⟨d, hstd d d.property⟩)
    fun d e h ↦ Subtype.ext (congrArg Subtype.val h :)
  simpa [Function.comp_def] using this

/-! ### The projection trace -/

section Trace

/-- The cofactor `h = ∑_{i < n} (∏ X_j) ^ i ϖ ^ (n - 1 - i)`, with `h g = expand n w`. -/
private noncomputable def cofactor : P :=
  ∑ i ∈ Finset.range n, (∏ j : σ, (X j : P)) ^ i * C ϖ ^ (n - 1 - i)

private theorem cofactor_mul : cofactor n ϖ * (Φ ϖ) = expand n (Φ (ϖ ^ n)) := by
  rw [expand_eq_pow_sub_pow, cofactor, geom_sum₂_mul]

/-- The ideal generated by `expand n w` is generated by `h g`. -/
private theorem map_expand_span : (Ideal.span {Φ (ϖ ^ n)}).map
    (expand n : P →ₐ[R] P).toRingHom = Ideal.span {cofactor n ϖ * (Φ ϖ)} := by
  rw [Ideal.map_span, Set.image_singleton, cofactor_mul, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]

variable [NeZero n]

/-- The trace on polynomial representatives: the Cartier components at the diagonal offsets
`(k, …, k)`, `k < n`, weighted by `ϖ ^ k`. -/
private noncomputable def polyTrace : P →ₗ[R] P :=
  ∑ k ∈ Finset.range n, ϖ ^ k • cartier R n (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ k)

private theorem polyTrace_apply (f : P) :
    polyTrace n ϖ f = ∑ k ∈ Finset.range n,
      ϖ ^ k • cartier R n (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ k) f := by
  simp [polyTrace]

/-- The polynomial trace is the top-offset Cartier operator after multiplication by the
cofactor. -/
private theorem cartier_cofactor_mul (f : P) :
    cartier R n ρ (cofactor n ϖ * f) = polyTrace n ϖ f := by
  rw [polyTrace_apply, ← Finset.sum_range_reflect]
  simp only [cofactor, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : i < n := Finset.mem_range.1 hi
  -- Multiplying by `(∏ X_j) ^ i` shifts the top offset down to `(n - 1 - i, …, n - 1 - i)`.
  have hexp : (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ i) =
      ρ - Finsupp.equivFunOnFinite.symm fun _ : σ ↦ n - 1 - i := by
    ext
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_tsub, Pi.sub_apply]
    omega
  have hle : (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ n - 1 - i) ≤ ρ := fun _ ↦ by
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    omega
  rw [prod_X_pow_eq_monomial_equivFunOnFinite_symm, hexp, ← map_pow, mul_assoc, C_mul',
    mul_smul_comm]
  simp [cartier_monomial_tsub_mul _ hle]

private theorem polyTrace_expand_mul (a f : P) :
    polyTrace n ϖ (expand n a * f) = a * polyTrace n ϖ f := by
  rw [← cartier_cofactor_mul, ← cartier_cofactor_mul, mul_left_comm,
    cartier_expand_mul (Finsupp.equivFunOnFinite_symm_sub_one_lt (NeZero.ne n))]

private theorem polyTrace_mul_mem (f : P) :
    polyTrace n ϖ ((Φ ϖ) * f) ∈ Ideal.span {Φ (ϖ ^ n)} := by
  rw [← cartier_cofactor_mul, ← mul_assoc, cofactor_mul,
    cartier_expand_mul (Finsupp.equivFunOnFinite_symm_sub_one_lt (NeZero.ne n))]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- The class of the polynomial trace of a representative depends only on its class. -/
private theorem mk_polyTrace_eq_of_mk_eq {f f' : P} (h : (π ϖ) f = (π ϖ) f') :
    (π (ϖ ^ n)) (polyTrace n ϖ f) = (π (ϖ ^ n)) (polyTrace n ϖ f') := by
  rw [Ideal.Quotient.eq] at h ⊢
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 h
  rw [← map_sub, ← hu, mul_comm]
  exact polyTrace_mul_mem n ϖ u

/-- The trace on the quotients, evaluated on a chosen polynomial representative. -/
private noncomputable def quotTrace (x : PolystableBlock R σ ϖ) : PolystableBlock R σ (ϖ ^ n) :=
  (π (ϖ ^ n)) (polyTrace n ϖ (Function.surjInv Ideal.Quotient.mk_surjective x))

private theorem quotTrace_mk (f : P) :
    quotTrace n ϖ ((π ϖ) f) = (π (ϖ ^ n)) (polyTrace n ϖ f) :=
  mk_polyTrace_eq_of_mk_eq n ϖ (Function.surjInv_eq _ _)

/-- The **projection trace** of the `n`-th root stage onto the base: the projection onto the
summand of the monomials whose exponents are congruent to a multiple of the diagonal modulo `n`,
followed by the identification of that summand with the base
(`TauCeti.PolystableBlock.projectionTrace_toRootStage_mk_monomial`). -/
noncomputable def projectionTrace :
    RootStage σ n ϖ →ₗ[PolystableBlock R σ (ϖ ^ n)] PolystableBlock R σ (ϖ ^ n) where
  toFun x := quotTrace n ϖ ((toRootStage n ϖ).symm x)
  map_add' x y := by
    obtain ⟨a, rfl⟩ := (toRootStage n ϖ).surjective x
    obtain ⟨b, rfl⟩ := (toRootStage n ϖ).surjective y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    simp only [← map_add, AddEquiv.symm_apply_apply, quotTrace_mk]
  map_smul' a x := by
    obtain ⟨b, rfl⟩ := (toRootStage n ϖ).surjective x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    simp [← map_mul, quotTrace_mk, polyTrace_expand_mul]

/-- On a polynomial representative the projection trace sums the Cartier components at the
diagonal offsets `(k, …, k)`, `k < n`, weighted by `ϖ ^ k`. -/
theorem projectionTrace_toRootStage_mk (f : P) :
    projectionTrace n ϖ (toRootStage n ϖ ((π ϖ) f)) =
      (π (ϖ ^ n)) (∑ k ∈ Finset.range n,
        ϖ ^ k • cartier R n (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ k) f) := by
  rw [← polyTrace_apply, ← quotTrace_mk]
  exact congrArg (quotTrace n ϖ) ((toRootStage n ϖ).symm_apply_apply _)

private theorem projectionTrace_toRootStage_mk_eq_cartier (f : P) :
    projectionTrace n ϖ (toRootStage n ϖ ((π ϖ) f)) =
      (π (ϖ ^ n)) (cartier R n ρ (cofactor n ϖ * f)) := by
  rw [projectionTrace_toRootStage_mk, ← polyTrace_apply, cartier_cofactor_mul]

/-- **The projection trace on monomials.** On the monomial with exponent `n • d + (k, …, k)`,
`k < n`, the projection trace removes the diagonal part `(k, …, k)` of the exponent at the cost
of the factor `ϖ ^ k` and divides the rest by `n`. -/
@[simp]
theorem projectionTrace_toRootStage_mk_monomial [Nonempty σ] (d : σ →₀ ℕ) {k : ℕ} (hk : k < n)
    (c : R) :
    projectionTrace n ϖ (toRootStage n ϖ ((π ϖ)
        (monomial (n • d + Finsupp.equivFunOnFinite.symm fun _ : σ ↦ k) c))) =
      (π (ϖ ^ n)) (monomial d (ϖ ^ k * c)) := by
  classical
  have hdiag (j : ℕ) : (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ k) =
      (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ j) ↔ k = j :=
    Finsupp.equivFunOnFinite.symm.injective.eq_iff.trans Function.const_inj
  rw [projectionTrace_toRootStage_mk, Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk)]
  · rw [MvPolynomial.cartier_monomial_nsmul_add (fun _ ↦ by simpa using hk)
      (fun _ ↦ by simpa using hk), ite_eq_left rfl, smul_monomial, smul_eq_mul]
  · intro j hj hjk
    rw [MvPolynomial.cartier_monomial_nsmul_add (fun _ ↦ by simpa using Finset.mem_range.1 hj)
      (fun _ ↦ by simpa using hk), ite_eq_right (by rw [hdiag]; exact hjk.symm), smul_zero]

/-- **The projection trace kills the nontrivial classes.** A monomial whose exponent is
`n • d + r`, with every entry of `r` below `n` and `r` not constant, has projection trace zero. -/
theorem projectionTrace_toRootStage_mk_monomial_eq_zero (d : σ →₀ ℕ) {r : σ →₀ ℕ}
    (hr : ∀ i, r i < n) (hne : ∀ k, r ≠ Finsupp.equivFunOnFinite.symm fun _ : σ ↦ k) (c : R) :
    projectionTrace n ϖ (toRootStage n ϖ ((π ϖ) (monomial (n • d + r) c))) = 0 := by
  classical
  rw [projectionTrace_toRootStage_mk]
  refine (congrArg _ (Finset.sum_eq_zero fun j hj ↦ ?_)).trans (map_zero _)
  rw [MvPolynomial.cartier_monomial_nsmul_add (fun _ ↦ by simpa using Finset.mem_range.1 hj) hr,
    ite_eq_right (hne j), smul_zero]

/-- The projection trace sends `1` to `1`. -/
@[simp]
theorem projectionTrace_toRootStage_one [Nonempty σ] :
    projectionTrace n ϖ (toRootStage n ϖ (1 : PolystableBlock R σ ϖ)) = 1 := by
  have h := projectionTrace_toRootStage_mk_monomial n ϖ (σ := σ) 0 (Nat.pos_of_neZero n) 1
  simp only [smul_zero, zero_add, pow_zero, mul_one] at h
  rwa [show (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ 0) = 0 by ext; simp, monomial_zero',
    C_1, map_one] at h

/-- **The projection trace retracts the root map.** -/
@[simp]
theorem projectionTrace_toRootStage_rootMap [Nonempty σ] (a : PolystableBlock R σ (ϖ ^ n)) :
    projectionTrace n ϖ (toRootStage n ϖ (rootMap n ϖ a)) = a := by
  rw [← mul_one (rootMap n ϖ a), ← smul_toRootStage, LinearMap.map_smul,
    projectionTrace_toRootStage_one, smul_eq_mul, mul_one]

/-! ### The projection pairing -/

/-- The **projection pairing** `(x, y) ↦ projectionTrace n ϖ (x y)` on the `n`-th root stage. -/
noncomputable def projectionPairing :
    RootStage σ n ϖ →ₗ[PolystableBlock R σ (ϖ ^ n)] RootStage σ n ϖ →ₗ[PolystableBlock R σ (ϖ ^ n)]
      PolystableBlock R σ (ϖ ^ n) :=
  LinearMap.mk₂ _
    (fun x y ↦ projectionTrace n ϖ
      (toRootStage n ϖ ((toRootStage n ϖ).symm x * (toRootStage n ϖ).symm y)))
    (fun x x' y ↦ by rw [map_add, add_mul, map_add, map_add])
    (fun a x y ↦ by
      obtain ⟨b, rfl⟩ := (toRootStage n ϖ).surjective x
      rw [smul_toRootStage, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, mul_assoc,
        ← smul_toRootStage, LinearMap.map_smul])
    (fun x y y' ↦ by rw [map_add, mul_add, map_add, map_add])
    (fun a x y ↦ by
      obtain ⟨b, rfl⟩ := (toRootStage n ϖ).surjective y
      rw [smul_toRootStage, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
        mul_left_comm, ← smul_toRootStage, LinearMap.map_smul])

/-- The projection pairing multiplies the underlying classes and applies the projection
trace. -/
@[simp]
theorem projectionPairing_toRootStage (a b : PolystableBlock R σ ϖ) :
    projectionPairing n ϖ (toRootStage n ϖ a) (toRootStage n ϖ b) =
      projectionTrace n ϖ (toRootStage n ϖ (a * b)) := by
  simp only [projectionPairing, LinearMap.mk₂_apply, AddEquiv.symm_apply_apply]

/-- The projection pairing is symmetric. -/
@[simp]
theorem projectionPairing_flip :
    (projectionPairing (σ := σ) n ϖ).flip = projectionPairing n ϖ := by
  ext x y
  obtain ⟨a, rfl⟩ := (toRootStage n ϖ).surjective x
  obtain ⟨b, rfl⟩ := (toRootStage n ϖ).surjective y
  rw [LinearMap.flip_apply, projectionPairing_toRootStage, projectionPairing_toRootStage,
    mul_comm]

/-- The projection pairing is symmetric, elementwise. -/
theorem projectionPairing_comm (x y : RootStage σ n ϖ) :
    projectionPairing n ϖ x y = projectionPairing n ϖ y x := by
  rw [← LinearMap.flip_apply (projectionPairing n ϖ) x y, projectionPairing_flip]

variable [Nonempty σ]

private theorem cofactor_mem_nonZeroDivisors : cofactor n ϖ ∈ nonZeroDivisors P := by
  have h : cofactor n ϖ * (Φ ϖ) ∈ nonZeroDivisors P := by
    rw [cofactor_mul, expand_eq_pow_sub_pow, ← map_pow]
    exact prod_X_pow_sub_C_mem_nonZeroDivisors (NeZero.ne n) _
  exact (mul_mem_nonZeroDivisors.1 h).1

private theorem projectionPairing_injective :
    Function.Injective (projectionPairing (σ := σ) n ϖ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := (toRootStage n ϖ).surjective x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  -- Every top-offset Cartier test of `h f` lies in `(w)`, so `h f` lies in `(h g)`.
  have hmem : cofactor n ϖ * f ∈ Ideal.span {cofactor n ϖ * (Φ ϖ)} := by
    rw [← map_expand_span]
    refine mem_map_expand_of_forall_cartier_mul_mem _ _ fun g ↦ ?_
    have hg := LinearMap.congr_fun hx (toRootStage n ϖ ((π ϖ) g))
    rwa [projectionPairing_toRootStage, ← map_mul, projectionTrace_toRootStage_mk_eq_cartier,
      LinearMap.zero_apply, Ideal.Quotient.eq_zero_iff_mem, ← mul_assoc] at hg
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hmem
  have hf : f = (Φ ϖ) * u :=
    (isRegular_iff_mem_nonZeroDivisors.2 (cofactor_mem_nonZeroDivisors n ϖ)).left
      (show cofactor n ϖ * f = cofactor n ϖ * ((Φ ϖ) * u) by rw [← hu]; ring)
  rw [hf, Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), map_zero]

private theorem projectionPairing_surjective :
    Function.Surjective (projectionPairing (σ := σ) n ϖ) := by
  intro φ
  -- On polynomial representatives `φ` is linear along `expand n`, which acts through the root map.
  obtain ⟨F, hF⟩ := MvPolynomial.exists_eq_cartier_mul (n := n) Ideal.Quotient.mk_surjective
    ((φ.toAddMonoidHom.comp (toRootStage n ϖ).toAddMonoidHom).comp (π ϖ).toAddMonoidHom)
    fun a g ↦ by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
        AddEquiv.coe_toAddMonoidHom, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
      rw [map_mul, ← rootMap_mk, ← smul_toRootStage, LinearMap.map_smul, smul_eq_mul]
  replace hF (g : P) : (π (ϖ ^ n)) (cartier R n ρ (F * g)) = φ (toRootStage n ϖ ((π ϖ) g)) :=
    (hF g).symm
  -- The functional kills `g`, so every top-offset Cartier test of `F g` lies in `(w)`, and
  -- `F g` lies in `(h g)`.
  have hmem : F * (Φ ϖ) ∈ Ideal.span {cofactor n ϖ * (Φ ϖ)} := by
    rw [← map_expand_span]
    refine mem_map_expand_of_forall_cartier_mul_mem _ _ fun g ↦ ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, mul_assoc, hF, map_mul,
      Ideal.Quotient.mk_singleton_self, zero_mul, map_zero, map_zero]
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hmem
  have hFu : F = cofactor n ϖ * u :=
    (isRegular_iff_mem_nonZeroDivisors.2 (prod_X_sub_C_mem_nonZeroDivisors (σ := σ) ϖ)).right
      (show F * (Φ ϖ) = cofactor n ϖ * u * (Φ ϖ) by rw [← hu]; ring)
  refine ⟨toRootStage n ϖ ((π ϖ) u), LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (toRootStage n ϖ).surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [projectionPairing_toRootStage, ← map_mul, projectionTrace_toRootStage_mk_eq_cartier, ← hF,
    hFu, mul_assoc]

/-- **The projection pairing is perfect.** Every linear functional on the `n`-th root stage of
a polystable block in at least one variable is `y ↦ projectionTrace n ϖ (x y)` for exactly one
`x`. -/
instance : (projectionPairing (σ := σ) n ϖ).IsPerfPair where
  bijective_left := ⟨projectionPairing_injective n ϖ, projectionPairing_surjective n ϖ⟩
  bijective_right := by
    rw [projectionPairing_flip]
    exact ⟨projectionPairing_injective n ϖ, projectionPairing_surjective n ϖ⟩

end Trace

/-! ### Higher extensions -/

section Ext

variable [NeZero n] [Nonempty σ]

/-- The root stage is the cokernel of a matrix factorization; as a module over the block with
parameter `ϖ ^ n`, it is Gorenstein-projective. -/
theorem isGorensteinProjective_rootStage :
    IsGorensteinProjective (PolystableBlock R σ (ϖ ^ n))
      (ModuleCat.of (PolystableBlock R σ (ϖ ^ n)) (RootStage σ n ϖ)) := by
  -- Regard `P` as a `P`-algebra through `expand n`. These local instances intentionally shadow
  -- `Algebra.id` and `Semiring.toModule` for the rest of the proof, so that every instance argument
  -- of `isGorensteinProjective_restrictScalars_quotientMap` below, and `algebraMap P P` in `hle`,
  -- refer to `expand n`; the identity structure is never used here.
  let alg : Algebra P P := (expand n : P →ₐ[R] P).toRingHom.toAlgebra
  let : Module P P := alg.toModule
  have : Finite (σ →₀ Fin n) := Finite.of_equiv _ Finsupp.equivFunOnFinite.symm
  have : Module.Free P P := Module.Free.of_basis (MvPolynomial.basisExpand σ R n)
  have : Module.Finite P P := Module.Finite.of_basis (MvPolynomial.basisExpand σ R n)
  have hle : Ideal.span {Φ (ϖ ^ n)} ≤ (Ideal.span {Φ ϖ}).comap (algebraMap P P) :=
    span_le_comap_expand n ϖ
  have hX := MatrixFactorization.isGorensteinProjective_restrictScalars_quotientMap
    (prod_X_sub_C_mem_nonZeroDivisors _) (prod_X_sub_C_mem_nonZeroDivisors ϖ) hle
  -- Both modules are the block with parameter `ϖ`, on which the base acts through `expand n`.
  let X := (ModuleCat.restrictScalars (Ideal.quotientMap _ (algebraMap P P) hle)).obj
    (ModuleCat.of (PolystableBlock R σ ϖ) (PolystableBlock R σ ϖ))
  let e : X ≃ₗ[PolystableBlock R σ (ϖ ^ n)] RootStage σ n ϖ :=
    { toFun := toRootStage n ϖ
      invFun := (toRootStage n ϖ).symm
      left_inv := (toRootStage n ϖ).symm_apply_apply
      right_inv := (toRootStage n ϖ).apply_symm_apply
      map_add' := map_add (toRootStage n ϖ)
      -- Both actions of the class of `f` multiply by the class of `expand n f`.
      map_smul' := fun a x ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
        rfl }
  exact (IsGorensteinProjective _).prop_of_iso e.toModuleIso hX

/-- **The root stage has no higher extensions by projectives.** For every projective module `Q`
over the block with parameter `ϖ ^ n` and every `k > 0`, `Ext^k (RootStage σ n ϖ, Q) = 0`. With
`Q` the base itself, this is the vanishing of the higher cohomology of
`RHom (RootStage σ n ϖ, PolystableBlock R σ (ϖ ^ n))`. -/
theorem subsingleton_ext_rootStage (Q : ModuleCat (PolystableBlock R σ (ϖ ^ n)))
    [Module.Projective (PolystableBlock R σ (ϖ ^ n)) Q] {k : ℕ} (hk : 0 < k) :
    Subsingleton (Abelian.Ext
      (ModuleCat.of (PolystableBlock R σ (ϖ ^ n)) (RootStage σ n ϖ)) Q k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact subsingleton_of_forall_eq 0 ((isGorensteinProjective_rootStage n ϖ).ext_eq_zero Q)

end Ext

end PolystableBlock

end TauCeti
