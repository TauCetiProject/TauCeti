/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import TauCeti.Algebra.MvPolynomial.Variables
public import TauCeti.Data.Finsupp.MonomialOrder.Refinement
public import TauCeti.Data.Finsupp.Weight
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
import TauCeti.Data.Finsupp.MonomialOrder.Basic

/-!
# Leading monomials for a monomial order

This file collects facts about leading monomials of multivariate polynomials for a monomial order
`m` on `σ →₀ ℕ`: comparisons of degrees with their `WithBot` forms, the degree of a monomial
multiple, the cancellation of leading terms by an S-polynomial, the behaviour of leading data
under a change of coefficients, leading data of the weighted homogeneous component containing
the leading monomial, the top weighted part of a binomial lifted by terms of lower weight, leading
data of renamed polynomials and of polynomials placed in one variable, elimination orders and the
lexicographic ones among them, agreement of leading exponents under two monomial orders, leading
data for nonnegative weight refinements,
normalization to leading coefficient one over a semifield, leading exponents and coefficients of
substitutions of polynomial families, cancellation of substituted monic binomials, and algebraic
independence from leading monomials.

The product `X^a * b`, normalized to leading coefficient one when `b` has a unit leading
coefficient, differs from another such product of the same degree by a monomial multiple of
their S-polynomial. This is the cancellation of leading terms behind Buchberger's criterion.

Let `cᵢ` be a family of polynomials over a commutative ring whose leading coefficients are
non-zero-divisors and whose leading-exponent map `w ↦ ∑ i, w i • m.degree (c i)` is injective.
Then the images of distinct monomials under `Xᵢ ↦ cᵢ` have distinct leading exponents, and the
non-zero-divisor leading coefficients prevent the top term from vanishing, so the `cᵢ` are
algebraically independent
(`MonomialOrder.algebraicIndependent_of_injective_linearCombination_degree`). In particular, over
a ring without zero divisors, polynomials `yᵢ` (`i ∈ σ`) with leading monomial `Xᵢ` are
algebraically independent (`MonomialOrder.algebraicIndependent_of_degree_eq_single`). This is the
triangularity argument for a family such as `yₙ = cₙ Xₙ + qₙ(X₁, …, Xₙ₋₁)` with `cₙ ≠ 0`, ordered
lexicographically with the variables of larger index more significant, as for the images of the
generators of the Lazard ring in a polynomial ring.

## Main results

* `MonomialOrder.degree_eq_iff_forall_le`, `MonomialOrder.degree_eq_of_forall_mem_lt`: comparisons
  preserving the leading exponent, including strict comparisons on a set containing the support.
* `MonomialOrder.degree_eq_of_support_subset`: a polynomial whose support lies in that of `f` and
  contains the leading exponent of `f` has the same leading exponent.
* `MonomialOrder.leadingCoeff_eq_of_degree_eq`, `MonomialOrder.leadingTerm_eq_of_degree_eq`,
  `MonomialOrder.sPolynomial_eq_of_degree_eq`: orders agreeing on leading exponents also agree
  on the corresponding leading coefficients, leading terms and S-polynomials.
* `MonomialOrder.toWithBotSyn_withBotDegree_le_toSyn_degree`,
  `MonomialOrder.toWithBotSyn_withBotDegree_add_of_ne`,
  `MonomialOrder.toWithBotSyn_withBotDegree_sub_of_ne`: comparison of `WithBot` degree with
  `degree`, and the `WithBot` degree of a sum or difference of distinct `WithBot` degrees.
* `MonomialOrder.withBotDegree_sub_lt_iff`, `MonomialOrder.degree_sub_lt_iff`,
  `MonomialOrder.degree_ne_zero_of_sub_ne_zero`: if `q` has degree at most that of `f` and the
  same coefficient at `m.degree f`, then `f - q` has smaller `WithBot` degree than `f` iff `f ≠ 0`,
  and smaller degree than `f` iff `m.degree f ≠ 0` (which holds whenever `f - q ≠ 0`).
* `MonomialOrder.degree_monomial_sub_monomial_of_lt`, `leadingCoeff_monomial_sub_monomial_of_lt`:
  if `w ≺ u` and `c ≠ 0`, then `c X^u - d X^w` has leading exponent `u`, leading coefficient `c`.
* `MonomialOrder.exists_monic_monomial_sub_monomial_sub_C`: if `X^d` does not divide `X^e`, because
  some variable has a larger exponent in `d`, then `X^d - b X^e - c` is monic with leading monomial
  `X^d` for some monomial order.
* `MonomialOrder.degree_X_pow`, `MonomialOrder.leadingCoeff_X_pow` and
  `MonomialOrder.monic_X_pow`: over a nontrivial semiring `X i ^ k` has leading monomial
  `single i k`, and it is monic for every monomial order.
* `MonomialOrder.leadingTerm_mem_iff`: a set closed under scalar multiplication contains the
  leading term of a polynomial with unit leading coefficient if and only if it contains its
  leading monomial.
* `MonomialOrder.toSyn_degree_monomial_mul_le`: `c X^a * b` has degree at most `a + deg b`.
* `MonomialOrder.coeff_prod_sum_of_degree_le`, `MonomialOrder.coeff_pow_nsmul_of_degree_le`: for
  factors of degree at most `aᵢ`, the coefficient of a product at `∑ aᵢ` is the product of the
  coefficients at the `aᵢ`, and similarly for powers.
* `MonomialOrder.monomial_one_mul_sub_smul_eq_monomial_mul_sPolynomial`: if `b₀` has a unit
  leading coefficient, then `X^a * b` minus `lc b` times the product of `b₀` of the same degree
  normalized to leading coefficient one is a monomial multiple of the S-polynomial
  `m.sPolynomial b b₀`.
* `MonomialOrder.C_leadingCoeff_mul_sPolynomial`: if `deg p ≤ deg g₁ ⊔ deg g₂`, then
  `lc p * S(g₁, g₂)` is a sum of monomial multiples of `S(g₁, p)` and `S(p, g₂)`.
* `MonomialOrder.degree_map_of_injective`, `MonomialOrder.leadingCoeff_map_of_injective`,
  `MonomialOrder.leadingTerm_map_of_injective`, `MonomialOrder.sPolynomial_map_of_injective`: an
  injective coefficient map `φ` preserves leading monomials and commutes with leading
  coefficients, leading terms and S-polynomials.
* `MonomialOrder.map_monomial_mul_sub_monomial_mul_eq_sPolynomial`: the S-polynomial of two images
  that are monic with known leading exponents is the image of the difference of monomial multiples
  formed with those exponents.
* `MonomialOrder.leadingTerm_weightedHomogeneousComponent_weight_degree`: the weighted
  homogeneous component of `f` containing its leading monomial has the leading term of `f`.
* `MonomialOrder.weightedHomogeneousComponent_monomial_sub_monomial_sub`,
  `MonomialOrder.linearCombination_le_of_mem_support_monomial_sub_monomial_sub`: for weights
  `A w = ∑ i, w i • a i`, if `A u = A v` and all exponents `w` of `Q` satisfy `A w ≺ A u`, then the
  part of `Y^u - Y^v - Q` of weight `A u` is `Y^u - Y^v`, and all its exponents `w` satisfy
  `A w ≼ A u`.
* `MonomialOrder.degree_rename`, `MonomialOrder.leadingCoeff_rename` and
  `MonomialOrder.leadingTerm_rename`: renaming the variables along a relabeling which carries one
  monomial order to another commutes with leading monomials, coefficients and terms.
* `MonomialOrder.exists_rename_eq_iff_coe_support_degree_subset`: for an elimination order, a
  polynomial is a renamed polynomial if and only if its leading monomial only involves the
  variables `e τ`.
* `MonomialOrder.degree_toMvPolynomial`, `MonomialOrder.leadingCoeff_toMvPolynomial` and
  `MonomialOrder.monic_toMvPolynomial_iff`: a polynomial placed in the coordinate `Xᵢ` has leading
  exponent `Finsupp.single i p.natDegree` and leading coefficient `p.leadingCoeff`.
* `MonomialOrder.exists_toMvPolynomial_eq_iff_lex_degree_eq_single`: for the lexicographic order,
  a polynomial has leading monomial `Xⱼ ^ e` for the smallest variable `Xⱼ` if and only if it is a
  polynomial of natural degree `e` in `Xⱼ` alone.
* `MonomialOrder.lex_degree_X_sub_toMvPolynomial` and
  `MonomialOrder.lex_monic_X_sub_toMvPolynomial`: for the lexicographic order and `i < j`, the
  polynomial `Xᵢ - q(Xⱼ)` is monic, and it has leading monomial `Xᵢ` when the coefficient ring is
  nontrivial.
* `MonomialOrder.weight_degree_weightRefinement`: the refined leading exponent has maximal
  weight. `MonomialOrder.degree_weightRefinement`, `MonomialOrder.leadingCoeff_weightRefinement`
  and `MonomialOrder.leadingTerm_weightRefinement` identify its leading data with those of the
  maximal-weight component in the original order.
* `MonomialOrder.monicNormalize`: over a semifield, a polynomial divided by its leading
  coefficient, monic with the same leading exponent when the polynomial is nonzero
  (`MonomialOrder.monic_monicNormalize`, `MonomialOrder.degree_monicNormalize`), together with
  leading-term recovery from a weighted component equal to `X^(m.degree f)`
  (`MonomialOrder.ne_zero_of_weightedHomogeneousComponent_monicNormalize_eq`,
  `MonomialOrder.weightedHomogeneousComponent_eq_leadingTerm_of_monicNormalize`).
* `MonomialOrder.degree_aeval_monomial_one_le`,
  `MonomialOrder.coeff_aeval_monomial_one_linearCombination`,
  `MonomialOrder.degree_aeval_monomial_one_of_prod_ne_zero`,
  `MonomialOrder.leadingCoeff_aeval_monomial_one_of_prod_ne_zero`,
  `MonomialOrder.degree_aeval_monomial_one_of_ne_zero`,
  `MonomialOrder.prod_leadingCoeff_pow_eq_one`,
  `MonomialOrder.prod_leadingCoeff_pow_mem_nonZeroDivisors`,
  `MonomialOrder.monic_aeval_monomial_one`, `MonomialOrder.degree_aeval_monomial_one`: leading
  exponents and coefficients of `∏ i, c i ^ w i`, in particular for monic families and (via
  `MonomialOrder.degree_aeval_monomial_one_of_ne_zero`) the leading exponent for nonzero families
  over a semiring without zero divisors.
* `MonomialOrder.coeff_aeval_of_forall_le`, `MonomialOrder.degree_aeval_le_of_forall_le`: write
  `A w = ∑ i, w i • m.degree (c i)`. If all exponents `w` of `P` have `A w ≼ e`, then the
  coefficient of `X^e` in `aeval c P` is the sum of
  `P.coeff w * ∏ i, m.leadingCoeff (c i) ^ w i` over the `w` with `A w = e`, and `aeval c P` has
  leading exponent at most `e`. When `A` is injective on `P.support` and the `c i` for `i ∈ P.vars`
  have non-zero-divisor leading coefficients,
  `MonomialOrder.exists_mem_support_degree_aeval_eq_and_leadingCoeff_eq` and
  `MonomialOrder.aeval_ne_zero_of_injOn_linearCombination_degree` read off the leading exponent,
  leading coefficient and nonvanishing of `aeval c P` for `P ≠ 0`.
* `MonomialOrder.algebraicIndependent_of_injective_linearCombination_degree`,
  `MonomialOrder.algebraicIndependent_of_degree_eq_single`: families with non-zero-divisor leading
  coefficients and injective leading-exponent map — in particular, over a ring without zero
  divisors, families `yᵢ` with leading monomial `Xᵢ` — are algebraically independent.
-/

public section

open MvPolynomial

namespace MonomialOrder

variable {σ R : Type*} (m : MonomialOrder σ)

/-- Two monomial orders give the same leading exponent of `f` if and only if every exponent in its
support is at most `m.degree f` in the second order. -/
theorem degree_eq_iff_forall_le [CommSemiring R] (n : MonomialOrder σ)
    (f : MvPolynomial σ R) :
    n.degree f = m.degree f ↔ ∀ a ∈ f.support, a ≼[n] m.degree f := by
  refine ⟨fun h a ha ↦ h ▸ n.le_degree ha, fun h ↦ ?_⟩
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  exact n.toSyn.injective
    (le_antisymm (n.degree_le_iff.2 h) (n.le_degree (m.degree_mem_support hf)))

/-- Orders preserving strict comparisons on a set containing the support of a polynomial give it
the same leading exponent. -/
theorem degree_eq_of_forall_mem_lt [CommSemiring R] (n : MonomialOrder σ)
    (f : MvPolynomial σ R) {s : Set (σ →₀ ℕ)}
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≺[m] b → a ≺[n] b)
    (hf : ↑f.support ⊆ s) : n.degree f = m.degree f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  refine (m.degree_eq_iff_forall_le n f).2 fun a ha ↦ ?_
  rcases eq_or_ne a (m.degree f) with rfl | hne
  · exact le_rfl
  · exact (h a (hf ha) _ (hf (m.degree_mem_support hf0))
      (lt_of_le_of_ne (m.le_degree ha) (m.toSyn.injective.ne hne))).le

/-- If the support of `g` lies in that of `f` and contains the leading exponent of `f`, then `g`
has the same leading exponent as `f`. The coefficient rings of `f` and `g` may differ. -/
theorem degree_eq_of_support_subset {S : Type*} [CommSemiring R] [CommSemiring S]
    {f : MvPolynomial σ R} {g : MvPolynomial σ S} (h : g.support ⊆ f.support)
    (hf : m.degree f ∈ g.support) : m.degree g = m.degree f :=
  m.toSyn.injective
    (le_antisymm (m.degree_le_iff.2 fun _ he ↦ m.le_degree (h he)) (m.le_degree hf))

/-- If `f` has a nonzero coefficient at `α` and every coefficient of `f` strictly above `α`
vanishes, then `α` is the leading exponent of `f`. -/
theorem degree_eq_of_coeff_ne_zero [CommSemiring R] {f : MvPolynomial σ R} {α : σ →₀ ℕ}
    (hα : f.coeff α ≠ 0) (habove : ∀ β, α ≺[m] β → f.coeff β = 0) : m.degree f = α :=
  m.toSyn.injective <| le_antisymm
    (m.degree_le_iff.2 fun _ hc ↦ not_lt.1 fun hlt ↦ mem_support_iff.1 hc (habove _ hlt))
    (m.le_degree (mem_support_iff.2 hα))

/-- Orders agreeing on the leading exponent of a polynomial agree on its leading coefficient. -/
theorem leadingCoeff_eq_of_degree_eq [CommSemiring R] (n : MonomialOrder σ)
    {f : MvPolynomial σ R} (h : n.degree f = m.degree f) :
    n.leadingCoeff f = m.leadingCoeff f := by
  simp only [leadingCoeff, h]

/-- Orders agreeing on the leading exponent of a polynomial agree on its leading term. -/
theorem leadingTerm_eq_of_degree_eq [CommSemiring R] (n : MonomialOrder σ)
    {f : MvPolynomial σ R} (h : n.degree f = m.degree f) :
    n.leadingTerm f = m.leadingTerm f := by
  rw [leadingTerm, leadingTerm, h, m.leadingCoeff_eq_of_degree_eq n h]

/-- Orders agreeing on the leading exponents of two polynomials give the same S-polynomial. -/
theorem sPolynomial_eq_of_degree_eq [CommRing R] (n : MonomialOrder σ)
    {f g : MvPolynomial σ R} (hf : n.degree f = m.degree f) (hg : n.degree g = m.degree g) :
    n.sPolynomial f g = m.sPolynomial f g := by
  simp only [sPolynomial, hf, hg, m.leadingCoeff_eq_of_degree_eq n hf,
    m.leadingCoeff_eq_of_degree_eq n hg]

/-- The `WithBot` degree of a polynomial is at most its degree. -/
theorem toWithBotSyn_withBotDegree_le_toSyn_degree [CommSemiring R] (p : MvPolynomial σ R) :
    m.toWithBotSyn (m.withBotDegree p) ≤ m.toSyn (m.degree p) := by
  classical
  rw [withBotDegree_eq]
  split_ifs <;> simp [toWithBotSyn_apply_coe]

/-- If two polynomials have distinct `WithBot` degrees, the `WithBot` degree of their sum is the
supremum of their `WithBot` degrees. -/
theorem toWithBotSyn_withBotDegree_add_of_ne [CommSemiring R] {f g : MvPolynomial σ R}
    (hne : m.withBotDegree f ≠ m.withBotDegree g) :
    m.toWithBotSyn (m.withBotDegree (f + g)) =
      m.toWithBotSyn (m.withBotDegree f) ⊔ m.toWithBotSyn (m.withBotDegree g) := by
  rcases lt_or_gt_of_ne (m.toWithBotSyn.injective.ne hne) with h | h
  · rw [m.withBotDegree_add_of_right_lt h, sup_eq_right.2 h.le]
  · rw [m.withBotDegree_add_of_lt h, sup_eq_left.2 h.le]

/-- If two polynomials have distinct `WithBot` degrees, the `WithBot` degree of their difference
is the supremum of their `WithBot` degrees. -/
theorem toWithBotSyn_withBotDegree_sub_of_ne [CommRing R] {f g : MvPolynomial σ R}
    (hne : m.withBotDegree f ≠ m.withBotDegree g) :
    m.toWithBotSyn (m.withBotDegree (f - g)) =
      m.toWithBotSyn (m.withBotDegree f) ⊔ m.toWithBotSyn (m.withBotDegree g) := by
  simpa [sub_eq_add_neg] using
    m.toWithBotSyn_withBotDegree_add_of_ne (f := f) (g := -g) (by simpa using hne)

/-- If `q` has degree at most that of `f` and the same coefficient of `X^(deg f)`, then `f - q`
has smaller `WithBot` degree than `f` if and only if `f ≠ 0`. -/
theorem withBotDegree_sub_lt_iff [CommRing R] {f q : MvPolynomial σ R}
    (hq : m.degree q ≼[m] m.degree f) (hqf : q.coeff (m.degree f) = m.leadingCoeff f) :
    m.withBotDegree (f - q) ≺'[m] m.withBotDegree f ↔ f ≠ 0 := by
  refine ⟨fun h hf ↦ by simp [hf] at h, fun hf ↦ ?_⟩
  have hle : m.withBotDegree (f - q) ≼'[m] m.withBotDegree f := by
    have hqf' := (m.withBotDegree_le_withBotDegree_iff_of_ne_zero q hf).2 hq
    simpa [sub_eq_add_neg] using
      (m.withBotDegree_add_le f (-q)).trans (max_le le_rfl (by rwa [withBotDegree_neg]))
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [EmbeddingLike.apply_eq_iff_eq, withBotDegree_eq_withBotDegree_iff] at heq
  have hmem := m.degree_mem_support fun h0 ↦ hf (heq.2.1 h0)
  rw [heq.1, mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, hqf, leadingCoeff, sub_self] at hmem
  exact hmem rfl

/-- If `q` has degree at most that of `f` and the same coefficient of `X^(deg f)`, then `f - q`
has strictly smaller leading exponent than `f` if and only if `m.degree f ≠ 0`. -/
theorem degree_sub_lt_iff [CommRing R] {f q : MvPolynomial σ R}
    (hq : m.degree q ≼[m] m.degree f) (hqf : q.coeff (m.degree f) = m.leadingCoeff f) :
    m.degree (f - q) ≺[m] m.degree f ↔ m.degree f ≠ 0 := by
  refine ⟨fun h hf ↦ (m.zero_le _).not_gt (by rwa [hf, map_zero] at h), fun hf ↦ ?_⟩
  have hlt := (m.withBotDegree_sub_lt_iff hq hqf).2 (m.ne_zero_of_degree_ne_zero hf)
  rcases (m.withBotDegree_lt_withBotDegree_iff _ _).1 hlt with h | ⟨h0, -⟩
  · exact h
  · rw [h0, degree_zero, map_zero, m.toSyn_lt_iff_ne_zero]
    exact (map_ne_zero_iff m.toSyn m.toSyn.injective).2 hf

/-- If `q` has degree at most that of `f` and the same coefficient of `X^(deg f)`, then
`f - q ≠ 0` forces `m.degree f ≠ 0`. -/
theorem degree_ne_zero_of_sub_ne_zero [CommRing R] {f q : MvPolynomial σ R}
    (hq : m.degree q ≼[m] m.degree f) (hqf : q.coeff (m.degree f) = m.leadingCoeff f)
    (hfq : f - q ≠ 0) : m.degree f ≠ 0 := by
  intro hf
  have hq0 : m.degree q = 0 :=
    m.toSyn.injective (le_antisymm (hf ▸ hq) (m.toSyn_monotone _root_.zero_le))
  have hlc : m.leadingCoeff q = m.leadingCoeff f := by rw [leadingCoeff, hq0, ← hf, hqf]
  exact hfq (by rw [m.eq_C_of_degree_eq_zero hf, m.eq_C_of_degree_eq_zero hq0, hlc, sub_self])

/-- If `w ≺ u` and `c ≠ 0`, then the binomial `c X^u - d X^w` has leading exponent `u`. -/
theorem degree_monomial_sub_monomial_of_lt [CommRing R] {u w : σ →₀ ℕ} {c : R} (hc : c ≠ 0)
    (d : R) (h : w ≺[m] u) : m.degree (monomial u c - monomial w d) = u := by
  have hu : m.degree (monomial u c) = u := by classical rw [degree_monomial, ite_eq_right hc]
  rw [degree_sub_of_lt (by rw [hu]; exact (m.degree_monomial_le d).trans_lt h), hu]

/-- If `w ≺ u` and `c ≠ 0`, then the binomial `c X^u - d X^w` has leading coefficient `c`. -/
theorem leadingCoeff_monomial_sub_monomial_of_lt [CommRing R] {u w : σ →₀ ℕ} {c : R} (hc : c ≠ 0)
    (d : R) (h : w ≺[m] u) : m.leadingCoeff (monomial u c - monomial w d) = c := by
  classical simp [leadingCoeff, m.degree_monomial_sub_monomial_of_lt hc d h, coeff_monomial,
    ne_of_apply_ne m.toSyn h.ne']

/-- If the exponent of some variable is larger in `d` than in `e`, then `X^d - b X^e - c` is monic
with leading monomial `X^d` for some monomial order. -/
theorem exists_monic_monomial_sub_monomial_sub_C {σ : Type u} [CommRing R] [Nontrivial R]
    {d e : σ →₀ ℕ} {i : σ} (h : e i < d i) (b c : R) :
    ∃ o : MonomialOrder.{u, u} σ, o.Monic (monomial d 1 - monomial e b - C c) ∧
      o.degree (monomial d 1 - monomial e b - C c) = d := by
  classical
  obtain ⟨m⟩ := MonomialOrder.nonempty_of_small.{u} (σ := σ)
  let w : σ → ℕ := Pi.single i 1
  let o : MonomialOrder.{u, u} σ := m.weightRefinement w
  have hed : e ≺[o] d := m.weightRefinement_lt_of_weight_lt w
    (by rwa [Finsupp.weight_single_one_apply, Finsupp.weight_single_one_apply])
  have hdeg := o.degree_monomial_sub_monomial_of_lt (one_ne_zero' R) b hed
  have hC : o.degree (C c) ≺[o] o.degree (monomial d 1 - monomial e b) := by
    rw [o.degree_C, hdeg, map_zero, o.toSyn_lt_iff_ne_zero]
    intro hd
    rw [map_eq_zero_iff o.toSyn o.toSyn.injective] at hd
    exact Nat.not_lt_zero _ (hd ▸ h)
  exact ⟨o, (o.leadingCoeff_sub_of_lt hC).trans
    (o.leadingCoeff_monomial_sub_monomial_of_lt (one_ne_zero' R) b hed),
    (o.degree_sub_of_lt hC).trans hdeg⟩

/-- A monomial multiple `c X^a * b` has degree at most `a + deg b`. -/
theorem toSyn_degree_monomial_mul_le [CommSemiring R] (a : σ →₀ ℕ) (c : R)
    (b : MvPolynomial σ R) : m.toSyn (m.degree (monomial a c * b)) ≤ m.toSyn (a + m.degree b) := by
  rw [map_add]
  exact m.toSyn_degree_mul_le.trans (by gcongr; exact m.degree_monomial_le c)

/-- If each `P i` has degree at most `a i`, then the coefficient of `∏ i ∈ s, P i` at
`∑ i ∈ s, a i` is the product of the coefficients of the `P i` at the `a i`. -/
theorem coeff_prod_sum_of_degree_le [CommSemiring R] {ι : Type*} (P : ι → MvPolynomial σ R)
    (a : ι → σ →₀ ℕ) (s : Finset ι) (h : ∀ i ∈ s, m.degree (P i) ≼[m] a i) :
    (∏ i ∈ s, P i).coeff (∑ i ∈ s, a i) = ∏ i ∈ s, (P i).coeff (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs (i : ι) (hi : i ∈ s) := h i (Finset.mem_insert_of_mem hi)
    have hprod : m.degree (∏ i ∈ s, P i) ≼[m] ∑ i ∈ s, a i := by
      refine m.degree_prod_le.trans ?_
      rw [map_sum, map_sum]
      exact Finset.sum_le_sum hs
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj,
      m.coeff_mul_of_add_of_degree_le (h j (Finset.mem_insert_self j s)) hprod, ih hs]

/-- If `f` has degree at most `a`, then the coefficient of `f ^ k` at `k • a` is the `k`-th power
of the coefficient of `f` at `a`. For `a = m.degree f` this is
`MonomialOrder.coeff_pow_nsmul_degree`. -/
theorem coeff_pow_nsmul_of_degree_le [CommSemiring R] {f : MvPolynomial σ R} {a : σ →₀ ℕ}
    (h : m.degree f ≼[m] a) (k : ℕ) : (f ^ k).coeff (k • a) = f.coeff a ^ k := by
  simpa using m.coeff_prod_sum_of_degree_le (fun _ ↦ f) (fun _ ↦ a) (Finset.range k) fun _ _ ↦ h

/-- A set of polynomials closed under scalar multiplication (for example a submodule or a
subalgebra) contains the leading term of a polynomial with unit leading coefficient if and only
if it contains its leading monomial. -/
theorem leadingTerm_mem_iff [CommSemiring R] {S : Type*} [SetLike S (MvPolynomial σ R)]
    [SMulMemClass S R (MvPolynomial σ R)] {f : MvPolynomial σ R} (C : S)
    (hf : IsUnit (m.leadingCoeff f)) :
    m.leadingTerm f ∈ C ↔ monomial (m.degree f) 1 ∈ C := by
  rw [leadingTerm, monomial_mem_iff_monomial_one_mem C hf]

/-- **Cancellation of leading terms by an S-polynomial.** If `b₀` has unit leading coefficient
`u₀` and `deg b₀ ≤ a + deg b`, the difference between `X^a * b` and `lc b` times the normalized
product `X^(a + deg b - deg b₀) * b₀ / lc b₀` is `X^(a + deg b - L) / lc b₀ * S(b, b₀)`, where
`L = deg b ⊔ deg b₀`. -/
theorem monomial_one_mul_sub_smul_eq_monomial_mul_sPolynomial [CommRing R] {a : σ →₀ ℕ}
    {b b₀ : MvPolynomial σ R} (hb₀ : m.degree b₀ ≤ a + m.degree b) (u₀ : Rˣ)
    (hu₀ : (u₀ : R) = m.leadingCoeff b₀) :
    monomial a 1 * b -
        m.leadingCoeff b • (monomial (a + m.degree b - m.degree b₀) ((u₀⁻¹ : Rˣ) : R) * b₀) =
      monomial (a + m.degree b - m.degree b ⊔ m.degree b₀) ((u₀⁻¹ : Rˣ) : R) *
        m.sPolynomial b b₀ := by
  have hL : m.degree b ⊔ m.degree b₀ ≤ a + m.degree b := sup_le le_add_self hb₀
  -- The exponents of the two summands of the right-hand side.
  have e₁ : a + m.degree b - m.degree b ⊔ m.degree b₀ + (m.degree b ⊔ m.degree b₀ - m.degree b) =
      a := by
    rw [tsub_add_tsub_cancel hL le_sup_left, add_tsub_cancel_right]
  have e₂ : a + m.degree b - m.degree b ⊔ m.degree b₀ + (m.degree b ⊔ m.degree b₀ - m.degree b₀) =
      a + m.degree b - m.degree b₀ :=
    tsub_add_tsub_cancel hL le_sup_right
  -- The coefficient of the first summand.
  have hc : ((u₀⁻¹ : Rˣ) : R) * m.leadingCoeff b₀ = 1 := by rw [← hu₀, Units.inv_mul]
  simp only [sPolynomial_def, mul_sub, ← mul_assoc, monomial_mul_monomial, smul_eq_C_mul,
    C_mul_monomial, e₁, e₂, hc, mul_comm (m.leadingCoeff b)]

/-- **The chain identity of S-polynomials.** If `deg p ≤ L = deg g₁ ⊔ deg g₂`, then
`lc p * S(g₁, g₂) = lc g₂ X^(L - deg g₁ ⊔ deg p) * S(g₁, p) + lc g₁ X^(L - deg p ⊔ deg g₂) *
S(p, g₂)`. -/
theorem C_leadingCoeff_mul_sPolynomial [CommRing R] {g₁ g₂ p : MvPolynomial σ R}
    (hle : m.degree p ≤ m.degree g₁ ⊔ m.degree g₂) :
    C (m.leadingCoeff p) * m.sPolynomial g₁ g₂ =
      monomial (m.degree g₁ ⊔ m.degree g₂ - m.degree g₁ ⊔ m.degree p) (m.leadingCoeff g₂) *
          m.sPolynomial g₁ p +
        monomial (m.degree g₁ ⊔ m.degree g₂ - m.degree p ⊔ m.degree g₂) (m.leadingCoeff g₁) *
          m.sPolynomial p g₂ := by
  have h₁ : m.degree g₁ ⊔ m.degree p ≤ m.degree g₁ ⊔ m.degree g₂ := sup_le le_sup_left hle
  have h₂ : m.degree p ⊔ m.degree g₂ ≤ m.degree g₁ ⊔ m.degree g₂ := sup_le hle le_sup_right
  simp only [sPolynomial_def, mul_sub, ← mul_assoc, monomial_mul_monomial, C_mul_monomial,
    tsub_add_tsub_cancel h₁ le_sup_left, tsub_add_tsub_cancel h₁ le_sup_right,
    tsub_add_tsub_cancel h₂ le_sup_left, tsub_add_tsub_cancel h₂ le_sup_right,
    mul_comm (m.leadingCoeff g₂), mul_comm (m.leadingCoeff g₁) (m.leadingCoeff p)]
  ring

section XPow

variable [CommSemiring R]

/-- Over a nontrivial semiring, the leading monomial of `X i ^ k` is `single i k`, for every
monomial order. This is the power form of Mathlib's `MonomialOrder.degree_X`. -/
theorem degree_X_pow [Nontrivial R] (i : σ) (k : ℕ) :
    m.degree (X i ^ k : MvPolynomial σ R) = Finsupp.single i k := by
  classical
  rw [X_pow_eq_monomial, degree_monomial]
  simp

/-- The leading coefficient of `X i ^ k` is `1`, for every monomial order. -/
theorem leadingCoeff_X_pow (i : σ) (k : ℕ) : m.leadingCoeff (X i ^ k : MvPolynomial σ R) = 1 := by
  rw [X_pow_eq_monomial, leadingCoeff_monomial]

/-- The powers of a variable are monic, for every monomial order. -/
@[simp]
theorem monic_X_pow (i : σ) (k : ℕ) : m.Monic (X i ^ k : MvPolynomial σ R) :=
  m.leadingCoeff_X_pow i k

end XPow

section Map

variable {S : Type*}

section CommSemiring

variable [CommSemiring R] [CommSemiring S] (φ : R →+* S) {f : MvPolynomial σ R}

/-- A coefficient map that does not kill the leading coefficient preserves the leading monomial. -/
theorem degree_map_of_leadingCoeff_ne_zero (h : φ (m.leadingCoeff f) ≠ 0) :
    m.degree (map φ f) = m.degree f :=
  m.degree_eq_of_support_subset (support_map_subset φ f) (by rwa [mem_support_iff, coeff_map])

/-- A coefficient map that does not kill the leading coefficient maps it to the leading
coefficient of the image. -/
theorem leadingCoeff_map_of_leadingCoeff_ne_zero (h : φ (m.leadingCoeff f) ≠ 0) :
    m.leadingCoeff (map φ f) = φ (m.leadingCoeff f) := by
  rw [leadingCoeff, degree_map_of_leadingCoeff_ne_zero m φ h, coeff_map, leadingCoeff]

/-- A coefficient map that does not kill the leading coefficient sends the leading term to the
leading term of the image. -/
theorem leadingTerm_map_of_leadingCoeff_ne_zero (h : φ (m.leadingCoeff f) ≠ 0) :
    m.leadingTerm (map φ f) = map φ (m.leadingTerm f) := by
  rw [leadingTerm, leadingTerm, map_monomial, m.degree_map_of_leadingCoeff_ne_zero φ h,
    m.leadingCoeff_map_of_leadingCoeff_ne_zero φ h]

/-- A coefficient map to a nontrivial ring preserves the leading monomial of a polynomial whose
leading coefficient is a unit. -/
theorem degree_map_of_isUnit_leadingCoeff [Nontrivial S] (h : IsUnit (m.leadingCoeff f)) :
    m.degree (map φ f) = m.degree f :=
  m.degree_map_of_leadingCoeff_ne_zero φ (h.map φ).ne_zero

/-- A coefficient map that does not kill the leading coefficient does not kill the polynomial. -/
theorem map_ne_zero_of_leadingCoeff_ne_zero (h : φ (m.leadingCoeff f) ≠ 0) : map φ f ≠ 0 :=
  m.leadingCoeff_ne_zero_iff.1 (by rwa [m.leadingCoeff_map_of_leadingCoeff_ne_zero φ h])

/-- A coefficient map sends a polynomial whose leading coefficient is a unit to a polynomial whose
leading coefficient is a unit. -/
theorem isUnit_leadingCoeff_map (h : IsUnit (m.leadingCoeff f)) :
    IsUnit (m.leadingCoeff (map φ f)) := by
  nontriviality S
  rw [m.leadingCoeff_map_of_leadingCoeff_ne_zero φ (h.map φ).ne_zero]
  exact h.map φ

variable {m} in
/-- The leading coefficient of a monic polynomial is a unit. -/
theorem Monic.isUnit_leadingCoeff (hf : m.Monic f) : IsUnit (m.leadingCoeff f) :=
  hf.leadingCoeff_eq_one ▸ isUnit_one

variable {m} in
/-- A coefficient map sends a monic polynomial to a monic polynomial. -/
theorem Monic.map (hf : m.Monic f) : m.Monic (map φ f) := by
  nontriviality S
  have h : φ (m.leadingCoeff f) ≠ 0 := by simp [hf.leadingCoeff_eq_one]
  rw [Monic, m.leadingCoeff_map_of_leadingCoeff_ne_zero φ h, hf.leadingCoeff_eq_one, map_one]

variable {φ}

/-- An injective coefficient map preserves the leading monomial. -/
theorem degree_map_of_injective (hφ : Function.Injective φ) (f : MvPolynomial σ R) :
    m.degree (map φ f) = m.degree f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  exact m.degree_map_of_leadingCoeff_ne_zero φ
    ((map_ne_zero_iff φ hφ).2 (m.leadingCoeff_ne_zero_iff.2 hf))

/-- An injective coefficient map preserves the `WithBot` degree. -/
theorem withBotDegree_map_of_injective (hφ : Function.Injective φ) (f : MvPolynomial σ R) :
    m.withBotDegree (map φ f) = m.withBotDegree f := by
  classical
  simp [withBotDegree_eq, m.degree_map_of_injective hφ, map_eq_zero_iff _ (map_injective φ hφ)]

/-- An injective coefficient map sends the leading coefficient to the leading coefficient of the
image. -/
theorem leadingCoeff_map_of_injective (hφ : Function.Injective φ) (f : MvPolynomial σ R) :
    m.leadingCoeff (map φ f) = φ (m.leadingCoeff f) := by
  rw [leadingCoeff, m.degree_map_of_injective hφ, coeff_map, leadingCoeff]

/-- An injective coefficient map sends the leading term to the leading term of the image. -/
theorem leadingTerm_map_of_injective (hφ : Function.Injective φ) (f : MvPolynomial σ R) :
    m.leadingTerm (map φ f) = map φ (m.leadingTerm f) := by
  rw [leadingTerm, leadingTerm, map_monomial, m.degree_map_of_injective hφ,
    m.leadingCoeff_map_of_injective hφ]

end CommSemiring

/-- An injective coefficient map sends the S-polynomial of `f` and `g` to the S-polynomial of
their images. -/
theorem sPolynomial_map_of_injective [CommRing R] [CommRing S] {φ : R →+* S}
    (hφ : Function.Injective φ) (f g : MvPolynomial σ R) :
    m.sPolynomial (map φ f) (map φ g) = map φ (m.sPolynomial f g) := by
  simp only [sPolynomial, map_sub, map_mul, map_monomial, m.degree_map_of_injective hφ,
    m.leadingCoeff_map_of_injective hφ]

variable {m} in
/-- If the images of `f` and `g` along `φ` are monic with leading exponents `e₁` and `e₂`, then
the image of `x^(e₂ - e₁) f - x^(e₁ - e₂) g` is the S-polynomial of the images. -/
theorem map_monomial_mul_sub_monomial_mul_eq_sPolynomial [CommRing R] [CommRing S] (φ : R →+* S)
    {f g : MvPolynomial σ R} {e₁ e₂ : σ →₀ ℕ} (hf : m.Monic (map φ f)) (hg : m.Monic (map φ g))
    (hf' : m.degree (map φ f) = e₁) (hg' : m.degree (map φ g) = e₂) :
    map φ (monomial (e₂ - e₁) 1 * f - monomial (e₁ - e₂) 1 * g) =
      m.sPolynomial (map φ f) (map φ g) := by
  rw [sPolynomial, hf.leadingCoeff_eq_one, hg.leadingCoeff_eq_one, hf', hg', map_sub, map_mul,
    map_mul, map_monomial, map_monomial, map_one]

end Map

section WeightedHomogeneous

open Finsupp

variable {M : Type*} [AddCommMonoid M] [CommSemiring R] (w : σ → M)

/-- The weighted homogeneous component of `f` whose weight is that of the leading monomial of `f`
has the same leading monomial as `f`. -/
@[simp]
theorem degree_weightedHomogeneousComponent_weight_degree (f : MvPolynomial σ R) :
    m.degree (weightedHomogeneousComponent w (weight w (m.degree f)) f) = m.degree f := by
  classical
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  refine m.degree_eq_of_support_subset ?_ ?_
  · rw [support_weightedHomogeneousComponent]
    exact Finset.filter_subset _ _
  · rw [support_weightedHomogeneousComponent]
    exact Finset.mem_filter.2 ⟨m.degree_mem_support hf, rfl⟩

/-- The weighted homogeneous component of `f` containing its leading monomial has the same leading
coefficient as `f`. -/
@[simp]
theorem leadingCoeff_weightedHomogeneousComponent_weight_degree (f : MvPolynomial σ R) :
    m.leadingCoeff (weightedHomogeneousComponent w (weight w (m.degree f)) f) =
      m.leadingCoeff f := by
  classical
  simp [leadingCoeff, coeff_weightedHomogeneousComponent]

/-- The weighted homogeneous component of `f` containing its leading monomial has the same leading
term as `f`. -/
@[simp]
theorem leadingTerm_weightedHomogeneousComponent_weight_degree (f : MvPolynomial σ R) :
    m.leadingTerm (weightedHomogeneousComponent w (weight w (m.degree f)) f) =
      m.leadingTerm f := by
  simp [leadingTerm]

/-- The weighted homogeneous component of `f` containing its leading monomial is weighted
homogeneous of the weight of its own leading monomial. -/
theorem isWeightedHomogeneous_weightedHomogeneousComponent_weight_degree (f : MvPolynomial σ R) :
    IsWeightedHomogeneous w (weightedHomogeneousComponent w (weight w (m.degree f)) f)
      (weight w (m.degree (weightedHomogeneousComponent w (weight w (m.degree f)) f))) := by
  rw [degree_weightedHomogeneousComponent_weight_degree]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

end WeightedHomogeneous

section WeightRefinement

variable [CommSemiring R] (w : σ → ℕ)

/-- The leading exponent for a weight-refined order has maximal weight. This includes the
zero polynomial, whose degree and weighted total degree are both totalized at zero. -/
@[simp]
theorem weight_degree_weightRefinement (f : MvPolynomial σ R) :
    Finsupp.weight w ((m.weightRefinement w).degree f) = f.weightedTotalDegree w := by
  classical
  rcases eq_or_ne f 0 with rfl | hf
  · simp [weightedTotalDegree_zero]
  apply le_antisymm
  · exact le_weightedTotalDegree w ((m.weightRefinement w).degree_mem_support hf)
  · exact Finset.sup_le fun a ha ↦
      m.weight_le_of_weightRefinement_le w ((m.weightRefinement w).le_degree ha)

/-- Refining by weight does not change the leading exponent of a weighted homogeneous
polynomial: all comparisons in its support are ties in weight. -/
theorem degree_weightRefinement_of_isWeightedHomogeneous {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsWeightedHomogeneous w d) : (m.weightRefinement w).degree f = m.degree f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  exact (m.degree_eq_iff_forall_le _ f).2 fun a ha ↦
    (m.weightRefinement_le_iff_of_weight_eq w
      ((hf (mem_support_iff.1 ha)).trans
        (hf (mem_support_iff.1 (m.degree_mem_support hf0))).symm)).2 (m.le_degree ha)

/-- The refined leading exponent is the original-order leading exponent of the maximal-weight
component. This is the polynomial comparison underlying refinement of weight initials. -/
theorem degree_weightRefinement (f : MvPolynomial σ R) :
    (m.weightRefinement w).degree f =
      m.degree (weightedHomogeneousComponent w (f.weightedTotalDegree w) f) := by
  have h := (m.weightRefinement w).degree_weightedHomogeneousComponent_weight_degree w f
  rw [weight_degree_weightRefinement] at h
  rw [← h]
  exact m.degree_weightRefinement_of_isWeightedHomogeneous w
    (weightedHomogeneousComponent_isWeightedHomogeneous _ _)

/-- The leading coefficient for a weight-refined order is the leading coefficient, in the
original order, of the maximal-weight component. -/
theorem leadingCoeff_weightRefinement (f : MvPolynomial σ R) :
    (m.weightRefinement w).leadingCoeff f =
      m.leadingCoeff (weightedHomogeneousComponent w (f.weightedTotalDegree w) f) := by
  have h := (m.weightRefinement w).leadingCoeff_weightedHomogeneousComponent_weight_degree w f
  rw [weight_degree_weightRefinement] at h
  rw [← h]
  exact m.leadingCoeff_eq_of_degree_eq (m.weightRefinement w)
    (m.degree_weightRefinement_of_isWeightedHomogeneous w
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _))

/-- The leading term for a weight-refined order is the leading term, in the original order,
of the maximal-weight component. In particular, tied maximal-weight terms are not discarded
until the original monomial order is applied. -/
theorem leadingTerm_weightRefinement (f : MvPolynomial σ R) :
    (m.weightRefinement w).leadingTerm f =
      m.leadingTerm (weightedHomogeneousComponent w (f.weightedTotalDegree w) f) := by
  have h := (m.weightRefinement w).leadingTerm_weightedHomogeneousComponent_weight_degree w f
  rw [weight_degree_weightRefinement] at h
  rw [← h]
  exact m.leadingTerm_eq_of_degree_eq (m.weightRefinement w)
    (m.degree_weightRefinement_of_isWeightedHomogeneous w
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _))

/-- Zero-weight refinement leaves polynomial leading exponents unchanged. -/
@[simp]
theorem degree_weightRefinement_zero (f : MvPolynomial σ R) :
    (m.weightRefinement 0).degree f = m.degree f :=
  m.degree_weightRefinement_of_isWeightedHomogeneous 0 (d := 0) (by
    intro a _
    simp [Finsupp.weight_apply])

open Finsupp in
/-- For a weighted homogeneous polynomial, the leading term for the order refined by the weight
away from `i` has the smallest exponent of `i`, provided the original weight of `i` is nonzero. -/
theorem degree_weightRefinement_update_zero_apply_le_of_mem_support [DecidableEq σ]
    (i : σ) (hwi : w i ≠ 0)
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsWeightedHomogeneous w d)
    {u : σ →₀ ℕ} (hu : u ∈ f.support) :
    ((m.weightRefinement (Function.update w i 0)).degree f) i ≤ u i := by
  let n := m.weightRefinement (Function.update w i 0)
  have hfu := hf (MvPolynomial.mem_support_iff.1 hu)
  have hf0 : f ≠ 0 := by rintro rfl; simp at hu
  have hfd := hf (MvPolynomial.mem_support_iff.1 (n.degree_mem_support hf0))
  have hw := m.weight_le_of_weightRefinement_le (Function.update w i 0) (n.le_degree hu)
  have hwu := weight_update_zero_add_smul w i u
  have hwd := weight_update_zero_add_smul w i (n.degree f)
  rw [Nat.nsmul_eq_mul, hfu] at hwu
  rw [Nat.nsmul_eq_mul, hfd] at hwd
  have hmul : (n.degree f) i * w i ≤ u i * w i := by omega
  exact le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero hwi)

/-- If the leading term for the order refined by the weight away from `i` contains `X i`, then
the weighted homogeneous polynomial itself is divisible by `X i` when its original weight at
`i` is nonzero. -/
theorem X_dvd_of_degree_weightRefinement_update_zero_apply_ne_zero [DecidableEq σ]
    (i : σ) (hwi : w i ≠ 0)
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsWeightedHomogeneous w d)
    (hpos : ((m.weightRefinement (Function.update w i 0)).degree f) i ≠ 0) : X i ∣ f :=
  X_dvd_iff.2 fun _ hv ↦ ((Nat.pos_of_ne_zero hpos).trans_le
    (m.degree_weightRefinement_update_zero_apply_le_of_mem_support w i hwi hf hv)).ne'

end WeightRefinement

section Relation

variable {m} {ι : Type*} [CommRing R] {a : ι → σ →₀ ℕ} {u v : ι →₀ ℕ} {Q : MvPolynomial ι R}

/-- Let `A w = ∑ i, w i • a i`. If `A u = A v` and every exponent `w` of `Q` satisfies
`A w ≺ A u`, then the part of the lifted relation `Y^u - Y^v - Q` of weight `A u` is the binomial
`Y^u - Y^v`. -/
theorem weightedHomogeneousComponent_monomial_sub_monomial_sub
    (huv : Finsupp.linearCombination ℕ a u = Finsupp.linearCombination ℕ a v)
    (hQ : ∀ w ∈ Q.support, Finsupp.linearCombination ℕ a w ≺[m] Finsupp.linearCombination ℕ a u) :
    weightedHomogeneousComponent a (Finsupp.linearCombination ℕ a u)
        (monomial u (1 : R) - monomial v 1 - Q) =
      monomial u 1 - monomial v 1 := by
  have hA (w : ι →₀ ℕ) : Finsupp.weight a w = Finsupp.linearCombination ℕ a w := by
    rw [Finsupp.weight_apply, Finsupp.linearCombination_apply]
  rw [map_sub, weightedHomogeneousComponent_eq_zero' _ _ fun w hw ↦ (hA w).trans_ne
      fun h ↦ (hQ w hw).ne (congrArg m.toSyn h), sub_zero,
    weightedHomogeneousComponent_eq_self ((isWeightedHomogeneous_monomial _ _ _ (hA u)).sub
      (isWeightedHomogeneous_monomial _ _ _ ((hA v).trans huv.symm)))]

/-- Let `A w = ∑ i, w i • a i`. If `A u = A v` and every exponent `w` of `Q` satisfies
`A w ≺ A u`, then every exponent `w` of the lifted relation `Y^u - Y^v - Q` satisfies `A w ≼ A u`:
its part of weight `A u` is its top part. -/
theorem linearCombination_le_of_mem_support_monomial_sub_monomial_sub
    (huv : Finsupp.linearCombination ℕ a u = Finsupp.linearCombination ℕ a v)
    (hQ : ∀ w ∈ Q.support, Finsupp.linearCombination ℕ a w ≺[m] Finsupp.linearCombination ℕ a u)
    {w : ι →₀ ℕ} (hw : w ∈ (monomial u (1 : R) - monomial v 1 - Q).support) :
    Finsupp.linearCombination ℕ a w ≼[m] Finsupp.linearCombination ℕ a u := by
  classical
  rcases Finset.mem_union.1 (support_sub _ _ _ hw) with hw | hw
  · rcases Finset.mem_union.1 (support_sub _ _ _ hw) with hw | hw
    · rw [Finset.mem_singleton.1 (support_monomial_subset hw)]
    · rw [Finset.mem_singleton.1 (support_monomial_subset hw), huv]
  · exact (hQ w hw).le

end Relation

section Rename

variable {τ : Type*} [CommSemiring R] {m} {m' : MonomialOrder τ} {e : τ → σ}

/-- Renaming the variables along a relabeling which carries the monomial order `m'` to `m` renames
the leading monomial. -/
theorem degree_rename (hm : ∀ a b : τ →₀ ℕ, a ≼[m'] b ↔ a.mapDomain e ≼[m] b.mapDomain e)
    (p : MvPolynomial τ R) : m.degree (rename e p) = (m'.degree p).mapDomain e := by
  classical
  have he := injective_of_forall_toSyn_le_iff hm
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun c hc ↦ ?_) (m.le_degree ?_))
  · rw [support_rename_of_injective he, Finset.mem_image] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    exact (hm _ _).1 (m'.le_degree ha)
  · rw [support_rename_of_injective he]
    exact Finset.mem_image_of_mem _ (m'.degree_mem_support hp)

/-- Renaming the variables along a relabeling which carries the monomial order `m'` to `m`
preserves the leading coefficient. -/
theorem leadingCoeff_rename (hm : ∀ a b : τ →₀ ℕ, a ≼[m'] b ↔ a.mapDomain e ≼[m] b.mapDomain e)
    (p : MvPolynomial τ R) : m.leadingCoeff (rename e p) = m'.leadingCoeff p := by
  rw [leadingCoeff, degree_rename hm,
    coeff_rename_mapDomain _ (injective_of_forall_toSyn_le_iff hm), leadingCoeff]

/-- Renaming the variables along a relabeling which carries the monomial order `m'` to `m`
renames the leading term. -/
theorem leadingTerm_rename (hm : ∀ a b : τ →₀ ℕ, a ≼[m'] b ↔ a.mapDomain e ≼[m] b.mapDomain e)
    (p : MvPolynomial τ R) : m.leadingTerm (rename e p) = rename e (m'.leadingTerm p) := by
  rw [leadingTerm, leadingTerm, degree_rename hm, leadingCoeff_rename hm, rename_monomial]

/-- For an elimination order `m` for the variables `e τ`, that is, one in which every monomial
below a monomial in these variables is again a monomial in these variables, a polynomial is the
renaming of a polynomial in the variables `τ` if and only if its leading monomial only involves
the variables `e τ`. -/
theorem exists_rename_eq_iff_coe_support_degree_subset
    (helim : ∀ a b : σ →₀ ℕ, a ≼[m] b → ↑b.support ⊆ Set.range e → ↑a.support ⊆ Set.range e)
    {g : MvPolynomial σ R} :
    (∃ g' : MvPolynomial τ R, rename e g' = g) ↔ ↑(m.degree g).support ⊆ Set.range e := by
  classical
  refine ⟨?_, fun hg ↦ exists_rename_eq_of_vars_subset_range' g e fun i hi ↦ ?_⟩
  · rintro ⟨g', rfl⟩ i hi
    have hne : rename e g' ≠ 0 := m.ne_zero_of_degree_ne_zero fun h ↦ by simp [h] at hi
    have hvar : i ∈ (rename e g').vars :=
      (mem_vars_iff_mem_support i).2 ⟨_, m.degree_mem_support hne, hi⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename e g' hvar)
    exact ⟨j, rfl⟩
  · obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).1 hi
    exact helim d _ (m.le_degree hd) hg hid

end Rename

section ToMvPolynomial

variable [CommSemiring R]

/-- For every monomial order, the leading exponent of a polynomial placed in the coordinate `Xᵢ`
is `Finsupp.single i p.natDegree`, the exponent of the monomial `Xᵢ ^ p.natDegree`. -/
@[simp]
theorem degree_toMvPolynomial (p : Polynomial R) (i : σ) :
    m.degree (p.toMvPolynomial i) = Finsupp.single i p.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  apply m.toSyn.injective
  refine le_antisymm (m.degree_le_iff.2 fun c hc ↦ ?_) (m.le_degree ?_)
  · obtain ⟨e, he, rfl⟩ := Polynomial.mem_support_toMvPolynomial.1 hc
    exact m.toSyn_monotone (Finsupp.single_mono (Polynomial.le_natDegree_of_mem_supp e he))
  · rw [MvPolynomial.mem_support_iff, Polynomial.coeff_toMvPolynomial_single]
    exact Polynomial.leadingCoeff_ne_zero.2 hp

/-- For every monomial order, the leading coefficient of a polynomial placed in the coordinate
`Xᵢ` is its leading coefficient. -/
@[simp]
theorem leadingCoeff_toMvPolynomial (p : Polynomial R) (i : σ) :
    m.leadingCoeff (p.toMvPolynomial i) = p.leadingCoeff := by
  rw [leadingCoeff, degree_toMvPolynomial, Polynomial.coeff_toMvPolynomial_single,
    Polynomial.leadingCoeff]

/-- For every monomial order, a polynomial placed in the coordinate `Xᵢ` is monic exactly when it
is monic as a polynomial. -/
@[simp]
theorem monic_toMvPolynomial_iff {p : Polynomial R} {i : σ} :
    m.Monic (p.toMvPolynomial i) ↔ p.Monic := by
  rw [Monic, leadingCoeff_toMvPolynomial, Polynomial.Monic]

end ToMvPolynomial

section XPowSubC

variable [CommRing R]

/-- For every monomial order and a nontrivial coefficient ring, the leading exponent of
`Xᵢ ^ n - a` is that of `Xᵢ ^ n`. -/
@[simp]
theorem degree_X_pow_sub_C [Nontrivial R] (n : ℕ) (i : σ) (a : R) :
    m.degree (X i ^ n - C a) = Finsupp.single i n := by
  have h := m.degree_toMvPolynomial (Polynomial.X ^ n - Polynomial.C a) i
  rwa [map_sub, map_pow, Polynomial.toMvPolynomial_X, Polynomial.toMvPolynomial_C,
    Polynomial.natDegree_X_pow_sub_C] at h

/-- For every monomial order and `n ≠ 0`, the polynomial `Xᵢ ^ n - a` is monic. -/
@[simp]
theorem monic_X_pow_sub_C {n : ℕ} (hn : n ≠ 0) (i : σ) (a : R) : m.Monic (X i ^ n - C a) := by
  have h := (m.monic_toMvPolynomial_iff (i := i)).2 (Polynomial.monic_X_pow_sub_C a hn)
  rwa [map_sub, map_pow, Polynomial.toMvPolynomial_X, Polynomial.toMvPolynomial_C] at h

/-- For every monomial order and a nontrivial coefficient ring, the leading exponent of
`Xᵢ ^ n - 1` is that of `Xᵢ ^ n`. -/
@[simp]
theorem degree_X_pow_sub_one [Nontrivial R] (n : ℕ) (i : σ) :
    m.degree (X i ^ n - 1 : MvPolynomial σ R) = Finsupp.single i n := by
  simpa using m.degree_X_pow_sub_C n i (1 : R)

/-- For every monomial order and `n ≠ 0`, the polynomial `Xᵢ ^ n - 1` is monic. -/
@[simp]
theorem monic_X_pow_sub_one {n : ℕ} (hn : n ≠ 0) (i : σ) :
    m.Monic (X i ^ n - 1 : MvPolynomial σ R) := by
  simpa using m.monic_X_pow_sub_C hn i (1 : R)

end XPowSubC

section Lex

variable [LinearOrder σ] [WellFoundedGT σ]

/-- For the lexicographic order, a polynomial has leading exponent `Finsupp.single j e`, for the
smallest variable `Xⱼ`, if and only if it is a polynomial of natural degree `e` in `Xⱼ` alone. -/
theorem exists_toMvPolynomial_eq_iff_lex_degree_eq_single [CommSemiring R] {j : σ} (hj : IsMax j)
    {p : MvPolynomial σ R} {e : ℕ} :
    (∃ s : Polynomial R, s.natDegree = e ∧ s.toMvPolynomial j = p) ↔
      lex.degree p = Finsupp.single j e := by
  refine ⟨by rintro ⟨s, rfl, rfl⟩; exact lex.degree_toMvPolynomial s j, fun hp ↦ ?_⟩
  -- The monomials below a power of `Xⱼ` are powers of `Xⱼ`, so `p` is renamed from one variable.
  have hj' : Set.Ici j = Set.range fun _ : Unit ↦ j := by
    rw [Set.range_const, Set.Ici_eq_singleton_iff_isTop]
    exact hj.isTop
  have helim (a b : σ →₀ ℕ) (hab : a ≼[lex] b) (hb : ↑b.support ⊆ Set.range fun _ : Unit ↦ j) :
      ↑a.support ⊆ Set.range fun _ : Unit ↦ j := by
    rw [← hj'] at hb ⊢
    exact coe_support_subset_of_lex_le (IsUpperSet.Ici j) hab hb
  have hdeg : ↑(lex.degree p).support ⊆ Set.range fun _ : Unit ↦ j := by
    rw [hp, Set.range_const, ← Finset.coe_singleton, Finset.coe_subset]
    exact Finsupp.support_single_subset
  obtain ⟨g, rfl⟩ := (exists_rename_eq_iff_coe_support_degree_subset helim).2 hdeg
  have hs : (MvPolynomial.uniqueAlgEquiv R Unit g).toMvPolynomial j = rename (fun _ ↦ j) g := by
    simp only [Polynomial.toMvPolynomial_eq_rename_comp, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
      Function.comp_apply, AlgEquiv.symm_apply_apply]
  refine ⟨_, Finsupp.single_injective j ?_, hs⟩
  rw [← degree_toMvPolynomial lex, hs, hp]

variable [CommRing R]

/-- For the lexicographic order, `i < j` and a nontrivial coefficient ring, the leading exponent of
`Xᵢ - q(Xⱼ)` is that of `Xᵢ`. -/
@[simp]
theorem lex_degree_X_sub_toMvPolynomial [Nontrivial R] {i j : σ} (hij : i < j) (q : Polynomial R) :
    lex.degree (X i - q.toMvPolynomial j) = Finsupp.single i 1 := by
  have hlt := single_lex_lt_single_of_lt hij q.natDegree one_ne_zero
  rw [degree_sub_of_lt (by simpa [degree_X] using hlt), degree_X]

/-- For the lexicographic order and `i < j`, the polynomial `Xᵢ - q(Xⱼ)` is monic. -/
@[simp]
theorem lex_monic_X_sub_toMvPolynomial {i j : σ} (hij : i < j) (q : Polynomial R) :
    lex.Monic (X i - q.toMvPolynomial j) := by
  nontriviality R
  have hlt := single_lex_lt_single_of_lt hij q.natDegree one_ne_zero
  rw [Monic, leadingCoeff_sub_of_lt (by simpa [degree_X] using hlt), leadingCoeff_X]

end Lex

section MonicNormalize

variable {k : Type*} [Semifield k]

/-- The polynomial `f` divided by its leading coefficient for the monomial order `m`. It is monic
when `f ≠ 0` (`MonomialOrder.monic_monicNormalize`), and `0` when `f = 0`. -/
noncomputable def monicNormalize (f : MvPolynomial σ k) : MvPolynomial σ k :=
  C (m.leadingCoeff f)⁻¹ * f

variable {m} {f : MvPolynomial σ k}

theorem monicNormalize_def (f : MvPolynomial σ k) :
    m.monicNormalize f = C (m.leadingCoeff f)⁻¹ * f :=
  (rfl)

@[simp]
theorem monicNormalize_zero : m.monicNormalize (0 : MvPolynomial σ k) = 0 := by
  simp [monicNormalize_def]

@[simp]
theorem monicNormalize_eq_zero_iff : m.monicNormalize f = 0 ↔ f = 0 := by
  simp [monicNormalize_def]

/-- Normalization does not change the leading exponent. -/
@[simp]
theorem degree_monicNormalize (f : MvPolynomial σ k) :
    m.degree (m.monicNormalize f) = m.degree f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [monicNormalize_def, m.degree_mul (by simpa using hf) hf, m.degree_C, zero_add]

theorem monic_monicNormalize (hf : f ≠ 0) : m.Monic (m.monicNormalize f) := by
  simp [Monic, monicNormalize_def, m.leadingCoeff_ne_zero_iff.2 hf]

/-- Multiplying the normalization of `f` by the leading coefficient of `f` recovers `f`. -/
@[simp]
theorem C_leadingCoeff_mul_monicNormalize (f : MvPolynomial σ k) :
    C (m.leadingCoeff f) * m.monicNormalize f = f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [monicNormalize_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (m.leadingCoeff_ne_zero_iff.2 hf),
    C_1, one_mul]

/-- Scaling the normalization of `f` by the leading coefficient of `f` recovers `f`. -/
@[simp]
theorem leadingCoeff_smul_monicNormalize (f : MvPolynomial σ k) :
    m.leadingCoeff f • m.monicNormalize f = f := by
  rw [smul_eq_C_mul, m.C_leadingCoeff_mul_monicNormalize]

/-- A monic polynomial is its own normalization. -/
theorem Monic.monicNormalize_eq (hf : m.Monic f) : m.monicNormalize f = f := by
  simp [monicNormalize_def, hf.leadingCoeff_eq_one]

/-- Monic normalization is idempotent. -/
@[simp]
theorem monicNormalize_monicNormalize (f : MvPolynomial σ k) :
    m.monicNormalize (m.monicNormalize f) = m.monicNormalize f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  exact (monic_monicNormalize hf).monicNormalize_eq

/-- The normalization of a nonzero polynomial has leading term `X ^ (m.degree f)`. -/
theorem leadingTerm_monicNormalize_of_ne_zero (hf : f ≠ 0) :
    m.leadingTerm (m.monicNormalize f) = monomial (m.degree f) 1 := by
  rw [leadingTerm, (monic_monicNormalize hf).leadingCoeff_eq_one, degree_monicNormalize]

/-- The leading term of the normalization is the normalization of the leading term. -/
theorem leadingTerm_monicNormalize (f : MvPolynomial σ k) :
    m.leadingTerm (m.monicNormalize f) = m.monicNormalize (m.leadingTerm f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [leadingTerm_monicNormalize_of_ne_zero hf, monicNormalize_def, leadingCoeff_leadingTerm,
    leadingTerm, C_mul_monomial, inv_mul_cancel₀ (m.leadingCoeff_ne_zero_iff.2 hf)]

/-- A set of polynomials closed under multiplication by scalars in `k` (for example a
`k`-subalgebra or a `k`-submodule) contains the normalization of `f` if and only if it
contains `f`. -/
@[simp]
theorem monicNormalize_mem_iff {S : Type*} [SetLike S (MvPolynomial σ k)]
    [SMulMemClass S k (MvPolynomial σ k)] {A : S} : m.monicNormalize f ∈ A ↔ f ∈ A := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← leadingCoeff_smul_monicNormalize (m := m) f]
    exact SMulMemClass.smul_mem _ h
  · rw [monicNormalize_def, ← smul_eq_C_mul]
    exact SMulMemClass.smul_mem _ h

/-- If the weighted homogeneous component of `m.monicNormalize f` at the weight of `m.degree f`
equals `monomial (m.degree f) 1`, then `f` is nonzero. -/
theorem ne_zero_of_weightedHomogeneousComponent_monicNormalize_eq
    {M : Type*} [AddCommMonoid M] {w : σ → M}
    (hf : weightedHomogeneousComponent w (Finsupp.weight w (m.degree f))
      (m.monicNormalize f) = monomial (m.degree f) 1) :
    f ≠ 0 := by
  rintro rfl
  simp at hf

/-- If the weighted homogeneous component of `m.monicNormalize f` at the weight of `m.degree f`
equals `monomial (m.degree f) 1`, then the corresponding weighted homogeneous component of `f` is
`m.leadingTerm f`. -/
theorem weightedHomogeneousComponent_eq_leadingTerm_of_monicNormalize
    {M : Type*} [AddCommMonoid M] {w : σ → M}
    (hf : weightedHomogeneousComponent w (Finsupp.weight w (m.degree f))
      (m.monicNormalize f) = monomial (m.degree f) 1) :
    weightedHomogeneousComponent w (Finsupp.weight w (m.degree f)) f = m.leadingTerm f := by
  have h := congrArg (weightedHomogeneousComponent w (Finsupp.weight w (m.degree f)))
    (m.leadingCoeff_smul_monicNormalize f)
  rw [map_smul, hf, smul_monomial] at h
  simpa [leadingTerm] using h.symm

end MonicNormalize

section Substitution

variable {ι : Type*} [CommSemiring R] {m} {c : ι → MvPolynomial σ R}

/-- The image of the monomial `Y^w` under `aeval c` has leading exponent at most
`∑ i, w i • m.degree (c i)`. -/
theorem degree_aeval_monomial_one_le (c : ι → MvPolynomial σ R) (w : ι →₀ ℕ) :
    m.degree (aeval c (monomial w (1 : R))) ≼[m]
      Finsupp.linearCombination ℕ (fun i ↦ m.degree (c i)) w := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  refine m.degree_prod_le.trans ?_
  rw [map_sum]
  exact Finset.sum_le_sum fun i _ ↦ m.degree_pow_le _

/-- The coefficient of `X^(∑ i, w i • m.degree (c i))` in `aeval c (monomial w 1)` is
`∏ i, m.leadingCoeff (c i) ^ w i`. -/
theorem coeff_aeval_monomial_one_linearCombination (c : ι → MvPolynomial σ R) (w : ι →₀ ℕ) :
    (aeval c (monomial w (1 : R))).coeff
        (Finsupp.linearCombination ℕ (fun i ↦ m.degree (c i)) w) =
      w.prod fun i k ↦ m.leadingCoeff (c i) ^ k := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.linearCombination_apply,
    Finsupp.sum, m.coeff_prod_sum_of_degree_le _ _ _ fun i _ ↦ m.degree_pow_le _]
  exact Finset.prod_congr rfl fun i _ ↦ m.coeff_pow_nsmul_degree (c i) (w i)

/-- If `∏ i, m.leadingCoeff (c i) ^ w i ≠ 0`, then `aeval c (monomial w 1)` has leading exponent
`∑ i, w i • m.degree (c i)`. -/
theorem degree_aeval_monomial_one_of_prod_ne_zero {w : ι →₀ ℕ}
    (hw : (w.prod fun i k ↦ m.leadingCoeff (c i) ^ k) ≠ 0) :
    m.degree (aeval c (monomial w (1 : R))) =
      Finsupp.linearCombination ℕ (fun i ↦ m.degree (c i)) w :=
  m.toSyn.injective <| le_antisymm (degree_aeval_monomial_one_le c w) <|
    m.le_degree <| mem_support_iff.2 <| by rwa [coeff_aeval_monomial_one_linearCombination]

/-- If `∏ i, m.leadingCoeff (c i) ^ w i ≠ 0`, then `aeval c (monomial w 1)` has leading
coefficient `∏ i, m.leadingCoeff (c i) ^ w i`. -/
theorem leadingCoeff_aeval_monomial_one_of_prod_ne_zero {w : ι →₀ ℕ}
    (hw : (w.prod fun i k ↦ m.leadingCoeff (c i) ^ k) ≠ 0) :
    m.leadingCoeff (aeval c (monomial w (1 : R))) =
      w.prod fun i k ↦ m.leadingCoeff (c i) ^ k := by
  rw [leadingCoeff, degree_aeval_monomial_one_of_prod_ne_zero hw,
    coeff_aeval_monomial_one_linearCombination]

/-- Over a semiring without zero divisors, if `b i ≠ 0` for every `i ∈ u.support`, then
`aeval b (monomial u 1)` has leading exponent `∑ i, u i • m.degree (b i)`. -/
theorem degree_aeval_monomial_one_of_ne_zero (m : MonomialOrder σ) [NoZeroDivisors R]
    {b : ι → MvPolynomial σ R} {u : ι →₀ ℕ} (hb : ∀ i ∈ u.support, b i ≠ 0) :
    m.degree (aeval b (monomial u (1 : R))) = Finsupp.linearCombination ℕ (m.degree ∘ b) u := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Finsupp.linearCombination_apply, Finsupp.sum]
  exact degree_aeval_monomial_one_of_prod_ne_zero <| Finset.prod_ne_zero_iff.2 fun i hi ↦
    pow_ne_zero _ (m.leadingCoeff_ne_zero_iff.2 (hb i hi))

/-- For a family `c` whose members on `w.support` are monic, `∏ i, m.leadingCoeff (c i) ^ w i`
equals `1`. -/
theorem prod_leadingCoeff_pow_eq_one {w : ι →₀ ℕ} (hc : ∀ i ∈ w.support, m.Monic (c i)) :
    (w.prod fun i k ↦ m.leadingCoeff (c i) ^ k) = 1 :=
  Finset.prod_eq_one fun i hi ↦ by dsimp only; rw [(hc i hi).leadingCoeff_eq_one, one_pow]

/-- If `m.leadingCoeff (c i)` is a non-zero-divisor for every `i ∈ w.support`, then so is
`∏ i, m.leadingCoeff (c i) ^ w i`. -/
theorem prod_leadingCoeff_pow_mem_nonZeroDivisors {w : ι →₀ ℕ}
    (hc : ∀ i ∈ w.support, m.leadingCoeff (c i) ∈ nonZeroDivisors R) :
    (w.prod fun i k ↦ m.leadingCoeff (c i) ^ k) ∈ nonZeroDivisors R :=
  Submonoid.prod_mem _ fun i hi ↦ pow_mem (hc i hi) _

/-- The image of the monomial `Y^w` under the substitution of polynomials monic on `w.support` is
monic. -/
theorem monic_aeval_monomial_one {w : ι →₀ ℕ} (hc : ∀ i ∈ w.support, m.Monic (c i)) :
    m.Monic (aeval c (monomial w (1 : R))) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact Monic.prod fun i hi ↦ (hc i hi).pow

/-- The image of the monomial `Y^w` under the substitution of polynomials monic on `w.support` has
leading exponent `∑ i, w i • m.degree (c i)`. -/
theorem degree_aeval_monomial_one {w : ι →₀ ℕ} (hc : ∀ i ∈ w.support, m.Monic (c i)) :
    m.degree (aeval c (monomial w (1 : R))) =
      Finsupp.linearCombination ℕ (fun i ↦ m.degree (c i)) w := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Finsupp.linearCombination_apply, Finsupp.sum]
  exact degree_aeval_monomial_one_of_prod_ne_zero
    (by rw [prod_leadingCoeff_pow_eq_one hc]; exact one_ne_zero)

open scoped Classical in
/-- Write `A w = ∑ i, w i • m.degree (c i)`. If every exponent `w` of `P` satisfies `A w ≼ e`,
then the coefficient of `X^e` in `aeval c P` is the sum over the `w ∈ P.support` with `A w = e` of
`P.coeff w * ∏ i, m.leadingCoeff (c i) ^ w i`: the images of the other monomials of `P` have
leading exponent below `e`. -/
theorem coeff_aeval_of_forall_le {P : MvPolynomial ι R} {e : σ →₀ ℕ}
    (hP : ∀ w ∈ P.support, Finsupp.linearCombination ℕ (fun i ↦ m.degree (c i)) w ≼[m] e) :
    (aeval c P).coeff e = ∑ w ∈ P.support with
      Finsupp.linearCombination ℕ (fun i ↦ m.degree (c i)) w = e,
        P.coeff w * w.prod fun i k ↦ m.leadingCoeff (c i) ^ k := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  conv_lhs => rw [← mul_one (P.coeff w), ← C_mul_monomial]
  rw [map_mul, aeval_C, algebraMap_eq, coeff_C_mul]
  split_ifs with h
  · rw [← h, coeff_aeval_monomial_one_linearCombination]
  · rw [m.coeff_eq_zero_of_lt, mul_zero]
    exact (degree_aeval_monomial_one_le c w).trans_lt
      (lt_of_le_of_ne (hP w hw) fun h' ↦ h (m.toSyn.injective h'))

/-- Write `A w = ∑ i, w i • m.degree (c i)`. If every exponent `w` of `P` satisfies `A w ≼ e`,
then `aeval c P` has leading exponent at most `e`. -/
theorem degree_aeval_le_of_forall_le {P : MvPolynomial ι R} {e : σ →₀ ℕ}
    (hP : ∀ w ∈ P.support, Finsupp.linearCombination ℕ (fun i ↦ m.degree (c i)) w ≼[m] e) :
    m.degree (aeval c P) ≼[m] e := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine m.degree_sum_le.trans (Finset.sup_le fun w hw ↦ ?_)
  conv_lhs => rw [← mul_one (P.coeff w), ← C_mul_monomial]
  rw [map_mul, aeval_C, algebraMap_eq]
  refine (m.degree_mul_le.trans ?_).trans (hP w hw)
  rw [degree_C, zero_add]
  exact degree_aeval_monomial_one_le c w

open scoped Classical in
/-- Write `A w = ∑ i, w i • m.degree (c i)`. If each `c i` with `i ∈ P.vars` has non-zero-divisor
leading coefficient and `A` is injective on the support of a nonzero polynomial `P`, then there is
an exponent `w ∈ P.support` such that `aeval c P` has leading exponent `A w` and leading coefficient
`P.coeff w * ∏ i, m.leadingCoeff (c i) ^ w i`. -/
theorem exists_mem_support_degree_aeval_eq_and_leadingCoeff_eq {P : MvPolynomial ι R}
    (hc : ∀ i ∈ P.vars, m.leadingCoeff (c i) ∈ nonZeroDivisors R)
    (hinj : Set.InjOn (Finsupp.linearCombination ℕ fun i ↦ m.degree (c i)) ↑P.support)
    (hP : P ≠ 0) :
    ∃ w ∈ P.support,
      m.degree (aeval c P) = Finsupp.linearCombination ℕ (fun i ↦ m.degree (c i)) w ∧
      m.leadingCoeff (aeval c P) =
        P.coeff w * w.prod fun i k ↦ m.leadingCoeff (c i) ^ k := by
  set A := Finsupp.linearCombination ℕ fun i ↦ m.degree (c i)
  obtain ⟨w₀, hw₀, hmax⟩ :=
    Finset.exists_max_image P.support (fun w ↦ m.toSyn (A w)) (support_nonempty.2 hP)
  have hcoeff : (aeval c P).coeff (A w₀) =
      P.coeff w₀ * w₀.prod fun i k ↦ m.leadingCoeff (c i) ^ k := by
    rw [coeff_aeval_of_forall_le hmax]
    refine Finset.sum_eq_single w₀ (fun w hw hne ↦ ?_) (fun hnot ↦ ?_)
    · obtain ⟨hw_supp, hw_eq⟩ := Finset.mem_filter.1 hw
      exact absurd (hinj hw_supp hw₀ hw_eq) hne
    · rw [Finset.mem_filter] at hnot
      exact absurd ⟨hw₀, rfl⟩ hnot
  have hprod := prod_leadingCoeff_pow_mem_nonZeroDivisors fun i hi ↦
    hc i ((mem_vars_iff_mem_support i).2 ⟨w₀, hw₀, hi⟩)
  have hmem : A w₀ ∈ (aeval c P).support := by
    rw [mem_support_iff, hcoeff, ne_eq, mul_right_mem_nonZeroDivisors_eq_zero_iff hprod]
    exact mem_support_iff.1 hw₀
  have hdeg : m.degree (aeval c P) = A w₀ :=
    m.toSyn.injective (le_antisymm (degree_aeval_le_of_forall_le hmax) (m.le_degree hmem))
  exact ⟨w₀, hw₀, hdeg, by rw [leadingCoeff, hdeg, hcoeff]⟩

open scoped Classical in
/-- If each `c i` with `i ∈ P.vars` has non-zero-divisor leading coefficient and the
leading-exponent map `w ↦ ∑ i, w i • m.degree (c i)` is injective on the support of `P ≠ 0`, then
`aeval c P ≠ 0`. -/
theorem aeval_ne_zero_of_injOn_linearCombination_degree {P : MvPolynomial ι R}
    (hc : ∀ i ∈ P.vars, m.leadingCoeff (c i) ∈ nonZeroDivisors R)
    (hinj : Set.InjOn (Finsupp.linearCombination ℕ fun i ↦ m.degree (c i)) ↑P.support)
    (hP : P ≠ 0) : aeval c P ≠ 0 := by
  obtain ⟨w, hw, -, hlc⟩ := exists_mem_support_degree_aeval_eq_and_leadingCoeff_eq hc hinj hP
  have hprod := prod_leadingCoeff_pow_mem_nonZeroDivisors fun i hi ↦
    hc i ((mem_vars_iff_mem_support i).2 ⟨w, hw, hi⟩)
  intro h
  rw [h, leadingCoeff_zero, eq_comm, mul_right_mem_nonZeroDivisors_eq_zero_iff hprod] at hlc
  exact mem_support_iff.1 hw hlc

end Substitution

/-- If `b i` is monic for every `i ∈ u.support` and every `i ∈ v.support`, and
`∑ i, u i • m.degree (b i) = ∑ i, v i • m.degree (b i)`, then
`aeval b (monomial u 1 - monomial v 1)` either vanishes or has leading exponent strictly below
this common exponent. -/
theorem aeval_monomial_sub_monomial_eq_zero_or_degree_lt [CommRing R]
    {ι : Type*} {b : ι → MvPolynomial σ R} {u v : ι →₀ ℕ}
    (hu : ∀ i ∈ u.support, m.Monic (b i)) (hv : ∀ i ∈ v.support, m.Monic (b i))
    (huv : Finsupp.linearCombination ℕ (m.degree ∘ b) u =
      Finsupp.linearCombination ℕ (m.degree ∘ b) v) :
    aeval b (monomial u (1 : R) - monomial v 1) = 0 ∨
      m.degree (aeval b (monomial u (1 : R) - monomial v 1)) ≺[m]
        Finsupp.linearCombination ℕ (m.degree ∘ b) u := by
  have hmu := monic_aeval_monomial_one hu
  have hmv := monic_aeval_monomial_one hv
  have hdeg : m.degree (aeval b (monomial u (1 : R))) =
      m.degree (aeval b (monomial v (1 : R))) := by
    simpa only [degree_aeval_monomial_one hu, degree_aeval_monomial_one hv, Function.comp_def]
      using huv
  rcases eq_or_ne (aeval b (monomial u (1 : R) - monomial v 1)) 0 with hz | hn
  · exact Or.inl hz
  · right
    have hle : m.degree (aeval b (monomial v (1 : R))) ≼[m]
        m.degree (aeval b (monomial u (1 : R))) := le_of_eq (congrArg m.toSyn hdeg.symm)
    have hcoeff : (aeval b (monomial v (1 : R))).coeff (m.degree (aeval b (monomial u (1 : R)))) =
        m.leadingCoeff (aeval b (monomial u (1 : R))) := by
      simpa only [leadingCoeff, ← hdeg] using
        hmv.leadingCoeff_eq_one.trans hmu.leadingCoeff_eq_one.symm
    have hsub : aeval b (monomial u (1 : R)) - aeval b (monomial v (1 : R)) ≠ 0 := by
      rwa [← map_sub]
    simpa only [← map_sub, degree_aeval_monomial_one hu, Function.comp_def] using
      (m.degree_sub_lt_iff hle hcoeff).2 (m.degree_ne_zero_of_sub_ne_zero hle hcoeff hsub)

/-- **Algebraic independence from leading exponents.** Over a commutative ring, if every `c i` has
non-zero-divisor leading coefficient and the leading-exponent map `w ↦ ∑ i, w i • m.degree (c i)`
is injective, then `c` is algebraically independent. -/
theorem algebraicIndependent_of_injective_linearCombination_degree [CommRing R] {ι : Type*}
    {c : ι → MvPolynomial σ R}
    (hc : ∀ i, m.leadingCoeff (c i) ∈ nonZeroDivisors R)
    (hinj : Function.Injective (Finsupp.linearCombination ℕ fun i ↦ m.degree (c i))) :
    AlgebraicIndependent R c :=
  algebraicIndependent_iff.2 fun _ hP ↦ by_contra fun hP0 ↦
    m.aeval_ne_zero_of_injOn_linearCombination_degree (fun i _ ↦ hc i) hinj.injOn hP0 hP

/-- **Algebraic independence from leading monomials.** Over a ring without zero divisors, a family
`yᵢ` of polynomials in the variables `Xᵢ` whose leading monomial for a monomial order is `Xᵢ` is
algebraically independent. -/
theorem algebraicIndependent_of_degree_eq_single [CommRing R] [NoZeroDivisors R]
    {y : σ → MvPolynomial σ R}
    (hy : ∀ i, m.degree (y i) = Finsupp.single i 1) : AlgebraicIndependent R y := by
  refine m.algebraicIndependent_of_injective_linearCombination_degree (fun i ↦ ?_) ?_
  · have hy0 : y i ≠ 0 := m.ne_zero_of_degree_ne_zero (by rw [hy]; simp)
    exact mem_nonZeroDivisors_of_ne_zero (m.leadingCoeff_ne_zero_iff.2 hy0)
  · intro u v huv
    have hid (w : σ →₀ ℕ) : Finsupp.linearCombination ℕ (fun i ↦ m.degree (y i)) w = w := by
      simp [Finsupp.linearCombination_apply, hy]
    rwa [hid, hid] at huv

end MonomialOrder
