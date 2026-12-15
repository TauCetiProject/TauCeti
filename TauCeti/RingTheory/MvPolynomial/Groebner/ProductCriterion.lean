/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger
import TauCeti.Data.Finsupp.Order

/-!
# Buchberger's first criterion

Pairs with coprime leading monomials can be omitted from Buchberger's test for a Gröbner
basis. Here coprimality means that the pointwise infimum of the leading exponents is zero.
When the nonzero members of such a pair have regular leading coefficients, writing `g'` and
`h'` for the tails of `g` and `h` gives the standard representation
`S(g, h) = g' * h - h' * g`. If the two products are nonzero, their leading monomials differ,
so neither product has degree above the degree of the difference.

The product criterion asserts that zero *is a remainder*. A particular division order need
not produce zero. The criterion holds over a ring without zero divisors and, more generally,
when the nonzero polynomials of the pair have regular leading coefficients. This includes the unit
leading coefficients of `MonomialOrder.isGroebnerBasis_span_iff_isRemainder_sPolynomial_zero`.

## References

* T. Becker and V. Weispfenning, *Gröbner Bases*, Lemma 5.66 and Theorem 5.68.
* D. Cox, J. Little and D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed.,
  §2.9, Proposition 4 and Exercise 3.
* For a related formalization see lean-POLY, `POLY/Groebner/FirstCriterion.lean`.
-/

public section

namespace MonomialOrder

open MvPolynomial

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ} {G : Set (MvPolynomial σ R)}
  {g h : MvPolynomial σ R}

/-- For coprime leading monomials, the S-polynomial is the difference of the two products
of each polynomial's tail with the other polynomial. -/
theorem sPolynomial_eq_sub_leadingTerm_mul_sub_sub_leadingTerm_mul_of_degree_inf_degree_eq_zero
    (m : MonomialOrder σ) (hgh : m.degree g ⊓ m.degree h = 0) :
    m.sPolynomial g h = (g - m.leadingTerm g) * h - (h - m.leadingTerm h) * g := by
  rw [sPolynomial, (m.degree g).tsub_eq_left_of_inf_eq_zero hgh,
    (m.degree h).tsub_eq_left_of_inf_eq_zero ((inf_comm _ _).trans hgh), leadingTerm, leadingTerm]
  ring

-- A common leading exponent of the two products would force the leading monomial of
-- g to divide that of its own tail, since subtracting the exponent of h leaves it unchanged.
private theorem tail_mul_bound (hgh : m.degree g ⊓ m.degree h = 0)
    (hg : m.leadingCoeff g ∈ nonZeroDivisors R) (hh : m.leadingCoeff h ∈ nonZeroDivisors R) :
    (m.toWithBotSyn (m.withBotDegree h) + m.toWithBotSyn (m.withBotDegree (g - m.leadingTerm g))) ⊔
    (m.toWithBotSyn (m.withBotDegree g) + m.toWithBotSyn (m.withBotDegree (h - m.leadingTerm h))) ≤
      m.toWithBotSyn (m.withBotDegree ((g - m.leadingTerm g) * h - (h - m.leadingTerm h) * g)) := by
  suffices m.toWithBotSyn (m.withBotDegree ((g - m.leadingTerm g) * h)) ⊔
      m.toWithBotSyn (m.withBotDegree ((h - m.leadingTerm h) * g)) ≤
      m.toWithBotSyn (m.withBotDegree ((g - m.leadingTerm g) * h - (h - m.leadingTerm h) * g)) by
    simpa only [m.withBotDegree_mul_of_right_mem_nonZeroDivisors hh,
      m.withBotDegree_mul_of_right_mem_nonZeroDivisors hg, map_add, add_comm] using this
  by_cases hg' : g - m.leadingTerm g = 0
  · simp [hg']
  by_cases hh' : h - m.leadingTerm h = 0
  · simp [hh']
  have hne : m.degree ((g - m.leadingTerm g) * h) ≠ m.degree ((h - m.leadingTerm h) * g) := by
    rw [m.degree_mul_of_right_mem_nonZeroDivisors hg' hh,
      m.degree_mul_of_right_mem_nonZeroDivisors hh' hg]
    intro he
    have hle : m.degree g - m.degree h ≤ m.degree (g - m.leadingTerm g) :=
      tsub_le_iff_right.mpr (he.symm ▸ le_add_self)
    rw [(m.degree g).tsub_eq_left_of_inf_eq_zero hgh] at hle
    exact (m.degree_sub_leadingTerm_lt_degree
      (m.degree_ne_zero_of_sub_leadingTerm_ne_zero hg')).not_ge (m.toSyn_monotone hle)
  have hdiff := sub_ne_zero.mpr (ne_of_apply_ne m.degree hne)
  simp only [sup_le_iff, m.withBotDegree_le_withBotDegree_iff_of_ne_zero _ hdiff]
  rw [sub_eq_add_neg (_ * h) (_ * g), m.degree_add_of_ne (by simpa using hne), degree_neg]
  exact ⟨le_sup_left, le_sup_right⟩

/-- Buchberger's product criterion for a pair whose nonzero members have regular leading
coefficients. No condition is needed on the other divisors. -/
theorem isRemainder_sPolynomial_zero_of_degree_inf_degree_eq_zero_of_mem_nonZeroDivisors
    (hgh : m.degree g ⊓ m.degree h = 0) (hg : g ∈ G) (hh : h ∈ G)
    (hg' : g ≠ 0 → m.leadingCoeff g ∈ nonZeroDivisors R)
    (hh' : h ≠ 0 → m.leadingCoeff h ∈ nonZeroDivisors R) :
    m.IsRemainder (m.sPolynomial g h) G 0 := by
  rcases eq_or_ne g 0 with rfl | hg₀
  · simp
  rcases eq_or_ne h 0 with rfl | hh₀
  · simp
  rcases eq_or_ne g h with rfl | hne
  · simp
  have hbound := tail_mul_bound hgh (hg' hg₀) (hh' hh₀)
  rw [m.sPolynomial_eq_sub_leadingTerm_mul_sub_sub_leadingTerm_mul_of_degree_inf_degree_eq_zero hgh,
    isRemainder_iff]
  refine ⟨⟨Finsupp.single (⟨h, hh⟩ : G) (g - m.leadingTerm g) -
    Finsupp.single (⟨g, hg⟩ : G) (h - m.leadingTerm h), ?_, fun b ↦ ?_⟩, by simp⟩
  · simp [Finsupp.linearCombination_single, sub_mul]
  -- Only the two chosen divisors have potentially nonzero coefficients.
  have hneG : (⟨g, hg⟩ : G) ≠ ⟨h, hh⟩ := ne_of_apply_ne Subtype.val hne
  rcases eq_or_ne b ⟨h, hh⟩ with rfl | bh
  · simpa [Finsupp.single_eq_of_ne hneG.symm] using le_sup_left.trans hbound
  rcases eq_or_ne b ⟨g, hg⟩ with rfl | bg
  · simpa [Finsupp.single_eq_of_ne hneG, withBotDegree_neg, -neg_sub] using
      le_sup_right.trans hbound
  simp [Finsupp.single_eq_of_ne bh, Finsupp.single_eq_of_ne bg]

/-- **Buchberger's first criterion.** Over a ring without zero divisors, if two polynomials
have coprime leading monomials, zero is a remainder of their S-polynomial with respect to
any set containing both polynomials. -/
theorem isRemainder_sPolynomial_zero_of_degree_inf_degree_eq_zero [NoZeroDivisors R]
    (hgh : m.degree g ⊓ m.degree h = 0) (hg : g ∈ G) (hh : h ∈ G) :
    m.IsRemainder (m.sPolynomial g h) G 0 :=
  isRemainder_sPolynomial_zero_of_degree_inf_degree_eq_zero_of_mem_nonZeroDivisors hgh hg hh
    (fun h₀ ↦ mem_nonZeroDivisors_of_ne_zero (m.leadingCoeff_ne_zero_iff.mpr h₀))
    (fun h₀ ↦ mem_nonZeroDivisors_of_ne_zero (m.leadingCoeff_ne_zero_iff.mpr h₀))

/-- Buchberger's test only needs distinct pairs with noncoprime leading monomials when the
nonzero members of the generating set have unit leading coefficients. -/
theorem isGroebnerBasis_span_iff_pairwise_degree_inf_degree_ne_zero_imp_isRemainder_sPolynomial_zero
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    m.IsGroebnerBasis G (Ideal.span G) ↔
      G.Pairwise fun g h ↦ m.degree g ⊓ m.degree h ≠ 0 → m.IsRemainder (m.sPolynomial g h) G 0 := by
  refine ⟨fun h _ hg _ hh _ _ ↦ h.isRemainder_sPolynomial_zero hg hh, fun h ↦ ?_⟩
  apply isGroebnerBasis_span_of_isRemainder_sPolynomial_zero hG
  intro g hg f hf
  rcases eq_or_ne g f with rfl | hne
  · simp
  by_cases hd : m.degree g ⊓ m.degree f = 0
  · exact isRemainder_sPolynomial_zero_of_degree_inf_degree_eq_zero_of_mem_nonZeroDivisors
      hd hg hf (fun h₀ ↦ (hG g hg h₀).mem_nonZeroDivisors)
      (fun h₀ ↦ (hG f hf h₀).mem_nonZeroDivisors)
  exact h hg hf hne hd

/-- A set of polynomials with pairwise coprime leading monomials is a Gröbner basis of its
span if its nonzero members have unit leading coefficients. -/
theorem isGroebnerBasis_span_of_pairwise_degree_inf_degree_eq_zero
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hp : G.Pairwise fun g h ↦ m.degree g ⊓ m.degree h = 0) :
    m.IsGroebnerBasis G (Ideal.span G) :=
  (isGroebnerBasis_span_iff_pairwise_degree_inf_degree_ne_zero_imp_isRemainder_sPolynomial_zero
    hG).2
    fun _ hg _ hh hne hd ↦ (hd (hp hg hh hne)).elim

end MonomialOrder
