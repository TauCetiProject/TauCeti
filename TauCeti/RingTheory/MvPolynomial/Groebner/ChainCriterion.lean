/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Representation

/-!
# Buchberger's second criterion

Let `m` be a monomial order and `G` a set of multivariate polynomials. Buchberger's second
criterion, the *chain criterion*, lets the test of Buchberger's criterion with representations
below the lcm (`MonomialOrder.isGroebnerBasis_span_of_forall_hasRepresentationBelowLcm`) skip a
pair `g₁, g₂`: if a third polynomial `p` with unit leading coefficient has leading monomial
dividing `lcm(lm g₁, lm g₂)`, and the pairs `g₁, p` and `p, g₂` pass the test, so does `g₁, g₂`.

Writing `a`, `b`, `c` for the leading coefficients of `g₁`, `p`, `g₂`, and `s₁`, `s₂` for the
exponents with `s₁ + lcm(lm g₁, lm p) = lcm(lm g₁, lm g₂) = s₂ + lcm(lm p, lm g₂)`, Mathlib's
S-polynomial, which does not divide by leading coefficients, satisfies

`b • S(g₁, g₂) = c X^s₁ S(g₁, p) + a X^s₂ S(p, g₂)`

(`MonomialOrder.smul_sPolynomial_eq_monomial_mul_sPolynomial_add_monomial_mul_sPolynomial`).
Multiplying the two given representations by these terms keeps them strictly below
`lcm(lm g₁, lm g₂)`, and dividing by the unit `b` gives the conclusion.

## Main results

* `MonomialOrder.smul_sPolynomial_eq_monomial_mul_sPolynomial_add_monomial_mul_sPolynomial`: the
  three-term identity of S-polynomials above.
* `MonomialOrder.hasRepresentationBelowLcm_of_degree_le_sup`: **Buchberger's second criterion**.

## References

* T. Becker, V. Weispfenning, *Gröbner Bases*, Graduate Texts in Mathematics 141, Springer,
  1993, Exercise 5.69 and Proposition 5.70.
* C. Eder, J.-C. Faugère, *A survey on signature-based algorithms for computing Gröbner bases*,
  J. Symbolic Comput. 80 (2017), Lemma 12.2 (the chain criterion).
-/

public section

namespace MonomialOrder

open MvPolynomial

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ} {G : Set (MvPolynomial σ R)}

/-- **The three-term identity of S-polynomials.** If the leading monomial of `p` divides
`lcm(lm g₁, lm g₂)`, then `lc(p) • S(g₁, g₂) = lc(g₂) X^s₁ S(g₁, p) + lc(g₁) X^s₂ S(p, g₂)`, where
`s₁ = lcm(lm g₁, lm g₂) - lcm(lm g₁, lm p)` and `s₂ = lcm(lm g₁, lm g₂) - lcm(lm p, lm g₂)`. -/
theorem smul_sPolynomial_eq_monomial_mul_sPolynomial_add_monomial_mul_sPolynomial
    (m : MonomialOrder σ) {g₁ g₂ p : MvPolynomial σ R}
    (hle : m.degree p ≤ m.degree g₁ ⊔ m.degree g₂) :
    m.leadingCoeff p • m.sPolynomial g₁ g₂ =
      monomial (m.degree g₁ ⊔ m.degree g₂ - m.degree g₁ ⊔ m.degree p) (m.leadingCoeff g₂) *
          m.sPolynomial g₁ p +
        monomial (m.degree g₁ ⊔ m.degree g₂ - m.degree p ⊔ m.degree g₂) (m.leadingCoeff g₁) *
          m.sPolynomial p g₂ := by
  simp only [sPolynomial_def]
  generalize m.degree g₁ = d₁ at hle ⊢
  generalize m.degree g₂ = d₂ at hle ⊢
  generalize m.degree p = d at hle ⊢
  have hL₁ : d₁ ⊔ d ≤ d₁ ⊔ d₂ := sup_le le_sup_left hle
  have hL₂ : d ⊔ d₂ ≤ d₁ ⊔ d₂ := sup_le hle le_sup_right
  -- The exponents of the products of monomials on the right-hand side.
  have e₁ : d₁ ⊔ d₂ - d₁ ⊔ d + (d₁ ⊔ d - d₁) = d₁ ⊔ d₂ - d₁ :=
    tsub_add_tsub_cancel hL₁ le_sup_left
  have e₂ : d₁ ⊔ d₂ - d₁ ⊔ d + (d₁ ⊔ d - d) = d₁ ⊔ d₂ - d :=
    tsub_add_tsub_cancel hL₁ le_sup_right
  have e₃ : d₁ ⊔ d₂ - d ⊔ d₂ + (d ⊔ d₂ - d) = d₁ ⊔ d₂ - d :=
    tsub_add_tsub_cancel hL₂ le_sup_left
  have e₄ : d₁ ⊔ d₂ - d ⊔ d₂ + (d ⊔ d₂ - d₂) = d₁ ⊔ d₂ - d₂ :=
    tsub_add_tsub_cancel hL₂ le_sup_right
  simp only [mul_sub, ← mul_assoc, monomial_mul_monomial, smul_sub, smul_eq_C_mul, C_mul_monomial,
    e₁, e₂, e₃, e₄, mul_comm (m.leadingCoeff p), mul_comm (m.leadingCoeff g₂) (m.leadingCoeff g₁)]
  ring

/-- The polynomials that are `0` or have a `t`-representation by `G` for some `t < L` are closed
under addition. -/
private theorem eq_zero_or_exists_hasTRepresentation_add {L : σ →₀ ℕ}
    {f₁ f₂ : MvPolynomial σ R}
    (h₁ : f₁ = 0 ∨ ∃ t, m.toSyn t < m.toSyn L ∧ HasTRepresentation m G t f₁)
    (h₂ : f₂ = 0 ∨ ∃ t, m.toSyn t < m.toSyn L ∧ HasTRepresentation m G t f₂) :
    f₁ + f₂ = 0 ∨ ∃ t, m.toSyn t < m.toSyn L ∧ HasTRepresentation m G t (f₁ + f₂) := by
  obtain rfl | ⟨t₁, ht₁, h₁⟩ := h₁
  · rwa [zero_add]
  obtain rfl | ⟨t₂, ht₂, h₂⟩ := h₂
  · rw [add_zero]
    exact .inr ⟨t₁, ht₁, h₁⟩
  refine .inr ⟨m.toSyn.symm (m.toSyn t₁ ⊔ m.toSyn t₂), by simpa using ⟨ht₁, ht₂⟩, ?_⟩
  exact (h₁.mono (by simp)).add (h₂.mono (by simp))

/-- A term multiple `c X^s * S(g, g')` of an S-polynomial with a representation below
`lcm(lm g, lm g')` is `0` or has a representation below `L = s + lcm(lm g, lm g')`. -/
private theorem eq_zero_or_exists_hasTRepresentation_monomial_mul {g g' : MvPolynomial σ R}
    (h : HasRepresentationBelowLcm m G g g') {s L : σ →₀ ℕ}
    (hs : s + m.degree g ⊔ m.degree g' = L) (c : R) :
    monomial s c * m.sPolynomial g g' = 0 ∨
      ∃ t, m.toSyn t < m.toSyn L ∧
        HasTRepresentation m G t (monomial s c * m.sPolynomial g g') := by
  obtain h0 | ⟨t, ht, h⟩ := hasRepresentationBelowLcm_iff.1 h
  · rw [h0, mul_zero]
    exact .inl rfl
  refine .inr ⟨s + t, ?_, h.monomial_mul s c⟩
  rw [← hs, map_add, map_add]
  gcongr

/-- **Buchberger's second criterion.** If the leading coefficient of `p` is a unit, the leading
monomial of `p` divides `lcm(lm g₁, lm g₂)`, and the S-polynomials `S(g₁, p)` and `S(p, g₂)` have
representations by `G` below the lcm of their leading monomials, then so does `S(g₁, g₂)`. -/
theorem hasRepresentationBelowLcm_of_degree_le_sup {g₁ g₂ p : MvPolynomial σ R}
    (hp : IsUnit (m.leadingCoeff p)) (hle : m.degree p ≤ m.degree g₁ ⊔ m.degree g₂)
    (h₁ : HasRepresentationBelowLcm m G g₁ p) (h₂ : HasRepresentationBelowLcm m G p g₂) :
    HasRepresentationBelowLcm m G g₁ g₂ := by
  obtain ⟨u, hu⟩ := hp
  have hL₁ : m.degree g₁ ⊔ m.degree p ≤ m.degree g₁ ⊔ m.degree g₂ := sup_le le_sup_left hle
  have hL₂ : m.degree p ⊔ m.degree g₂ ≤ m.degree g₁ ⊔ m.degree g₂ := sup_le hle le_sup_right
  have key := eq_zero_or_exists_hasTRepresentation_add
    (eq_zero_or_exists_hasTRepresentation_monomial_mul h₁ (tsub_add_cancel_of_le hL₁)
      (m.leadingCoeff g₂))
    (eq_zero_or_exists_hasTRepresentation_monomial_mul h₂ (tsub_add_cancel_of_le hL₂)
      (m.leadingCoeff g₁))
  rw [← m.smul_sPolynomial_eq_monomial_mul_sPolynomial_add_monomial_mul_sPolynomial hle, ← hu]
    at key
  -- Divide by the unit leading coefficient of `p`.
  have hS : m.sPolynomial g₁ g₂ = (↑u⁻¹ : R) • ((u : R) • m.sPolynomial g₁ g₂) := by
    rw [smul_smul, Units.inv_mul, one_smul]
  rw [hasRepresentationBelowLcm_iff, hS]
  obtain h0 | ⟨t, ht, h⟩ := key
  · rw [h0, smul_zero]
    exact .inl rfl
  · exact .inr ⟨t, ht, h.smul _⟩

end MonomialOrder
