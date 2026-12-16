/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-!
# `t`-representations and Buchberger's second criterion

Let `m` be a monomial order on `σ →₀ ℕ` and let `G` be a set of multivariate polynomials. A
`t`-representation of `f` with respect to `G` is a finite sum `f = ∑ q_b * b` over `b ∈ G` with
`deg b + deg q_b ≤ t` for each `b` with `q_b ≠ 0`.

## Main definitions

* `MonomialOrder.HasTRepresentation m G t f`: `f` has a `t`-representation with respect to `G`.
* `MonomialOrder.HasRepresentationBelowLcm m G g₁ g₂`: the S-polynomial of `g₁` and `g₂` is `0`
  or has a `t`-representation for some `t` strictly below `deg g₁ ⊔ deg g₂`.

## Main statements

* `MonomialOrder.isRemainder_zero_iff_hasTRepresentation`: `0` is a remainder of `f` on division
  by `G` if and only if `f` has a `deg f`-representation with respect to `G`.
* `MonomialOrder.HasTRepresentation.mono`, `MonomialOrder.HasTRepresentation.add`,
  `MonomialOrder.HasTRepresentation.monomial_mul` and `MonomialOrder.hasTRepresentation_zero`:
  the bound of a `t`-representation can be raised, representations with the same bound add, a
  multiplication by `c X^a` raises the bound by `a`, and `0` has a `t`-representation for each `t`.
* `MonomialOrder.hasRepresentationBelowLcm_of_degree_le_sup`: **Buchberger's second criterion**,
  if `p` has a unit leading coefficient, `deg p ≤ deg g₁ ⊔ deg g₂`, and `S(g₁, p)` and `S(p, g₂)`
  have representations below their lcms, then so does `S(g₁, g₂)`.

## References

* T. Becker and V. Weispfenning, *Gröbner Bases: A Computational Approach to Commutative Algebra*,
  Springer GTM 141, 1993: the definition of `t`-representations and the remark after it, p. 219;
  Proposition 5.70, pp. 223-224.
* C. Eder and J.-C. Faugère, A survey on signature-based Gröbner basis computations,
  arXiv:1404.1774v1 (2014): Definition 2.6, p. 6; Lemma 12.2 (chain criterion), p. 36.
-/

public section

namespace MonomialOrder

open MvPolynomial

variable {σ R : Type*} (m : MonomialOrder σ)

section CommSemiring

variable [CommSemiring R]

/-- A `t`-representation of `f` with respect to `G`: `f = ∑ q_b b` with finitely many nonzero
`q_b`, and `deg b + deg q_b ≤ t` for every `b` with `q_b ≠ 0`. -/
def HasTRepresentation (G : Set (MvPolynomial σ R)) (t : σ →₀ ℕ) (f : MvPolynomial σ R) :
    Prop :=
  ∃ q : G →₀ MvPolynomial σ R,
    f = Finsupp.linearCombination (MvPolynomial σ R) (fun b : G ↦ (b : MvPolynomial σ R)) q ∧
      ∀ b : G, q b ≠ 0 → m.toSyn (m.degree (b : MvPolynomial σ R) + m.degree (q b)) ≤ m.toSyn t

variable {m} {G : Set (MvPolynomial σ R)} {t t' : σ →₀ ℕ} {f f₁ f₂ : MvPolynomial σ R}

/-- Unfolding lemma for `MonomialOrder.HasTRepresentation`. -/
theorem hasTRepresentation_iff : HasTRepresentation m G t f ↔
    ∃ q : G →₀ MvPolynomial σ R,
      f = Finsupp.linearCombination (MvPolynomial σ R) (fun b : G ↦ (b : MvPolynomial σ R)) q ∧
        ∀ b : G, q b ≠ 0 →
          m.toSyn (m.degree (b : MvPolynomial σ R) + m.degree (q b)) ≤ m.toSyn t :=
  Iff.rfl

/-- The polynomial `0` has a `t`-representation for every `t`. -/
@[simp]
theorem hasTRepresentation_zero : HasTRepresentation m G t 0 :=
  ⟨0, by rw [map_zero], fun _ h ↦ (h Finsupp.zero_apply).elim⟩

/-- A member `b` of `G` has a `deg b`-representation with respect to `G`. -/
theorem hasTRepresentation_of_mem {b : MvPolynomial σ R} (hb : b ∈ G) :
    HasTRepresentation m G (m.degree b) b := by
  refine ⟨Finsupp.single ⟨b, hb⟩ 1, by rw [Finsupp.linearCombination_single, one_smul],
    fun b' hb' ↦ ?_⟩
  obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 hb'
  simp

/-- A `t`-representation is a `t'`-representation for every `t' ≥ t`. -/
theorem HasTRepresentation.mono (h : HasTRepresentation m G t f)
    (hle : m.toSyn t ≤ m.toSyn t') : HasTRepresentation m G t' f := by
  obtain ⟨q, hq, hdeg⟩ := h
  exact ⟨q, hq, fun b hb ↦ (hdeg b hb).trans hle⟩

/-- `t`-representations add. -/
theorem HasTRepresentation.add (h₁ : HasTRepresentation m G t f₁)
    (h₂ : HasTRepresentation m G t f₂) : HasTRepresentation m G t (f₁ + f₂) := by
  obtain ⟨q₁, rfl, h₁⟩ := h₁
  obtain ⟨q₂, rfl, h₂⟩ := h₂
  refine ⟨q₁ + q₂, (map_add _ _ _).symm, fun b hb ↦ ?_⟩
  rw [Finsupp.add_apply] at hb ⊢
  by_cases hb₁ : q₁ b = 0
  · rw [hb₁, zero_add] at hb ⊢
    exact h₂ b hb
  by_cases hb₂ : q₂ b = 0
  · rw [hb₂, add_zero]
    exact h₁ b hb₁
  have hle := m.degree_add_le (f := q₁ b) (g := q₂ b)
  have hb₁' := h₁ b hb₁
  have hb₂' := h₂ b hb₂
  rw [map_add] at hb₁' hb₂' ⊢
  rcases le_total (m.toSyn (m.degree (q₁ b))) (m.toSyn (m.degree (q₂ b))) with h | h
  · rw [max_eq_right h] at hle
    exact le_trans (by gcongr) hb₂'
  · rw [max_eq_left h] at hle
    exact le_trans (by gcongr) hb₁'

/-- A multiplication by the term `c X^a` raises the bound of a `t`-representation by `a`. -/
theorem HasTRepresentation.monomial_mul (h : HasTRepresentation m G t f) (a : σ →₀ ℕ) (c : R) :
    HasTRepresentation m G (a + t) (monomial a c * f) := by
  obtain ⟨q, rfl, hq⟩ := h
  refine ⟨monomial a c • q, by rw [map_smul, smul_eq_mul], fun b hb ↦ ?_⟩
  rw [Finsupp.smul_apply, smul_eq_mul] at hb ⊢
  have hqb : q b ≠ 0 := fun h0 ↦ hb (by rw [h0, mul_zero])
  have h1 := m.toSyn_degree_monomial_mul_le a c (q b)
  have h2 := hq b hqb
  rw [map_add] at h1 h2 ⊢
  rw [map_add]
  calc m.toSyn (m.degree (b : MvPolynomial σ R)) + m.toSyn (m.degree (monomial a c * q b))
      ≤ m.toSyn (m.degree (b : MvPolynomial σ R)) + (m.toSyn a + m.toSyn (m.degree (q b))) := by
        gcongr
    _ = m.toSyn a + (m.toSyn (m.degree (b : MvPolynomial σ R)) + m.toSyn (m.degree (q b))) :=
        add_left_comm _ _ _
    _ ≤ m.toSyn a + m.toSyn t := by gcongr

/-- The entries of `g` at the elements `b = 0` of `G` add `g b • 0 = 0` to the linear
combination, so the filter that removes them does not change it. -/
private theorem linearCombination_filter_ne_zero
    [DecidablePred fun b : G ↦ (b : MvPolynomial σ R) ≠ 0] (g : G →₀ MvPolynomial σ R) :
    Finsupp.linearCombination (MvPolynomial σ R) (fun b : G ↦ (b : MvPolynomial σ R))
        (g.filter fun b ↦ (b : MvPolynomial σ R) ≠ 0) =
      Finsupp.linearCombination (MvPolynomial σ R) (fun b : G ↦ (b : MvPolynomial σ R)) g := by
  have h₁ : g.filter (fun b : G ↦ (b : MvPolynomial σ R) ≠ 0) ∈
      Finsupp.supported (MvPolynomial σ R) (MvPolynomial σ R) (g.support : Set G) := by
    rw [Finsupp.mem_supported, Finsupp.support_filter]
    exact Finset.coe_subset.2 (Finset.filter_subset _ _)
  rw [Finsupp.linearCombination_apply_of_mem_supported _ h₁,
    Finsupp.linearCombination_apply_of_mem_supported _ (Finsupp.mem_supported_support _ g)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : (b : MvPolynomial σ R) = 0
  · rw [hb, smul_zero, smul_zero]
  · rw [Finsupp.filter_apply_pos (fun b : G ↦ (b : MvPolynomial σ R) ≠ 0) g hb]

/-- `0` is a remainder of `f` on division by `G`, in the sense of `MonomialOrder.IsRemainder`, if
and only if `f` has a `deg f`-representation with respect to `G`. -/
theorem isRemainder_zero_iff_hasTRepresentation :
    m.IsRemainder f G 0 ↔ HasTRepresentation m G (m.degree f) f := by
  classical
  rcases eq_or_ne f 0 with rfl | hf
  · simpa only [isRemainder_zero_left_iff, true_iff] using hasTRepresentation_zero
  refine ⟨fun h ↦ ?_, fun ⟨q, hq, hdeg⟩ ↦
    isRemainder_iff.2 ⟨⟨q, by rw [add_zero]; exact hq, fun b ↦ ?_⟩, by simp⟩⟩
  · obtain ⟨g, hg, hdeg⟩ := h.exists_linearCombination
    refine ⟨g.filter fun b ↦ (b : MvPolynomial σ R) ≠ 0, ?_, fun b hb ↦ ?_⟩
    · rw [hg, add_zero, linearCombination_filter_ne_zero]
    · have hb0 : (b : MvPolynomial σ R) ≠ 0 := fun h0 ↦
        hb (Finsupp.filter_apply_neg (fun b : G ↦ (b : MvPolynomial σ R) ≠ 0) g (not_not.2 h0))
      rw [Finsupp.filter_apply_pos (fun b : G ↦ (b : MvPolynomial σ R) ≠ 0) g hb0] at hb ⊢
      rw [map_add]
      exact (toWithBotSyn_withBotDegree_add_le_iff hb0 hb hf).1 (hdeg b)
  · by_cases hb0 : (b : MvPolynomial σ R) = 0
    · simp [hb0]
    by_cases hqb : q b = 0
    · simp [hqb]
    rw [toWithBotSyn_withBotDegree_add_le_iff hb0 hqb hf, ← map_add]
    exact hdeg b hqb

/-- If `f` is `0` or has a `t`-representation with `t < L`, then `c X^a * f` is `0` or has a
`t`-representation with `t < a + L`. -/
theorem eq_zero_or_hasTRepresentation_monomial_mul {L : σ →₀ ℕ} {f : MvPolynomial σ R}
    (h : f = 0 ∨ ∃ t, m.toSyn t < m.toSyn L ∧ HasTRepresentation m G t f) (a : σ →₀ ℕ) (c : R) :
    monomial a c * f = 0 ∨
      ∃ t, m.toSyn t < m.toSyn (a + L) ∧ HasTRepresentation m G t (monomial a c * f) := by
  rcases h with rfl | ⟨t, ht, h⟩
  · exact Or.inl (mul_zero _)
  · refine Or.inr ⟨a + t, ?_, h.monomial_mul a c⟩
    rw [map_add, map_add]
    gcongr

/-- If `f₁` and `f₂` are `0` or have `t`-representations with `t < L`, then so is `f₁ + f₂`. -/
theorem eq_zero_or_hasTRepresentation_add {L : σ →₀ ℕ} {f₁ f₂ : MvPolynomial σ R}
    (h₁ : f₁ = 0 ∨ ∃ t, m.toSyn t < m.toSyn L ∧ HasTRepresentation m G t f₁)
    (h₂ : f₂ = 0 ∨ ∃ t, m.toSyn t < m.toSyn L ∧ HasTRepresentation m G t f₂) :
    f₁ + f₂ = 0 ∨ ∃ t, m.toSyn t < m.toSyn L ∧ HasTRepresentation m G t (f₁ + f₂) := by
  rcases h₁ with rfl | ⟨t₁, ht₁, h₁⟩
  · rwa [zero_add]
  rcases h₂ with rfl | ⟨t₂, ht₂, h₂⟩
  · rw [add_zero]
    exact Or.inr ⟨t₁, ht₁, h₁⟩
  rcases le_total (m.toSyn t₁) (m.toSyn t₂) with h | h
  · exact Or.inr ⟨t₂, ht₂, (h₁.mono h).add h₂⟩
  · exact Or.inr ⟨t₁, ht₁, h₁.add (h₂.mono h)⟩

end CommSemiring

section CommRing

variable [CommRing R]

/-- The S-polynomial of `g₁` and `g₂` is `0` or has a `t`-representation with respect to `G` for
some `t` strictly below `deg g₁ ⊔ deg g₂`, the lcm of the leading monomials. -/
def HasRepresentationBelowLcm (G : Set (MvPolynomial σ R)) (g₁ g₂ : MvPolynomial σ R) : Prop :=
  m.sPolynomial g₁ g₂ = 0 ∨
    ∃ t, m.toSyn t < m.toSyn (m.degree g₁ ⊔ m.degree g₂) ∧
      HasTRepresentation m G t (m.sPolynomial g₁ g₂)

variable {m} {G : Set (MvPolynomial σ R)}

/-- Unfolding lemma for `MonomialOrder.HasRepresentationBelowLcm`. -/
theorem hasRepresentationBelowLcm_iff {g₁ g₂ : MvPolynomial σ R} :
    HasRepresentationBelowLcm m G g₁ g₂ ↔ m.sPolynomial g₁ g₂ = 0 ∨
      ∃ t, m.toSyn t < m.toSyn (m.degree g₁ ⊔ m.degree g₂) ∧
        HasTRepresentation m G t (m.sPolynomial g₁ g₂) :=
  Iff.rfl

/-- **Buchberger's second criterion.** If the leading coefficient of `p` is a unit, its leading
monomial divides `lcm(lm g₁, lm g₂)`, and `S(g₁, p)` and `S(p, g₂)` have representations below
their lcms, then so does `S(g₁, g₂)`. -/
theorem hasRepresentationBelowLcm_of_degree_le_sup {g₁ g₂ p : MvPolynomial σ R}
    (hp : IsUnit (m.leadingCoeff p)) (hle : m.degree p ≤ m.degree g₁ ⊔ m.degree g₂)
    (h₁ : HasRepresentationBelowLcm m G g₁ p) (h₂ : HasRepresentationBelowLcm m G p g₂) :
    HasRepresentationBelowLcm m G g₁ g₂ := by
  have e₁ : m.degree g₁ ⊔ m.degree g₂ - m.degree g₁ ⊔ m.degree p + m.degree g₁ ⊔ m.degree p =
      m.degree g₁ ⊔ m.degree g₂ := tsub_add_cancel_of_le (sup_le le_sup_left hle)
  have e₂ : m.degree g₁ ⊔ m.degree g₂ - m.degree p ⊔ m.degree g₂ + m.degree p ⊔ m.degree g₂ =
      m.degree g₁ ⊔ m.degree g₂ := tsub_add_cancel_of_le (sup_le hle le_sup_right)
  have H₁ := eq_zero_or_hasTRepresentation_monomial_mul h₁
    (m.degree g₁ ⊔ m.degree g₂ - m.degree g₁ ⊔ m.degree p) (m.leadingCoeff g₂)
  have H₂ := eq_zero_or_hasTRepresentation_monomial_mul h₂
    (m.degree g₁ ⊔ m.degree g₂ - m.degree p ⊔ m.degree g₂) (m.leadingCoeff g₁)
  rw [e₁] at H₁
  rw [e₂] at H₂
  have H := eq_zero_or_hasTRepresentation_monomial_mul
    (eq_zero_or_hasTRepresentation_add H₁ H₂) 0 (↑hp.unit⁻¹ : R)
  have hS : monomial 0 (↑hp.unit⁻¹ : R) * (C (m.leadingCoeff p) * m.sPolynomial g₁ g₂) =
      m.sPolynomial g₁ g₂ := by
    simp only [← C_apply, ← mul_assoc, ← C_mul, hp.val_inv_mul, C_1, one_mul]
  rw [m.C_leadingCoeff_mul_sPolynomial hle] at hS
  rw [hasRepresentationBelowLcm_iff]
  simpa only [hS, zero_add] using H

/-- If `S(g₁, p) = 0`, then a representation of `S(p, g₂)` below its lcm gives one of
`S(g₁, g₂)`. -/
example {g₁ g₂ p : MvPolynomial σ R} (hp : IsUnit (m.leadingCoeff p))
    (hle : m.degree p ≤ m.degree g₁ ⊔ m.degree g₂) (h₁ : m.sPolynomial g₁ p = 0)
    (h₂ : HasRepresentationBelowLcm m G p g₂) : HasRepresentationBelowLcm m G g₁ g₂ :=
  hasRepresentationBelowLcm_of_degree_le_sup hp hle (Or.inl h₁) h₂

end CommRing

end MonomialOrder
