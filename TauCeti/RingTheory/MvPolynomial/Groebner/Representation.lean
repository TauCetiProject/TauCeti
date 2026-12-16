/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic

/-!
# Representations below a bound

Let `m` be a monomial order on `σ →₀ ℕ`, `G` a set of multivariate polynomials and `t` an exponent.
A *`t`-representation* of `f` by `G` writes `f = ∑ q_b * b` with finitely many nonzero `q_b`,
each satisfying `deg b + deg q_b ≤ t`. A remainder `0` of `f` on division by `G` is exactly a
`deg f`-representation, a *standard representation*. Representations with a bound `t` above
`deg f` are what an S-polynomial needs in the refined form of Buchberger's criterion: it suffices
that every S-polynomial `S(g₁, g₂)` of members of `G` has a representation strictly below
`lcm(lm g₁, lm g₂)`, which is weaker than a remainder `0`.

## Main definitions

* `MonomialOrder.HasTRepresentation m G t f`: `f` has a `t`-representation by `G`.
* `MonomialOrder.HasRepresentationBelowLcm m G g₁ g₂`: the S-polynomial of `g₁` and `g₂` is `0`
  or has a `t`-representation by `G` for some `t < lcm(lm g₁, lm g₂)`.

## Main results

* `MonomialOrder.isRemainder_zero_iff_hasTRepresentation`: `0` is a remainder of `f` on division
  by `G` if and only if `f` has a `deg f`-representation by `G`.
* `MonomialOrder.HasTRepresentation.add`, `MonomialOrder.HasTRepresentation.smul` and
  `MonomialOrder.HasTRepresentation.monomial_mul`: `t`-representations add, are stable under
  scalars, and a term `c X^a` shifts the bound by `a`.
* `MonomialOrder.hasRepresentationBelowLcm_of_isRemainder_sPolynomial_zero`: an S-polynomial with
  remainder `0` has a representation below the lcm.

Buchberger's criterion with representations below the lcm is
`MonomialOrder.isGroebnerBasis_span_of_forall_hasRepresentationBelowLcm`, in
`TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger`.

## References

* T. Becker, V. Weispfenning, *Gröbner Bases*, Graduate Texts in Mathematics 141, Springer,
  1993, the definition of `t`-representations before Theorem 5.64, and the remark after it.
* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Chapter 2, §9,
  Definition 5.
-/

public section

namespace MonomialOrder

open MvPolynomial

variable {σ R : Type*} (m : MonomialOrder σ)

section CommSemiring

variable [CommSemiring R]

/-- A `t`-representation of `f` by `G` for the monomial order `m`: a finitely supported family
`q : G →₀ MvPolynomial σ R` with `f = ∑ q_b * b` and `deg b + deg q_b ≤ t` for every `b ∈ G`
with `q_b ≠ 0`. -/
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

/-- `0` has a `t`-representation for every `t`, by the empty family. -/
@[simp]
theorem HasTRepresentation.zero : HasTRepresentation m G t 0 :=
  ⟨0, by simp, by simp⟩

/-- A member `b` of `G` has the `deg b`-representation `b = 1 * b`. -/
theorem HasTRepresentation.of_mem {b : MvPolynomial σ R} (hb : b ∈ G) :
    HasTRepresentation m G (m.degree b) b := by
  refine ⟨Finsupp.single ⟨b, hb⟩ 1, by simp, fun b' hb' ↦ ?_⟩
  rcases eq_or_ne b' ⟨b, hb⟩ with rfl | hne
  · simp
  · exact absurd (Finsupp.single_eq_of_ne hne) hb'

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
  have h₁ := h₁ b hb₁
  have h₂ := h₂ b hb₂
  rw [map_add] at h₁ h₂ ⊢
  grw [m.degree_add_le]
  rw [← max_add_add_left]
  exact max_le h₁ h₂

/-- Multiplying by a scalar keeps a `t`-representation. -/
theorem HasTRepresentation.smul (h : HasTRepresentation m G t f) (c : R) :
    HasTRepresentation m G t (c • f) := by
  obtain ⟨q, rfl, hq⟩ := h
  refine ⟨c • q, (LinearMap.map_smul_of_tower _ _ _).symm, fun b hb ↦ ?_⟩
  rw [Finsupp.smul_apply] at hb ⊢
  have hqb : q b ≠ 0 := fun h0 ↦ hb (by rw [h0, smul_zero])
  refine le_trans ?_ (hq b hqb)
  rw [map_add, map_add]
  gcongr
  exact m.degree_smul_le

/-- Multiplying by a term `c X^a` turns a `t`-representation into an `(a + t)`-representation. The
bound holds whether or not `c` is a zero divisor. -/
theorem HasTRepresentation.monomial_mul (h : HasTRepresentation m G t f) (a : σ →₀ ℕ) (c : R) :
    HasTRepresentation m G (a + t) (monomial a c * f) := by
  obtain ⟨q, rfl, hq⟩ := h
  refine ⟨monomial a c • q, by rw [map_smul, smul_eq_mul], fun b hb ↦ ?_⟩
  rw [Finsupp.smul_apply, smul_eq_mul] at hb ⊢
  have hqb : q b ≠ 0 := fun h0 ↦ hb (by rw [h0, mul_zero])
  have h₁ := m.toSyn_degree_monomial_mul_le a c (q b)
  have h₂ := hq b hqb
  simp only [map_add] at h₁ h₂ ⊢
  grw [h₁, add_left_comm, h₂]

/-- **Remainder `0` and standard representations.** `0` is a remainder of `f` on division by `G`
exactly when `f` has a `deg f`-representation by `G`. -/
theorem isRemainder_zero_iff_hasTRepresentation :
    m.IsRemainder f G 0 ↔ HasTRepresentation m G (m.degree f) f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  classical
  constructor
  · intro h
    obtain ⟨g, hfg, hdeg⟩ := h.exists_linearCombination
    -- Drop the entry of `b = 0`, on which `IsRemainder` imposes no degree bound.
    refine ⟨g.filter fun b ↦ (b : MvPolynomial σ R) ≠ 0, ?_, fun b hb ↦ ?_⟩
    · have h0 : Finsupp.linearCombination (MvPolynomial σ R) (fun b : G ↦ (b : MvPolynomial σ R))
          (g.filter fun b ↦ ¬(b : MvPolynomial σ R) ≠ 0) = 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        rw [Finsupp.support_filter, Finset.mem_filter, not_not] at hb
        rw [hb.2, smul_zero]
      rw [hfg, add_zero]
      conv_lhs => rw [← g.filter_add_filter_not fun b ↦ (b : MvPolynomial σ R) ≠ 0]
      rw [map_add, h0, add_zero]
    · by_cases hb0 : (b : MvPolynomial σ R) = 0
      · simp [hb0] at hb
      rw [Finsupp.filter_apply_pos (fun b : G ↦ (b : MvPolynomial σ R) ≠ 0) g hb0] at hb ⊢
      rw [map_add]
      exact (toWithBotSyn_withBotDegree_add_le_iff hb0 hb hf).1 (hdeg b)
  · rintro ⟨q, hfq, hq⟩
    refine isRemainder_iff.2 ⟨⟨q, by rw [add_zero]; exact hfq, fun b ↦ ?_⟩, by simp⟩
    rcases eq_or_ne (b : MvPolynomial σ R) 0 with hb | hb
    · simp [hb]
    rcases eq_or_ne (q b) 0 with hqb | hqb
    · simp [hqb]
    rw [toWithBotSyn_withBotDegree_add_le_iff hb hqb hf, ← map_add]
    exact hq b hqb

end CommSemiring

section CommRing

variable [CommRing R]

/-- The S-polynomial of `g₁` and `g₂` is `0` or has a `t`-representation by `G` for some exponent
`t` strictly below `lcm(lm g₁, lm g₂) = deg g₁ ⊔ deg g₂`. -/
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

/-- An S-polynomial with remainder `0` on division by `G` has a representation by `G` below the
lcm of the two leading monomials, since a nonzero S-polynomial has degree below that lcm. -/
theorem hasRepresentationBelowLcm_of_isRemainder_sPolynomial_zero {g₁ g₂ : MvPolynomial σ R}
    (h : m.IsRemainder (m.sPolynomial g₁ g₂) G 0) : HasRepresentationBelowLcm m G g₁ g₂ := by
  rcases eq_or_ne (m.sPolynomial g₁ g₂) 0 with h0 | h0
  · exact .inl h0
  · exact .inr ⟨_, m.degree_sPolynomial_lt_sup_degree h0,
      isRemainder_zero_iff_hasTRepresentation.1 h⟩

end CommRing

end MonomialOrder
