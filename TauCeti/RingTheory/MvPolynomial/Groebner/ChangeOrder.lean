/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

/-!
# Gröbner bases for two monomial orders

Whether a set `G` is a Gröbner basis of an ideal `I` depends on the monomial order only through the
leading exponents of the members of `G`: if `G` is a Gröbner basis for the order `m`, and the order
`n` selects the same leading exponents in `G`, then `G` is a Gröbner basis for `n` as well
(`MonomialOrder.IsGroebnerBasis.of_forall_degree_eq`). This holds over every commutative ring,
without a condition on the leading coefficients.

The proof reduces an element `f` of `I` for the order `m`, but follows its leading term for `n`.
If the two leading exponents of `f` differ, then subtracting a combination of members of `G` which
cancels the leading term for `m` changes only terms that are smaller for `n` than the leading one.
This lowers the leading exponent for `m`, so after finitely many steps the two leading terms agree.

## Main results

* `MonomialOrder.IsGroebnerBasis.of_forall_degree_eq`: transfer of a Gröbner basis to an order with
  the same leading exponents in the basis.
* `MonomialOrder.IsGroebnerBasis.standardMonomials_eq_of_forall_degree_eq`: in that case the
  standard monomials of the ideal are the same for the two orders.
* `MonomialOrder.IsReducedGroebnerBasis.degree_eq_of_standardMonomials_subset`: an order for which
  the standard monomials for `m` stay standard selects the same leading exponents as `m` in the
  reduced Gröbner basis for `m`.

## References

* B. Sturmfels, *Gröbner Bases and Convex Polytopes*, University Lecture Series 8, AMS, 1996,
  Chapters 1 and 2 (over a field).
-/

public section

namespace MonomialOrder

open MvPolynomial

variable {σ R : Type*} [CommRing R] {m n : MonomialOrder σ} {I : Ideal (MvPolynomial σ R)}
  {G : Set (MvPolynomial σ R)}

/-- If `a` is a combination of leading coefficients of members of `G` whose common leading exponents
for `m` and `n` divide `D`, then some element of the ideal of `G` has coefficient `a` at `D` and
only exponents that are at most `D` for both orders. -/
private theorem exists_mem_span_coeff_eq (hn : ∀ g ∈ G, n.degree g = m.degree g) {D : σ →₀ ℕ}
    {a : R} (ha : a ∈ Ideal.span (m.leadingCoeff '' {g ∈ G | m.degree g ≤ D})) :
    ∃ h ∈ Ideal.span G, h.coeff D = a ∧ ∀ c ∈ h.support, c ≼[m] D ∧ c ≼[n] D := by
  classical
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨g, ⟨hg, hgD⟩, rfl⟩ := hb
    refine ⟨monomial (D - m.degree g) 1 * g, Ideal.mul_mem_left _ _ (Ideal.subset_span hg), ?_, ?_⟩
    · nth_rw 2 [← tsub_add_cancel_of_le hgD]
      rw [coeff_monomial_mul, one_mul, leadingCoeff]
    · intro c hc
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hc)
      obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hu)
      have hm := m.le_degree hv
      have hn' := hn g hg ▸ n.le_degree hv
      constructor
      · nth_rw 2 [← tsub_add_cancel_of_le hgD]
        simpa using hm
      · nth_rw 2 [← tsub_add_cancel_of_le hgD]
        simpa using hn'
  | zero => exact ⟨0, zero_mem _, by simp, by simp⟩
  | add b c _ _ hb hc =>
    obtain ⟨p, hp, hpD, hps⟩ := hb
    obtain ⟨q, hq, hqD, hqs⟩ := hc
    refine ⟨p + q, add_mem hp hq, by simp [hpD, hqD], fun e he ↦ ?_⟩
    exact (Finset.mem_union.1 (support_add he)).elim (hps e) (hqs e)
  | smul b c _ hc =>
    obtain ⟨p, hp, hpD, hps⟩ := hc
    refine ⟨C b * p, Ideal.mul_mem_left _ _ hp, by rw [coeff_C_mul, hpD, smul_eq_mul], ?_⟩
    exact fun e he ↦ hps e (mem_support_iff.2 fun h0 ↦ mem_support_iff.1 he (by simp [h0]))

/-- **Gröbner bases for two monomial orders.** Let `G` be a Gröbner basis of `I` for `m`. If the
monomial order `n` selects the same leading exponent as `m` in every member of `G`, then `G` is a
Gröbner basis of `I` for `n`. -/
theorem IsGroebnerBasis.of_forall_degree_eq (h : m.IsGroebnerBasis G I)
    (hn : ∀ g ∈ G, n.degree g = m.degree g) : n.IsGroebnerBasis G I := by
  classical
  have himage : n.leadingTerm '' G = m.leadingTerm '' G :=
    Set.image_congr fun g hg ↦ m.leadingTerm_eq_of_degree_eq n (hn g hg)
  suffices key : ∀ D : m.syn, ∀ f ∈ I, m.toSyn (m.degree f) = D →
      n.leadingTerm f ∈ Ideal.span (m.leadingTerm '' G) by
    refine .mk h.subset ((Ideal.span_le.2 ?_).antisymm (Ideal.span_mono (Set.image_mono h.subset)))
    rintro _ ⟨f, hf, rfl⟩
    exact himage ▸ key _ f hf rfl
  intro D
  induction D using WellFoundedLT.induction with
  | ind D ih =>
  rintro f hf rfl
  have hlead : m.leadingTerm f ∈ Ideal.span (m.leadingTerm '' G) :=
    h.span_leadingTerm_image.le (Ideal.subset_span ⟨f, hf, rfl⟩)
  by_cases hdeg : n.degree f = m.degree f
  · rwa [m.leadingTerm_eq_of_degree_eq n hdeg]
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  -- Cancel the leading term of `f` for `m`; this does not affect the larger leading term for `n`.
  obtain ⟨p, hp, hpD, hps⟩ := exists_mem_span_coeff_eq hn (coeff_mem_span_leadingCoeff hlead
    (m.degree f))
  rw [leadingTerm, coeff_monomial, ite_eq_left rfl] at hpD
  have hpe : p.coeff (n.degree f) = 0 := by
    by_contra hne
    exact hdeg (n.toSyn.injective ((hps _ (mem_support_iff.2 hne)).2.antisymm
      (n.le_degree (m.degree_mem_support hf0))))
  have hsub : (f - p).coeff (n.degree f) = n.leadingCoeff f := by
    simp [hpe, leadingCoeff]
  have hsupp (c) (hc : c ∈ (f - p).support) : c ∈ f.support ∨ c ∈ p.support := by
    exact Finset.mem_union.1 (support_sub σ f p hc)
  have hmem : n.degree f ∈ (f - p).support := by
    rw [mem_support_iff, hsub]
    exact n.leadingCoeff_ne_zero_iff.2 hf0
  have hdegn : n.degree (f - p) = n.degree f := by
    refine n.toSyn.injective (le_antisymm (n.degree_le_iff.2 fun c hc ↦ ?_) (n.le_degree hmem))
    exact (hsupp c hc).elim n.le_degree fun hc ↦
      (hps c hc).2.trans (n.le_degree (m.degree_mem_support hf0))
  have hsub0 : f - p ≠ 0 := support_nonempty.1 ⟨_, hmem⟩
  have hlt : m.degree (f - p) ≺[m] m.degree f := by
    have hc := m.degree_mem_support hsub0
    refine lt_of_le_of_ne ((hsupp _ hc).elim m.le_degree fun hc ↦ (hps _ hc).1) fun heq ↦ ?_
    rw [m.toSyn.injective heq, mem_support_iff] at hc
    exact hc (by simp [hpD, leadingCoeff])
  have := ih _ hlt (f - p) (I.sub_mem hf (Ideal.span_le.2 h.subset hp)) rfl
  rwa [leadingTerm, hdegn, leadingCoeff, hdegn, hsub] at this

/-- An ideal has the same standard monomials for two monomial orders that select the same leading
exponents in a Gröbner basis for one of them. -/
theorem IsGroebnerBasis.standardMonomials_eq_of_forall_degree_eq (h : m.IsGroebnerBasis G I)
    (hn : ∀ g ∈ G, n.degree g = m.degree g) : n.standardMonomials I = m.standardMonomials I := by
  ext c
  rw [(h.of_forall_degree_eq hn).mem_standardMonomials_iff, h.mem_standardMonomials_iff]
  exact forall₂_congr fun g hg ↦ by rw [hn g hg]

/-- If every standard monomial of `I` for `m` is standard for the monomial order `n`, then `n`
selects the same leading exponent as `m` in every element of the reduced basis of `I` for `m`. -/
theorem IsReducedGroebnerBasis.degree_eq_of_standardMonomials_subset
    (hG : m.IsReducedGroebnerBasis G I) (hn : m.standardMonomials I ⊆ n.standardMonomials I)
    {g : MvPolynomial σ R} (hg : g ∈ G) : n.degree g = m.degree g := by
  by_contra hne
  exact ne_degree_of_mem_standardMonomials (hn (hG.mem_standardMonomials_of_mem_support hg
    (n.degree_mem_support (hG.ne_zero g hg)) hne)) (hG.isGroebnerBasis.subset hg)
    (hG.ne_zero g hg) rfl

end MonomialOrder
