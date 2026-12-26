/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous.HilbertFunction

/-!
# Regular coordinates and leading-term ideals

If a variable acts injectively modulo a homogeneous ideal, it still does so modulo the
leading-term ideal for the order refined by the total weight away from this variable.
This is the regular-coordinate argument of D. Bayer and M. Stillman, *A criterion for
detecting m-regularity*, Invent. Math. 87 (1987), 1–11, §2.
-/

public section

open Finsupp MvPolynomial

namespace MonomialOrder

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

variable {σ R : Type*} [CommSemiring R] {I : Ideal (MvPolynomial σ R)}

private theorem leadingCoeff_mem_after_cancel_X (m : MonomialOrder σ) (i : σ)
    (hi : ∀ f : MvPolynomial σ R, X i * f ∈ I → f ∈ I) {g : MvPolynomial σ R} (hg : g ∈ I)
    (hgh : g.IsWeightedHomogeneous (1 : σ → ℕ)
      (weight (1 : σ → ℕ) ((m.weightRefinement (weightAway i)).degree g)))
    {u : σ →₀ ℕ} (hgu : (m.weightRefinement (weightAway i)).degree g ≤ single i 1 + u) :
    (m.weightRefinement (weightAway i)).leadingCoeff g ∈ Ideal.span
      ((m.weightRefinement (weightAway i)).leadingCoeff ''
        {f ∈ (I : Set (MvPolynomial σ R)) | (m.weightRefinement (weightAway i)).degree f ≤ u}) := by
  classical
  let n := m.weightRefinement (weightAway i)
  by_cases hle : n.degree g ≤ u
  · exact Ideal.subset_span ⟨g, ⟨hg, hle⟩, rfl⟩
  have hpos : (n.degree g) i ≠ 0 := by
    intro he
    apply hle
    intro j
    by_cases hj : j = i
    · subst j
      exact he ▸ Nat.zero_le _
    · simpa [single_eq_of_ne hj] using hgu j
  obtain ⟨a, ha⟩ := m.X_dvd_of_degree_apply_ne_zero i hgh hpos
  have ha0 : a ≠ 0 := by
    intro he
    apply hpos
    simp [ha, he]
  have hac := n.leadingCoeff_ne_zero_iff.2 ha0
  let : Nontrivial R := nontrivial_of_ne _ _ hac
  have hprod : n.leadingCoeff (X i : MvPolynomial σ R) * n.leadingCoeff a ≠ 0 := by
    simpa using hac
  have hdeg : n.degree g = single i 1 + n.degree a := by
    rw [ha, n.degree_mul_of_mul_leadingCoeff_ne_zero hprod, n.degree_X]
  have hcoeff : n.leadingCoeff g = n.leadingCoeff a := by
    rw [ha, n.leadingCoeff_mul_of_mul_leadingCoeff_ne_zero hprod, n.leadingCoeff_X, one_mul]
  rw [hdeg] at hgu
  exact Ideal.subset_span ⟨a, ⟨hi a (ha ▸ hg), le_of_add_le_add_left hgu⟩, hcoeff.symm⟩

/-- A regular coordinate remains regular modulo the leading-term ideal for the order refined
by the weight away from that coordinate. -/
theorem mem_span_leadingTerm_of_X_mul_mem (m : MonomialOrder σ) (i : σ)
    (hI : I.IsHomogeneous (homogeneousSubmodule σ R))
    (hi : ∀ f : MvPolynomial σ R, X i * f ∈ I → f ∈ I) :
    ∀ f : MvPolynomial σ R, X i * f ∈ Ideal.span ((m.weightRefinement (weightAway i)).leadingTerm ''
      (I : Set (MvPolynomial σ R))) → f ∈ Ideal.span
      ((m.weightRefinement (weightAway i)).leadingTerm '' (I : Set (MvPolynomial σ R))) := by
  classical
  let n := m.weightRefinement (weightAway i)
  obtain ⟨G, hG, hhom⟩ :=
    n.exists_isGroebnerBasis_isWeightedHomogeneous
      (Ideal.isHomogeneous_weightedHomogeneousSubmodule_one_iff.2 hI)
  intro f hf
  rw [hG.span_leadingTerm_image] at hf
  rw [f.as_sum]
  refine Ideal.sum_mem _ fun u _ ↦ n.monomial_mem_span_leadingTerm_of_mem_span_leadingCoeff ?_
  have hc := n.coeff_mem_span_leadingCoeff hf (single i 1 + u)
  rw [coeff_X_mul] at hc
  refine Ideal.span_le.2 ?_ hc
  rintro _ ⟨g, ⟨hg, hgu⟩, rfl⟩
  exact m.leadingCoeff_mem_after_cancel_X i hi (hG.subset hg) (hhom g hg) hgu

end MonomialOrder
