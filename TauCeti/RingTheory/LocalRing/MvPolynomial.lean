/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.MvPolynomial.Funext

/-!
# Multivariate polynomials over a local ring

Over a local ring `O`, a finite product of multivariate polynomials each having a unit coefficient
has a unit coefficient (`IsLocalRing.exists_isUnit_coeff_prod`). Indeed, the reductions of the
factors modulo the maximal ideal are nonzero polynomials over the residue field, a domain, so their
product is nonzero.

If the residue field is infinite, a multivariate polynomial takes a unit value exactly when
its reduction is nonzero (`MvPolynomial.exists_isUnit_eval_iff`).
-/

public section

open MvPolynomial

/-- A multivariate polynomial with nonzero reduction over a local ring has a unit
coefficient. -/
theorem MvPolynomial.exists_isUnit_coeff_of_map_residue_ne_zero
    {R σ : Type*} [CommRing R] [IsLocalRing R] {p : MvPolynomial σ R}
    (h : map (IsLocalRing.residue R) p ≠ 0) : ∃ m, IsUnit (p.coeff m) := by
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero h
  exact ⟨m, (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by simpa [coeff_map] using hm)⟩

namespace IsLocalRing

/-- **Gauss's lemma over a local ring.** A finite product of multivariate polynomials each having
a unit coefficient has a unit coefficient: the reductions modulo the maximal ideal are nonzero,
and so is their product over the residue field. -/
theorem exists_isUnit_coeff_prod {O σ B : Type*} [CommRing O] [IsLocalRing O] (s : Finset B)
    {G : B → MvPolynomial σ O} (hG : ∀ b ∈ s, ∃ t, IsUnit ((G b).coeff t)) :
    ∃ t, IsUnit ((∏ b ∈ s, G b).coeff t) := by
  have hmap : ∀ b ∈ s, map (residue O) (G b) ≠ 0 := fun b hb ↦ by
    obtain ⟨t, ht⟩ := hG b hb
    refine ne_of_apply_ne (fun p ↦ p.coeff t) ?_
    simpa [coeff_map] using (residue_ne_zero_iff_isUnit _).2 ht
  have hprod : map (residue O) (∏ b ∈ s, G b) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 hmap
  exact exists_isUnit_coeff_of_map_residue_ne_zero hprod

end IsLocalRing

namespace MvPolynomial

open IsLocalRing

/-- Over a local ring with infinite residue field, a multivariate polynomial takes a unit value
if and only if its reduction is nonzero. -/
theorem exists_isUnit_eval_iff {R σ : Type*} [CommRing R] [IsLocalRing R]
    [Infinite (ResidueField R)] (p : MvPolynomial σ R) :
    (∃ x, IsUnit (eval x p)) ↔ map (residue R) p ≠ 0 := by
  simp only [← residue_ne_zero_iff_isUnit, map_eval]
  refine ⟨fun ⟨x, hx⟩ h ↦ hx (by simp [h]), fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_eval_ne_zero h
  obtain ⟨x, rfl⟩ := residue_surjective.comp_left y
  exact ⟨x, hy⟩

end MvPolynomial
