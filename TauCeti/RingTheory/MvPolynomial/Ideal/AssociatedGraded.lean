/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import Mathlib.RingTheory.MvPolynomial.Ideal

import Mathlib.Algebra.MvPolynomial.Nilpotent
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# The associated graded ring of the ideal of the variables

In a polynomial ring `P = R[Xᵢ : i ∈ σ]`, let `𝔪 = (Xᵢ : i ∈ σ)` be the ideal of the variables. A
homogeneous polynomial of degree `ν` in `𝔪 ^ (ν + 1)` is zero, so the associated graded ring
`gr_𝔪 P` is the polynomial ring over `P ⧸ 𝔪` in the degree-one classes of the variables. The set
of variables may be infinite. In particular `gr_𝔪 P` is reduced if `R` is, and then every power
of `𝔪` is integrally closed (`Ideal.integralClosure_pow_eq_self`).

## Main results

* `MvPolynomial.bijective_mvPolynomialHom_idealOfVars`: the polynomial presentation of `gr_𝔪 P` by
  the classes of the variables is an isomorphism.
* `MvPolynomial.isReduced_associatedGraded_idealOfVars`: `gr_𝔪 P` is reduced if `R` is.
-/

public section

open Ideal

namespace MvPolynomial

variable (σ R : Type*) [CommRing R]

/-- The associated graded ring of the ideal of the variables is the polynomial ring in the
degree-one classes of the variables. -/
theorem bijective_mvPolynomialHom_idealOfVars :
    Function.Bijective (AssociatedGraded.mvPolynomialHom (idealOfVars σ R) (a := X)
      fun i ↦ subset_span ⟨i, rfl⟩) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun P hP ↦ ?_,
    AssociatedGraded.mvPolynomialHom_surjective _ le_rfl⟩
  -- the constants `R` map onto the quotient by the ideal `𝔪` of the variables, so `P` is the
  -- image of some `G` over `R`
  have hC : Function.Surjective ((Ideal.Quotient.mk (idealOfVars σ R)).comp C) := by
    refine Ideal.Quotient.mk_surjective.forall.mpr fun p ↦ ⟨constantCoeff p, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq, ← ker_constantCoeff]
    simp
  obtain ⟨G, rfl⟩ := map_surjective _ hC P
  -- the homogeneous component `G_ν` is its own value at the variables, so it lies in `𝔪 ^ (ν + 1)`
  have hG (ν : ℕ) : homogeneousComponent ν G ∈ idealOfVars σ R ^ (ν + 1) := by
    have h := AssociatedGraded.mvPolynomialHom_homogeneousComponent (I := idealOfVars σ R) (a := X)
      (fun i ↦ subset_span ⟨i, rfl⟩) ν (G.map ((Ideal.Quotient.mk (idealOfVars σ R)).comp C))
    rw [hP, DirectSum.zero_apply, map_zero, ← map_homogeneousComponent, ← map_map,
      AssociatedGraded.mvPolynomialHom_map_of_isHomogeneous _
        ((homogeneousComponent_isHomogeneous ν G).map C), AssociatedGraded.mk_eq_zero_iff] at h
    simpa [eval_map, eval₂_eta] using h
  suffices G = 0 by simp [this]
  ext e
  have := (mem_pow_idealOfVars_iff' _ _).mp (hG e.degree) e (Nat.lt_succ_self _)
  simpa [coeff_homogeneousComponent] using this

/-- The associated graded ring of the ideal of the variables of a polynomial ring over a reduced
ring is reduced. -/
instance isReduced_associatedGraded_idealOfVars [IsReduced R] :
    IsReduced (idealOfVars σ R).AssociatedGraded := by
  have : IsReduced (MvPolynomial σ R ⧸ idealOfVars σ R) := by
    rw [← ker_constantCoeff]
    exact isReduced_of_injective _ (RingHom.kerLift_injective (constantCoeff (σ := σ) (R := R)))
  exact isReduced_of_injective
    (AlgEquiv.ofBijective _ (bijective_mvPolynomialHom_idealOfVars σ R)).symm
    (AlgEquiv.injective _)

end MvPolynomial
