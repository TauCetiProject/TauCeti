/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Etale

/-!
# Coordinates on the torus

The ring of Laurent polynomials `k[X₁, …, X_d][1/(X₁ ⋯ X_d)]`, the coordinate ring of the torus of
dimension `d`, has coordinates the images of the variables `X₁, …, X_d`. They are units
(`MvPolynomial.isUnit_algebraMap_X_away_prod_X`), and they make the ring étale over the polynomial
ring in `d` variables (`MvPolynomial.etale_aeval_algebraMap_X_away_prod_X`), since a localization
away from one element is étale.
-/

public section

namespace MvPolynomial

variable (k : Type*) [CommRing k] (d : ℕ)

/-- The variables `X₁, …, X_d` make the ring of Laurent polynomials
`k[X₁, …, X_d][1/(X₁ ⋯ X_d)]` étale over the polynomial ring in `d` variables. -/
theorem etale_aeval_algebraMap_X_away_prod_X :
    (aeval (R := k) fun i ↦ algebraMap (MvPolynomial (Fin d) k)
      (Localization.Away (∏ i, X i : MvPolynomial (Fin d) k)) (X i)).toRingHom.Etale := by
  let p : MvPolynomial (Fin d) k := ∏ i, X i
  have : aeval (R := k) (fun i ↦ algebraMap (MvPolynomial (Fin d) k) (Localization.Away p) (X i)) =
      IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) (Localization.Away p) :=
    algHom_ext fun i ↦ by simp
  rw [this]
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway p)

/-- The variables `X₁, …, X_d` are units of the ring of Laurent polynomials. -/
theorem isUnit_algebraMap_X_away_prod_X (i : Fin d) :
    IsUnit (algebraMap (MvPolynomial (Fin d) k)
      (Localization.Away (∏ i, X i : MvPolynomial (Fin d) k)) (X i)) :=
  IsLocalization.Away.isUnit_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

end MvPolynomial
