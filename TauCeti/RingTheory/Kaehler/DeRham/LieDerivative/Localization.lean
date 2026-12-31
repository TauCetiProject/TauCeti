/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.Localization

/-!
# Lie derivatives of forms on a localization

`Submonoid.exists_smul_eq_map_and_sq_smul_deRhamLieDeriv_eq_map` clears denominators for a form
and its Lie derivative. The Leibniz rule gives the numerator of the derivative over the
squared denominator.
-/

public section

open KaehlerDifferential TauCeti

variable {R A B k l : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing k] [CommRing l]
  [Algebra R A] [Algebra R B] [Algebra k A] [Algebra l B]
  {P : Derivation k A A} {Q : Derivation l B B}

/-- For compatible derivations, a denominator for a form gives a squared
denominator for its Lie derivative, with explicit numerator. -/
theorem Submonoid.exists_smul_eq_map_and_sq_smul_deRhamLieDeriv_eq_map
    [Algebra A B] [IsScalarTower R A B] (S : Submonoid A) [IsLocalization S B]
    (hP : ∀ r : R, KaehlerDifferential.D R A (P (algebraMap R A r)) = 0)
    (h : ∀ a, algebraMap A B (P a) = Q (algebraMap A B a)) (ω : ExteriorAlgebra B Ω[B⁄R]) :
    let hQ := (IsScalarTower.toAlgHom R A B).D_algebraMap_eq_zero_of_commute hP h
    ∃ (s : S) (x : ExteriorAlgebra A Ω[A⁄R]),
      algebraMap A B s • ω = KaehlerDeRham.map (IsScalarTower.toAlgHom R A B) x ∧
      (algebraMap A B s)^2 • Q.deRhamLieDeriv hQ ω =
        KaehlerDeRham.map (IsScalarTower.toAlgHom R A B)
          (s.val • P.deRhamLieDeriv hP x - P s • x) := by
  intro hQ
  obtain ⟨s, x, hx⟩ := KaehlerDeRham.exists_smul_eq_map S ω
  exact ⟨s, x, hx, (IsScalarTower.toAlgHom R A B).sq_smul_deRhamLieDeriv_eq_map hP h hx⟩
