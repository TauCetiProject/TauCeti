/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Residue-field degrees under local ring equivalences

A commuting square of ring equivalences between local ring extensions induces an equality of
`Module.finrank` of the residue fields (which equals the residue-field degree in the
finite-dimensional case and `0` otherwise).

## Main declarations

* `TauCeti.finrank_residueField_eq_of_equiv_equiv`: a commuting square of ring equivalences
  between local ring extensions induces an equality of `Module.finrank` of the residue fields.
-/

public section

noncomputable section

namespace TauCeti

open IsLocalRing

/-- A commuting square of ring equivalences between local ring extensions induces an equality
of `Module.finrank` of the residue fields (the residue-field degree in the finite-dimensional case,
and `0` otherwise). -/
theorem finrank_residueField_eq_of_equiv_equiv
    {R₀ S₀ R₁ S₁ : Type*} [CommRing R₀] [CommRing S₀] [CommRing R₁] [CommRing S₁]
    [IsLocalRing R₀] [IsLocalRing S₀] [IsLocalRing R₁] [IsLocalRing S₁]
    [Algebra R₀ S₀] [Algebra R₁ S₁]
    [IsLocalHom (algebraMap R₀ S₀)] [IsLocalHom (algebraMap R₁ S₁)]
    (i : R₀ ≃+* R₁) (j : S₀ ≃+* S₁)
    (hc : (algebraMap R₁ S₁).comp i.toRingHom = j.toRingHom.comp (algebraMap R₀ S₀)) :
    Module.finrank (ResidueField R₀) (ResidueField S₀) =
      Module.finrank (ResidueField R₁) (ResidueField S₁) := by
  refine Algebra.finrank_eq_of_equiv_equiv (ResidueField.mapEquiv i) (ResidueField.mapEquiv j) ?_
  have h₀ : algebraMap (ResidueField R₀) (ResidueField S₀) = ResidueField.map (algebraMap R₀ S₀) :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)
  have h₁ : algebraMap (ResidueField R₁) (ResidueField S₁) = ResidueField.map (algebraMap R₁ S₁) :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)
  have hi : (ResidueField.mapEquiv i).toRingHom = ResidueField.map (i : R₀ →+* R₁) := rfl
  have hj : (ResidueField.mapEquiv j).toRingHom = ResidueField.map (j : S₀ →+* S₁) := rfl
  simp only [RingEquiv.toRingHom_eq_coe] at hc
  rw [h₀, h₁, hi, hj, ← ResidueField.map_comp, ← ResidueField.map_comp]
  congr 1

end TauCeti
