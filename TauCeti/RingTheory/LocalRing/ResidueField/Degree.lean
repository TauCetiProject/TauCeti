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
  ext x
  obtain ⟨x, rfl⟩ := residue_surjective x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    ResidueField.mapEquiv_apply, ResidueField.algebraMap_residue, ResidueField.map_residue]
  exact congrArg (residue S₁) (RingHom.congr_fun hc x)

end TauCeti
