/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic

/-!
# Renaming variables in the jet pairing

Renaming an operator along an embedding is adjoint to restricting the series to the
image variables, setting all other variables to zero. In particular a simultaneous rename
leaves the pairing unchanged, even for infinitely many variables.

The simultaneous-renaming identity corresponds to `New.jet_rename` as used in
`New.Parameters.map_jet_eq_integral` of [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean
-/

public section

namespace MvPolynomial

variable {ι κ R : Type*} [CommSemiring R]

/-- An operator renamed along an embedding tests only the part of the series supported on
its image variables. -/
theorem jetPairing_rename_left (P : MvPolynomial ι R) (e : ι ↪ κ) (F : MvPowerSeries κ R) :
    jetPairing (rename e P) F = jetPairing P (MvPowerSeries.killCompl e F) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [rename_monomial, ← Finsupp.embDomain_eq_mapDomain, jetPairing_monomial,
      jetPairing_monomial, MvPowerSeries.coeff_killCompl, Finsupp.prod_embDomain]
  | add P Q hP hQ => simp [hP, hQ]

/-- Renaming both arguments of the jet pairing along the same embedding leaves it unchanged. -/
@[simp] theorem jetPairing_rename_rename (P : MvPolynomial ι R) (e : ι ↪ κ)
    (F : MvPowerSeries ι R) :
    jetPairing (rename e P) (MvPowerSeries.rename e F) = jetPairing P F := by
  rw [jetPairing_rename_left, MvPowerSeries.killCompl_rename_app]

/-- A bijective renaming on the series side can be transferred to the operator as the
inverse renaming. -/
theorem jetPairing_rename_right (P : MvPolynomial κ R) (e : ι ≃ κ) (F : MvPowerSeries ι R) :
    jetPairing P (MvPowerSeries.rename e F) = jetPairing (rename e.symm P) F := by
  simpa only [Equiv.coe_toEmbedding, rename_rename, e.self_comp_symm, rename_id_apply] using
    (rename e.symm P).jetPairing_rename_rename e.toEmbedding F

end MvPolynomial
