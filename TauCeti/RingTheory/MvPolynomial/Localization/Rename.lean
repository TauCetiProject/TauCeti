/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Localization.Basic

/-!
# Permuting the variables of a localized polynomial ring

Let `S` be a localization of the polynomial ring `R[X_σ]` at a submonoid `M` that every
permutation of the variables maps onto itself. Then renaming the variables by a permutation
extends uniquely to an `R`-algebra automorphism of `S` (`TauCeti.localizationRenameEquiv`), and
these automorphisms form an action of the permutation group of `σ`.

Examples are the Laurent polynomials, the localization away from the product of all the variables
(`TauCeti.laurentRenameEquiv`), and the localization at the differences of distinct variables
(`TauCeti.DifferenceLocalization.renameEquiv`).
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti

variable {σ R : Type*} [CommSemiring R] (M : Submonoid (MvPolynomial σ R)) (S : Type*)
  [CommSemiring S] [Algebra (MvPolynomial σ R) S] [Algebra R S]
  [IsScalarTower R (MvPolynomial σ R) S] [IsLocalization M S]

/-- A permutation of the variables, extended to a localization `S` of the polynomial ring at a
submonoid `M` that every permutation of the variables maps onto itself. -/
def localizationRenameEquiv (hM : ∀ e : Equiv.Perm σ, M.map (renameEquiv R e) = M)
    (e : Equiv.Perm σ) : S ≃ₐ[R] S :=
  IsLocalization.algEquivOfAlgEquiv S S (renameEquiv R e) (hM e)

variable {M S} (hM : ∀ e : Equiv.Perm σ, M.map (renameEquiv R e) = M)

/-- On polynomials, the extended permutation is the renaming of the variables. -/
@[simp]
theorem localizationRenameEquiv_algebraMap (e : Equiv.Perm σ) (p : MvPolynomial σ R) :
    localizationRenameEquiv M S hM e (algebraMap (MvPolynomial σ R) S p) =
      algebraMap (MvPolynomial σ R) S (rename e p) :=
  IsLocalization.algEquivOfAlgEquiv_eq (hM e) p

/-- The identity permutation acts trivially. -/
@[simp]
theorem localizationRenameEquiv_one : localizationRenameEquiv M S hM 1 = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply IsLocalization.algHom_ext M
  ext p
  simp [Algebra.algHom]

/-- The extended permutations form an action of the permutation group. -/
@[simp]
theorem localizationRenameEquiv_mul (e e' : Equiv.Perm σ) :
    localizationRenameEquiv M S hM (e * e') =
      (localizationRenameEquiv M S hM e').trans (localizationRenameEquiv M S hM e) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply IsLocalization.algHom_ext M
  ext p
  simp [Algebra.algHom, Equiv.Perm.coe_mul]

/-- The inverse of an extended permutation extends the inverse permutation. -/
@[simp]
theorem localizationRenameEquiv_symm (e : Equiv.Perm σ) :
    (localizationRenameEquiv M S hM e).symm = localizationRenameEquiv M S hM e⁻¹ := by
  ext x
  rw [AlgEquiv.symm_apply_eq, ← AlgEquiv.trans_apply, ← localizationRenameEquiv_mul]
  simp

end TauCeti
