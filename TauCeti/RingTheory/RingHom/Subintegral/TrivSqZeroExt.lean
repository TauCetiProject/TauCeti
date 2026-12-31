/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TrivSqZeroExt.Basic
public import TauCeti.RingTheory.RingHom.Subintegral
import TauCeti.RingTheory.Ideal.Radical

/-!
# Subintegrality of trivial square-zero extensions

Let `R` be a commutative ring and `M` an `R`-module with equal left and right actions.
Both canonical maps of the trivial square-zero extension are subintegral.

* `TrivSqZeroExt.isSubintegral_fstHom` treats the projection `TrivSqZeroExt R M → R`.
* `TrivSqZeroExt.isSubintegral_inlHom` treats the inclusion `R → TrivSqZeroExt R M`.

When `M` is nontrivial, the inclusion is not surjective (`TrivSqZeroExt.not_surjective_inl`).
Thus a subintegral map need not be bijective.

The projection is an instance of `RingHom.IsSubintegral.of_surjective_of_ker_le_nilradical`.
-/

public section

namespace TrivSqZeroExt

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

/-- The first projection from a trivial square-zero extension is subintegral. -/
@[simp] theorem isSubintegral_fstHom :
    (fstHom R R M : TrivSqZeroExt R M →+* R).IsSubintegral := by
  -- The square-zero kernel (kerIdeal_sq) lets us use the nil-kernel criterion.
  apply RingHom.IsSubintegral.of_surjective_of_ker_le_nilradical
  · simp only [Function.Surjective, RingHom.coe_coe, fstHom_apply]
    exact fst_surjective
  · simpa only [kerIdeal] using
      (Ideal.le_nilradical_of_isNilpotent (I := kerIdeal R M) ⟨2, kerIdeal_sq R M⟩)

/-- The inclusion into a trivial square-zero extension is subintegral. -/
@[simp] theorem isSubintegral_inlHom : (inlHom R M).IsSubintegral := by
  -- Cancel the projection from its composite with the inclusion, which is the identity.
  apply RingHom.IsSubintegral.of_comp (isSubintegral_fstHom R M).comap_bijective.surjective
  rw [← algebraMap_eq_inlHom, AlgHom.comp_algebraMap, Algebra.algebraMap_self]
  exact .of_bijective Function.bijective_id

end TrivSqZeroExt
