/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import TauCeti.RingTheory.PruferDomain.Basic
import TauCeti.RingTheory.PruferDomain.FractionalIdeal

/-!
# Prüfer domains and Dedekind domains

A Dedekind domain is a Prüfer domain, and the Dedekind domains are exactly the Noetherian Prüfer
domains.

## Main statements

* `TauCeti.IsPruferDomain.of_isDedekindDomain`: a Dedekind domain is a Prüfer domain.
* `TauCeti.isDedekindDomain_iff_isPruferDomain_and_isNoetherianRing`: the Dedekind domains are
  the Noetherian Prüfer domains.

## References

* The instance uses Mathlib's `FractionalIdeal.coeIdeal_mul_inv`: nonzero ideals of a Dedekind
  domain are invertible. The converse uses Mathlib's characterization
  `isDedekindDomain_iff_mul_inv_cancel` of Dedekind domains by invertibility of nonzero
  fractional ideals, with `TauCeti.IsPruferDomain.isUnit_of_fg` and
  `FractionalIdeal.fg_of_isNoetherianRing`.
-/

public section

open scoped nonZeroDivisors

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A Dedekind domain is a Prüfer domain. -/
instance (priority := 100) IsPruferDomain.of_isDedekindDomain {A : Type*} [CommRing A]
    [IsDedekindDomain A] : IsPruferDomain A where
  isUnit_coeIdeal I _ h0 := (FractionalIdeal.mul_inv_cancel_iff_isUnit _).1
    (FractionalIdeal.coeIdeal_mul_inv (K := FractionRing A) I h0)

/-- The Dedekind domains are the Noetherian Prüfer domains. -/
theorem isDedekindDomain_iff_isPruferDomain_and_isNoetherianRing :
    IsDedekindDomain R ↔ IsPruferDomain R ∧ IsNoetherianRing R := by
  refine ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ => ?_⟩
  refine (isDedekindDomain_iff_mul_inv_cancel (K := FractionRing R)).2 fun I hI => ?_
  rw [FractionalIdeal.mul_inv_cancel_iff_isUnit]
  exact IsPruferDomain.isUnit_of_fg (FractionalIdeal.fg_of_isNoetherianRing le_rfl I) hI

end TauCeti
