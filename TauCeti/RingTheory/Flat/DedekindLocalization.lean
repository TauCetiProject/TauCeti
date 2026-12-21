/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Flatness over a Dedekind localization

A torsion-free module over a domain `R` need not be flat. Its base change to a localization of `R`
which is a Dedekind domain is flat, because it is still torsion-free.

## Main results

* `Module.Flat.tensorProduct_of_isDedekindDomain`: the statement above.
-/

public section

open scoped TensorProduct

/-- The base change of a torsion-free module over a domain to a localization of the domain which is
a Dedekind domain is flat. -/
theorem Module.Flat.tensorProduct_of_isDedekindDomain {R : Type*} (S M : Type*) [CommRing R]
    [IsDomain R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M] (N : Submonoid R) [IsLocalization N S] [IsDedekindDomain S] :
    Module.Flat S (S ⊗[R] M) := by
  have : Module.IsTorsionFree S (S ⊗[R] M) :=
    IsLocalizedModule.isTorsionFree (TensorProduct.mk R S M 1) N
  infer_instance
