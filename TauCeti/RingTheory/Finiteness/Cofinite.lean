/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Cofinite

/-!
# Cofinite submodules and restriction of scalars

For a submodule over a scalar tower, one can test cofiniteness over the base ring
on the original quotient, without first changing the scalars on the submodule.
-/

public section

namespace Submodule

/-- Restriction of scalars gives a co-finitely generated submodule over `R` precisely
when the original quotient is finite over `R`. -/
theorem cofg_restrictScalars_iff_finite_quotient (R : Type*) {A M : Type*}
    [Ring R] [Ring A] [SMul R A] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (S : Submodule A M) :
    (S.restrictScalars R).CoFG ↔ Module.Finite R (M ⧸ S) :=
  Module.Finite.equiv_iff (Quotient.restrictScalarsEquiv R S)

end Submodule
