/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.GroupTheory.Solvable

/-!
# Solvability of the image under extension of scalars

Extending the scalars of a representation on a flat module to a faithful algebra does not change
its kernel (`Representation.ker_baseChange`). Both images are therefore isomorphic to the quotient
of the group by that kernel, so one is solvable exactly when the other is.

## Main results

* `Representation.isSolvable_range_asGroupHom_baseChange_iff`: extending scalars to a faithful
  algebra does not change whether the image of a representation on a flat module is solvable.
-/

public section

namespace Representation

variable {k G V : Type*} [Group G] [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- Extending the scalars of a representation on a flat module to a faithful algebra does not
change whether its image is solvable. -/
@[simp]
theorem isSolvable_range_asGroupHom_baseChange_iff (A : Type*) [CommSemiring A] [Algebra k A]
    [FaithfulSMul k A] [Module.Flat k V] (ρ : Representation k G V) :
    Group.IsSolvable (baseChange A ρ).asGroupHom.range ↔ Group.IsSolvable ρ.asGroupHom.range := by
  have hker : (baseChange A ρ).asGroupHom.ker = ρ.asGroupHom.ker := by
    simp only [asGroupHom, MonoidHom.ker_toHomUnits, ker_baseChange]
  exact ((QuotientGroup.quotientKerEquivRange _).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivRange _))).isSolvable_congr

end Representation
