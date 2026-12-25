/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.FieldTheory.Kummer.RadicalSubgroup

/-!
# Values of radicals

A valuation on a field extension restricts to a homomorphism from the subgroup of
nonzero radicals to the value group.
-/

public section

namespace Valuation

open TauCeti

variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommMonoidWithZero Γ]

/-- The valuation of the nonzero radicals of `L / K`, as a homomorphism to the value group. -/
noncomputable def radicalValueGroupHom (w : Valuation L Γ) :
    radicalSubgroup K L →* w.valueGroup :=
  ((Units.map w.toMonoidHom).comp (radicalSubgroup K L).subtype).codRestrict _
    fun t ↦ MonoidWithZeroHom.mem_valueGroup _ ⟨(t.val : L), rfl⟩

/-- The value-group homomorphism sends a radical to its valuation. -/
@[simp]
theorem radicalValueGroupHom_apply_coe (w : Valuation L Γ) (t : radicalSubgroup K L) :
    ((w.radicalValueGroupHom t : Γˣ) : Γ) = w (t.val : L) :=
  (rfl)

end Valuation
