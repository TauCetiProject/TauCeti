/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# The index of a subalgebra in the integral closure of `ℤ`

Let `E` be a commutative ring and `𝓞_E` the integral closure of `ℤ` in `E`. The index `[𝓞_E : Λ]`
of a `ℤ`-subalgebra `Λ` of `E` is the relative index of `Λ` in `𝓞_E` as additive subgroups of `E`,
that is, the cardinality of `𝓞_E / (Λ ∩ 𝓞_E)`, or `0` when this quotient is infinite. It multiplies
`𝓞_E` into `Λ`, a larger subalgebra has an index dividing it, and a subalgebra contained in `𝓞_E`
has index `1` exactly when it is `𝓞_E`. For an order in an étale `ℚ`-algebra the index is finite
(`TauCeti.IntegralOrder.IsOrder.integralClosureIndex_ne_zero`); for a number field it is the
familiar index of an order in the ring of integers.

## Main definitions

* `Subalgebra.integralClosureIndex Λ`: the index `[𝓞_E : Λ]` of a `ℤ`-subalgebra `Λ` of a
  commutative ring `E` in the integral closure `𝓞_E` of `ℤ` in `E`, as a relative index of additive
  subgroups (`0` when it is infinite).

## Main results

* `Subalgebra.integralClosureIndex_eq_card`: the index is the cardinality of `𝓞_E / Λ`.
* `Subalgebra.nsmul_integralClosureIndex_mem`: `[𝓞_E : Λ] • x ∈ Λ` for every `x ∈ 𝓞_E`.
* `Subalgebra.integralClosureIndex_dvd_of_le`: a larger subalgebra has an index dividing that of a
  smaller one.
* `Subalgebra.integralClosureIndex_integralClosure`: the integral closure has index `1`.
* `Subalgebra.integralClosureIndex_eq_one_iff`: a subalgebra contained in the integral closure has
  index `1` exactly when it is the integral closure.
-/
public section

namespace Subalgebra

variable {E : Type*} [CommRing E]

/-- The index `[𝓞_E : Λ]` of a `ℤ`-subalgebra `Λ` of a commutative ring `E` in the integral
closure `𝓞_E` of `ℤ` in `E`: the relative index of `Λ` in `𝓞_E` as additive subgroups of `E`. It
is `0` when `Λ ∩ 𝓞_E` has infinite index in `𝓞_E`; for an order in an étale `ℚ`-algebra it is
finite (`TauCeti.IntegralOrder.IsOrder.integralClosureIndex_ne_zero`). -/
noncomputable def integralClosureIndex (Λ : Subalgebra ℤ E) : ℕ :=
  (Subalgebra.toSubmodule Λ).toAddSubgroup.relIndex
    (Subalgebra.toSubmodule (integralClosure ℤ E)).toAddSubgroup

/-- The index of `Λ` is its relative index in the integral closure. -/
theorem integralClosureIndex_def (Λ : Subalgebra ℤ E) :
    integralClosureIndex Λ = (Subalgebra.toSubmodule Λ).toAddSubgroup.relIndex
      (Subalgebra.toSubmodule (integralClosure ℤ E)).toAddSubgroup :=
  (rfl)

/-- The index of `Λ` is the cardinality of the quotient of `𝓞_E` by the elements lying in `Λ`,
that is, of `𝓞_E / Λ` when `Λ ≤ 𝓞_E`. -/
theorem integralClosureIndex_eq_card (Λ : Subalgebra ℤ E) :
    integralClosureIndex Λ = Nat.card (integralClosure ℤ E ⧸
      (Subalgebra.toSubmodule Λ).comap (integralClosure ℤ E).val.toLinearMap) := by
  rw [integralClosureIndex_def, AddSubgroup.relIndex, AddSubgroup.index_eq_card]
  -- `subgroupOf` is the comap along the inclusion of `𝓞_E`, as is `Submodule.comap` along `val`,
  -- and the quotient by a submodule is by construction the quotient by its additive subgroup
  -- (Mathlib's `Submodule.cardQuot_apply` is also proved by `rfl` for this reason)
  rfl

/-- The index multiplies the integral closure into `Λ`: `[𝓞_E : Λ] • x ∈ Λ` for `x ∈ 𝓞_E`. -/
theorem nsmul_integralClosureIndex_mem {Λ : Subalgebra ℤ E} {x : E}
    (hx : x ∈ integralClosure ℤ E) :
    integralClosureIndex Λ • x ∈ Λ := by
  rw [integralClosureIndex_def]
  exact AddSubgroup.nsmul_relIndex_mem (Subalgebra.toSubmodule Λ).toAddSubgroup hx

/-- A larger subalgebra has an index dividing that of a smaller one. -/
theorem integralClosureIndex_dvd_of_le {Λ Γ : Subalgebra ℤ E} (h : Λ ≤ Γ) :
    integralClosureIndex Γ ∣ integralClosureIndex Λ :=
  AddSubgroup.relIndex_dvd_of_le_left _ h

/-- The integral closure has index one. -/
@[simp]
theorem integralClosureIndex_integralClosure : integralClosureIndex (integralClosure ℤ E) = 1 :=
  AddSubgroup.relIndex_self _

/-- A subalgebra contained in the integral closure has index one exactly when it is the integral
closure. -/
@[simp]
theorem integralClosureIndex_eq_one_iff {Λ : Subalgebra ℤ E} (hΛ : Λ ≤ integralClosure ℤ E) :
    integralClosureIndex Λ = 1 ↔ Λ = integralClosure ℤ E := by
  rw [integralClosureIndex_def, AddSubgroup.relIndex_eq_one]
  exact ⟨fun h => le_antisymm hΛ h, fun h => h.ge⟩

end Subalgebra
