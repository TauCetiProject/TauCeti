/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.RingTheory.Ideal.Defs
import TauCeti.Algebra.Ring.Divisibility

/-!
# Ideals from idempotent-gluing predicates

In a commutative ring `A` where any two elements become comparable for divisibility after
splitting along an idempotent (`∀ a b, ∃ e, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a`,
as holds in every test ring), any predicate `P : A → Prop` holding at `0`, upward-closed under
divisibility, and gluing across orthogonal idempotents (`P (e * a)` and `P ((1 - e) * a)` imply
`P a`) defines an ideal `TauCeti.idealOfIdempotentGlue`.

## Main definitions and results

* `TauCeti.idealOfIdempotentGlue`: the ideal `{a : A | P a}` of an idempotent-gluing predicate.
* `TauCeti.mem_idealOfIdempotentGlue_iff`: membership in `idealOfIdempotentGlue` is `P`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProperBaseChange/Theorem.lean` (`New.Variety.map_unitPoints_ι_add_eq_zero`,
`New.Variety.unitVanishingIdeal`).
-/

public section

namespace TauCeti

variable {A : Type*} [CommRing A]
variable (P : A → Prop) (h0 : P 0) (hdvd : ∀ {a b : A}, a ∣ b → P a → P b)
  (hglue : ∀ {a e : A}, IsIdempotentElem e → P (e * a) → P ((1 - e) * a) → P a)

/-- On an idempotent-comparable commutative ring `A`, a divisibility-closed predicate `P : A → Prop`
holding at `0` that glues across orthogonal idempotents defines an ideal `{a : A | P a}`. -/
def idealOfIdempotentGlue
    (h_comp : ∀ a b : A, ∃ e : A, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a) : Ideal A where
  carrier := {a : A | P a}
  zero_mem' := h0
  add_mem' {a b} ha hb := by
    obtain ⟨e, he, hab, hba⟩ := h_comp a b
    exact hglue he (hdvd (dvd_mul_add_of_dvd_mul hab) ha)
      (hdvd (by simpa only [add_comm] using dvd_mul_add_of_dvd_mul hba) hb)
  smul_mem' r _ ha := hdvd (dvd_mul_left _ r) ha

/-- Membership in `idealOfIdempotentGlue` is the predicate `P`. -/
@[simp]
theorem mem_idealOfIdempotentGlue_iff
    {h_comp : ∀ a b : A, ∃ e : A, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a} {a : A} :
    a ∈ idealOfIdempotentGlue P h0 hdvd hglue h_comp ↔ P a :=
  Iff.rfl

end TauCeti
