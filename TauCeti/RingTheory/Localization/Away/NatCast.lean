/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Inverting a natural number along a ring homomorphism

A ring homomorphism `f : A →+* B` sends the natural number `n : A` to `n : B`, so it induces a
map `A[1/n] → B[1/n]`. Mathlib's `Localization.awayMap f n` has codomain `B[1/f n]`, which is
`B[1/n]` only up to the propositional equality `f n = n`; this file names the map into
`Localization.Away (n : B)` itself, as used for `A[1/p]` in `p`-adic Hodge theory.

## Main definitions

* `Localization.awayMapNatCast f n : Localization.Away (n : A) →+* Localization.Away (n : B)`:
  the map induced by `f : A →+* B`.

## Main results

* `Localization.awayMapNatCast_algebraMap`: the map extends `f`.
* `Localization.awayMapNatCast_id`, `Localization.awayMapNatCast_comp`: functoriality.
-/

public section

namespace Localization

variable {A B C : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring C]

/-- The map `A[1/n] → B[1/n]` induced by a ring homomorphism `f : A →+* B`. Unlike
`Localization.awayMap f n`, its codomain inverts `n : B` itself rather than `f n`. -/
noncomputable def awayMapNatCast (f : A →+* B) (n : ℕ) :
    Localization.Away (n : A) →+* Localization.Away (n : B) :=
  IsLocalization.map (M := Submonoid.powers (n : A)) (T := Submonoid.powers (n : B)) _ f
    (by rintro x ⟨k, rfl⟩; exact ⟨k, by simp⟩)

/-- `Localization.awayMapNatCast f n` sends `[a]` to `[f a]`. -/
@[simp]
theorem awayMapNatCast_algebraMap (f : A →+* B) (n : ℕ) (a : A) :
    awayMapNatCast f n (algebraMap A _ a) = algebraMap B _ (f a) :=
  IsLocalization.map_eq _ _

/-- The identity of `A` induces the identity of `A[1/n]`. -/
@[simp]
theorem awayMapNatCast_id (n : ℕ) :
    awayMapNatCast (RingHom.id A) n = RingHom.id (Localization.Away (n : A)) :=
  IsLocalization.ringHom_ext (Submonoid.powers (n : A)) <| RingHom.ext fun a ↦ by simp

/-- The map induced by a composite is the composite of the induced maps. -/
theorem awayMapNatCast_comp (g : B →+* C) (f : A →+* B) (n : ℕ) :
    awayMapNatCast (g.comp f) n = (awayMapNatCast g n).comp (awayMapNatCast f n) :=
  IsLocalization.ringHom_ext (Submonoid.powers (n : A)) <| RingHom.ext fun a ↦ by simp

end Localization
