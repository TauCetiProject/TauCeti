/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Surjectivity of the reduction maps between polynomial quotients

For polynomials `g ∣ f` over an `R`-algebra `S`, Mathlib's `AdjoinRoot.algHomOfDvd` is the reduction
map `S[X]/(f) → S[X]/(g)`. This file shows that it is surjective.

## Main results

* `AdjoinRoot.algHomOfDvd_surjective`: the reduction map `AdjoinRoot f →ₐ[R] AdjoinRoot g` is
  surjective for every `g ∣ f`.
-/

public section

open Polynomial

namespace AdjoinRoot

/-- The reduction map `AdjoinRoot.algHomOfDvd` to the quotient by a divisor `g ∣ f` is
surjective. -/
theorem algHomOfDvd_surjective (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {f g : S[X]} (h : g ∣ f) : Function.Surjective (algHomOfDvd R f g h) := by
  intro y
  obtain ⟨p, rfl⟩ := mk_surjective y
  exact ⟨mk f p, algHomOfDvd_mk h p⟩

end AdjoinRoot
