/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.VectorBundle.Constructions

/-!
# Finiteness of the fibres of a pullback bundle

The fibre of `f *ᵖ E` at `x` is a finite module when the fibre `E (f x)` is
(`Bundle.Pullback.instModuleFinite`). Over a field, this says that the pullback of a bundle with
finite-dimensional fibres has finite-dimensional fibres. The other structures on the fibres of a
pullback are in `TauCeti.Topology.VectorBundle.Pullback`.
-/

public section

open Bundle

namespace Bundle.Pullback

/-- A pullback fibre is a finite module when the original fibre is. Over a field, this says that the
fibres of the pullback of a bundle with finite-dimensional fibres are finite-dimensional. -/
instance instModuleFinite {B B' : Type*} {E : B → Type*} (f : B' → B) {R : Type*} [Semiring R]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)] (x : B') [Module.Finite R (E (f x))] :
    Module.Finite R ((f *ᵖ E) x) :=
  inferInstanceAs (Module.Finite R (E (f x)))

end Bundle.Pullback
