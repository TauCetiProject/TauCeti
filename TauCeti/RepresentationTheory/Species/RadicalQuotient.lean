/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.RepresentationTheory.Species.PiBimodule
public import TauCeti.RingTheory.Ideal.Cotangent.Presentation

/-!
# The species of a basic artinian ring

Given a presentation of the radical quotient of `B` as a product of division rings,
`RingEquiv.speciesOfRadicalQuotient` applies `TauCeti.Species.ofPiBimodule` to the first
radical layer `J/J²`. Only the individual components need to be finite on each side.
For a ring artinian on both sides these instances follow from Hopkins–Levitzki and
finite generation of the radical on each side.

For left modules the arrow from `i` to `j` is the component cut out on the left by the
target idempotent and on the right by the source idempotent. The equivalence
`RingEquiv.radicalLayerCornerEquiv` identifies it with the corner in `B/J²` for any
lifts of these two idempotents.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, §4, p. 238, with the left module convention.
-/

public section

open TauCeti

universe u v

/-- The species of a ring with a given decomposition of its radical quotient. -/
noncomputable abbrev RingEquiv.speciesOfRadicalQuotient {B : Type u} [Ring B] {ι : Type v}
    {D : ι → Type u} [∀ i, DivisionRing (D i)] (e : B ⧸ Ring.jacobson B ≃+* ∀ i, D i)
    [∀ i j, Module.Finite (D j) (PiBimodule.vertexComponent D ℕ e.CotangentBimodule j i)]
    [∀ i j, Module.Finite (D i)ᵐᵒᵖ (PiBimodule.vertexComponent D ℕ e.CotangentBimodule j i)] :
    Species.{u} ι :=
  Species.ofPiBimodule D e.CotangentBimodule
