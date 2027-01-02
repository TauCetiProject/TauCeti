/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.Iso
public import TauCeti.RepresentationTheory.Species.PiBimodule
public import TauCeti.RingTheory.Ideal.Cotangent.Presentation
import TauCeti.RingTheory.SimpleRing.Pi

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

`RingEquiv.exists_speciesOfRadicalQuotient_iso` compares two presentations of the
same radical quotient. The matching of vertices and division rings comes from
`RingEquiv.exists_equiv_factors`. The arrow maps fix the corresponding corners in `B/J²`.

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

namespace RingEquiv

variable {B : Type u} [Ring B] {ι κ : Type*} {D : ι → Type u} {E : κ → Type u}
  [∀ i, DivisionRing (D i)] [∀ k, DivisionRing (E k)]
  (e : B ⧸ Ring.jacobson B ≃+* ∀ i, D i) (f : B ⧸ Ring.jacobson B ≃+* ∀ k, E k)
  [∀ i j, Module.Finite (D j) (PiBimodule.vertexComponent D ℕ e.CotangentBimodule j i)]
  [∀ i j, Module.Finite (D i)ᵐᵒᵖ (PiBimodule.vertexComponent D ℕ e.CotangentBimodule j i)]
  [∀ k l, Module.Finite (E l) (PiBimodule.vertexComponent E ℕ f.CotangentBimodule l k)]
  [∀ k l, Module.Finite (E k)ᵐᵒᵖ (PiBimodule.vertexComponent E ℕ f.CotangentBimodule l k)]

/-- The species of a fixed ring is independent of the presentation of its radical quotient.
The scalar maps identify the two quotient coordinates, and each arrow map preserves the
image of the radical class in `B/J²`. -/
theorem exists_speciesOfRadicalQuotient_iso :
    ∃ t : e.speciesOfRadicalQuotient.Iso f.speciesOfRadicalQuotient,
      (∀ i x, f x (t.vertex i) = t.scalar i (e x i)) ∧
      ∀ i j x, f.vertexComponentToQuotientSquare (t.vertex i) (t.vertex j)
        (t.map i j x) = e.vertexComponentToQuotientSquare i j x := by
  obtain ⟨σ, hσ⟩ := (e.symm.trans f).exists_equiv_factors
  choose d hd using hσ
  have h (i : ι) (x : B ⧸ Ring.jacobson B) : f x (σ i) = d i (e x i) := by
    simpa only [trans_apply, symm_apply_apply] using hd i (e x)
  choose t ht hl hr using e.exists_vertexComponentEquiv f h
  exact ⟨⟨σ, d, t, hl, hr⟩, h, ht⟩

end RingEquiv
