/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.RepresentationTheory.SU11.Basic
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# The Borel structure of `SU(1,1)`

`SU(1,1)` carries the subspace topology of `SL(2, ℂ)`, which makes it a topological group
(`TauCeti/RepresentationTheory/SU11/Basic.lean`), but no measurable structure comes with it. This
file equips it with its Borel σ-algebra, on which Haar measures of `SU(1,1)` live.

`SU(1,1)` is second countable, as a subspace of `SL(2, ℂ)`, so its Borel σ-algebra makes
multiplication and inversion measurable and the Borel σ-algebra of `SU11 × SU11` is the product
σ-algebra.

The σ-algebra is taken to be `borel SU11` by definition, so the `MeasurableSpace` and
`BorelSpace` instances agree by construction and no compatibility lemma is needed.
-/

public section

namespace TauCeti

namespace SU11

/-- `SU(1,1)` is second countable, as a subspace of the second-countable group `SL(2, ℂ)`.
Mathlib's instance `TopologicalSpace.Subtype.secondCountableTopology` is stated for the subtype of
a set, and instance search does not apply it to the subtype of the subgroup `su11`. -/
instance : SecondCountableTopology SU11 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- `SU(1,1)` carries its Borel σ-algebra. -/
noncomputable instance : MeasurableSpace SU11 := borel SU11

/-- The measurable sets of `SU(1,1)` are its Borel sets. -/
instance : BorelSpace SU11 := ⟨rfl⟩

end SU11

end TauCeti
