/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Bounded.Basic
public import TauCeti.RingTheory.Prismatic.Hom
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism

/-!
# Relative completeness of bounded prisms

The underlying ring and Hodge–Tate quotient of a bounded target are complete
for the ideal of definition of the source.
-/

public section

namespace TauCeti.Prism.Hom

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}

/-- The bounded target is complete over the source. -/
theorem isAdicComplete_of_bounded (f : Hom P Q) (hQ : Q.IsBounded) :
    letI := f.toRingHom.toAlgebra
    IsAdicComplete P.idealOfDefinition B := by
  let := f.toRingHom.toAlgebra
  rw [← IsAdicComplete.map_algebraMap_iff (S := B), RingHom.algebraMap_toAlgebra,
    f.map_idealOfDefinition]
  exact hQ.isAdicComplete

/-- The Hodge–Tate quotient is complete over the source. -/
theorem isAdicComplete_quotient_of_bounded (f : Hom P Q) (hQ : Q.IsBounded) :
    letI := f.toRingHom.toAlgebra
    IsAdicComplete P.idealOfDefinition (B ⧸ P.ideal.map (algebraMap A B)) := by
  let := f.toRingHom.toAlgebra
  rw [← IsAdicComplete.map_algebraMap_iff (S := B), RingHom.algebraMap_toAlgebra,
    f.map_idealOfDefinition, f.map_ideal_eq]
  exact hQ.isAdicComplete_quotient

end TauCeti.Prism.Hom
