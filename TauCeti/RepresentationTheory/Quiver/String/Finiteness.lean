/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Inversion
import TauCeti.Combinatorics.Quiver.BoundedPaths
import TauCeti.RepresentationTheory.Quiver.Symmetrify

/-!
# String classes of bounded length

On a finite quiver, finiteness of the set of paths of bounded length passes to
strings and then to their classes under formal inversion, for any ideal of relations.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v w

variable {k : Type w} [Semiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  [∀ i j : Q, Finite (i ⟶ j)]

/-- There are only finitely many string classes of length less than a given bound. -/
theorem StringClass.finite_setOf_length_lt (I : Ideal (pathAlgebra k Q)) (n : ℕ) :
    {s : StringClass I | s.length < n}.Finite := by
  let (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite (i ⟶ j)
  have h : {x : OrientedString I | x.val.2.2.length < n}.Finite :=
    (Quiver.finite_setOf_length_lt (V := Symmetrify Q) n).preimage
      Subtype.val_injective.injOn
  refine Set.Finite.of_preimage ?_ mk_surjective
  simpa only [Set.preimage_ofPred_eq, length_mk] using h

end TauCeti.PathAlgebra
