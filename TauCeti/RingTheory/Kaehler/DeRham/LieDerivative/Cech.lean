/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Tactic.Abel

/-!
# The Čech correction for two changes of lift

`CliffordAlgebra.contractLeft_firstEdge_commutator` expresses the two-edge commutator
of signed contractions as the alternating boundary of a double contraction.
-/

public section

universe u v

namespace CliffordAlgebra

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M}

/-- On a triple intersection let a,b be the changes of one lift on consecutive
edges, and c,d those of a second lift. The commutator along the two edges is
the Čech boundary of the negative double contraction homotopy. The two inputs
are the forms at the last two vertices, after restriction to the intersection. -/
theorem contractLeft_firstEdge_commutator (a b c d : Module.Dual R M)
    (x y : CliffordAlgebra Q) :
    let σ := involute (Q := Q)
    let T := fun e z ↦ contractLeft (Q := Q) e (σ z)
    let H := fun e f z ↦ -contractLeft (Q := Q) f (T e z)
    T a (T d y) - T c (T b y) =
      σ (H b d y - H (a + b) (c + d) y + H a c x) + H a c (σ (y - x)) := by
  intro σ T H
  simp only [H, T, σ, map_neg, map_sub, map_add, involute_contractLeft, involute_involute,
    LinearMap.add_apply, neg_neg]
  rw [contractLeft_comm a d]
  abel

end CliffordAlgebra
