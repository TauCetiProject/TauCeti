/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LocalRing.Herbrand.AbsoluteGaloisGroup
public import TauCeti.Topology.Algebra.Group.Filtration.Basic

/-!
# The bundled absolute upper ramification filtration

Bundling the absolute upper ramification groups gives access to the operations on group
filtrations, such as the subgroup Herbrand function. The valuation on the algebraic closure
must be invariant under automorphisms over the base field, as it is over a henselian valuation
ring.
-/

public section

open TauCeti

namespace ValuationSubring

variable {K : Type*} [Field K] (O : ValuationSubring (AlgebraicClosure K))

/-- The absolute upper ramification groups form a filtration by closed normal subgroups when
every `K`-automorphism of the algebraic closure preserves the valuation subring `O`. -/
noncomputable def absoluteUpperRamificationFiltration (hO : O.decompositionSubgroup K = ⊤) :
    GroupFiltration (Field.absoluteGaloisGroup K) where
  toFun := absoluteUpperRamificationGroup K O
  antitone' := absoluteUpperRamificationGroup_antitone O
  isClosed' := isClosed_absoluteUpperRamificationGroup O
  normal' := normal_absoluteUpperRamificationGroup O hO

/-- The step at `u` of the absolute upper ramification filtration is `G_K^u`. -/
@[simp]
theorem absoluteUpperRamificationFiltration_apply (hO : O.decompositionSubgroup K = ⊤) (u : ℝ) :
    O.absoluteUpperRamificationFiltration hO u = absoluteUpperRamificationGroup K O u :=
  (rfl)

end ValuationSubring
