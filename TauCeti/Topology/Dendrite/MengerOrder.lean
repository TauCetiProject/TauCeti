/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Dendrite.Basic
public import TauCeti.Topology.MengerOrder.Basic
import TauCeti.Topology.MengerOrder.Components

/-!
# The order of a point of a dendrite

A point of a dendrite has order at most `n`, in the sense of `TauCeti.HasMengerOrderLE`, if and only
if its complement has at most `n` connected components. So a point of a dendrite has order at most
`n` for no `n` if and only if its complement has infinitely many components.

In every preconnected T₁ space, the complement of a point of order at most `n` has at most `n`
components. The converse fails in the circle, where the complement of a point is connected and no
point has order at most `1`.

## Main results

* `TauCeti.DendriteSpace.hasMengerOrderLE_iff`: a point of a dendrite has order at most `n` if and
  only if its complement has at most `n` connected components.
* `TauCeti.DendriteSpace.exists_hasMengerOrderLE_iff_finite`: a point of a dendrite has order at
  most `n` for some `n` if and only if its complement has finitely many connected components.

More general forms of the two directions are in `TauCeti.Topology.MengerOrder.Components`.

## References

* K. Kuratowski, *Topology*, Volume II, Academic Press and PWN, 1968, §51, VI, Theorem 6.
* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992, 10.12 and 10.13.
* A. Illanes, *Continuum Theory*, Springer, 2025, 7.12.
-/

public section

open Set

namespace TauCeti.DendriteSpace

variable {X : Type*} [TopologicalSpace X] [DendriteSpace X] {x : X} {n : ℕ}

/-- **Order and components.** A point of a dendrite has order at most `n` if and only if its
complement has at most `n` connected components. -/
theorem hasMengerOrderLE_iff :
    HasMengerOrderLE x n ↔ ENat.card (ConnectedComponents ({x}ᶜ : Set X)) ≤ n :=
  ⟨HasMengerOrderLE.enatCard_connectedComponents_le,
    hasMengerOrderLE_of_enatCard_connectedComponents_le Filter.univ_mem isCompact_univ
      fun _ _ _ _ ↦ existsUnique_isArcBetween_iff.2⟩

/-- A point of a dendrite has order at most `n` for some `n` if and only if its complement has
finitely many connected components. -/
theorem exists_hasMengerOrderLE_iff_finite :
    (∃ n, HasMengerOrderLE x n) ↔ Finite (ConnectedComponents ({x}ᶜ : Set X)) := by
  simp [hasMengerOrderLE_iff, ← ENat.card_lt_top, lt_top_iff_ne_top, ENat.eq_top_iff_forall_gt]

end TauCeti.DendriteSpace
