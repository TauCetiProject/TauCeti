/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Circle.BinaryExpansion
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A closed quotient of Cantor space that is not totally disconnected

The binary value of a sequence in `ℕ → Fin 2` lies in the unit interval. Its class modulo
one is `TauCeti.binaryExpansion`. We take equality of the values before passing to the
circle, so the two endpoints remain distinct.

`TauCeti.exists_closed_cantor_quotient` gives the closed kernel relation, a homeomorphism
from its quotient to the unit interval, and the failure of total disconnectedness.
-/

public section

namespace TauCeti

open unitInterval

/-- Binary expansion gives a closed equivalence relation on the profinite space
`ℕ → Fin 2` whose quotient is homeomorphic to the unit interval. The quotient is
connected and has two distinct endpoints, so it is not totally disconnected. -/
theorem exists_closed_cantor_quotient :
    ∃ f : (ℕ → Fin 2) → I, (∀ x, binaryExpansion x = ((f x : ℝ) : UnitAddCircle)) ∧
      IsClosed {p : (ℕ → Fin 2) × (ℕ → Fin 2) | Setoid.ker f p.1 p.2} ∧
      Nonempty (Quotient (Setoid.ker f) ≃ₜ I) ∧
      ¬ TotallyDisconnectedSpace (Quotient (Setoid.ker f)) := by
  let f : (ℕ → Fin 2) → I := fun x ↦
    ⟨Real.ofDigits x, Real.ofDigits_nonneg x, Real.ofDigits_le_one x⟩
  have hc : Continuous f := Real.continuous_ofDigits.subtype_mk _
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, _, hx⟩ := Real.ofDigits_SurjOn (b := 2) (by decide) y.property
    exact ⟨x, Subtype.ext hx⟩
  let g : C(ℕ → Fin 2, I) := ⟨f, hc⟩
  let e := Topology.IsQuotientMap.homeomorph (f := g) (hc.isClosedMap.isQuotientMap hc hs)
  refine ⟨f, binaryExpansion_apply, isClosed_eq (hc.comp continuous_fst)
    (hc.comp continuous_snd), ⟨e⟩, ?_⟩
  intro h
  have : TotallyDisconnectedSpace I := e.totallyDisconnectedSpace
  apply zero_ne_one (α := I)
  exact isConnected_univ.isPreconnected.subsingleton (Set.mem_univ 0) (Set.mem_univ 1)

end TauCeti
