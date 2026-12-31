/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Order
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# The Sierpiński space and the opens of a two-point space

Mathlib equips `Prop` with the Sierpiński topology (`sierpinskiSpace`), in which `{True}` is open
(`isOpen_singleton_true`). This file records the complementary closed-point and irreducibility
properties of `Prop`: `{False}` is closed, `{True}` is dense (hence not closed), and `Prop` is an
irreducible space (hence connected via `IrreducibleSpace.connectedSpace`).

For a space with two points and strict specialization from the generic point to the closed point,
the only nonempty proper open is the generic singleton.

## Main results

* `TauCeti.isOpen_iff_of_two_points`: the opens of such a space are the empty set, the generic
  singleton and the whole space.
* `TauCeti.isClosed_singleton_false`: `{False}` is closed in `Prop`.
* `TauCeti.not_isClosed_singleton_true`: `{True}` is not closed in `Prop`.
* `TauCeti.irreducibleSpace_prop`: `Prop` with the Sierpiński topology is an irreducible space.
-/

public section

open Set Topology

namespace TauCeti

/-- If every point is `η` or `s` and `η` specializes strictly to `s`, the opens are precisely
`∅`, `{η}` and `Set.univ`. -/
theorem isOpen_iff_of_two_points {X : Type*} [TopologicalSpace X] {η s : X}
    (hpoints : ∀ x : X, x = η ∨ x = s) (hηs : η ⤳ s) (hsη : ¬ s ⤳ η) (U : Set X) :
    IsOpen U ↔ U = ∅ ∨ U = {η} ∨ U = Set.univ := by
  have hall : ({η, s} : Set X) = Set.univ := Set.eq_univ_of_forall hpoints
  constructor
  · intro hU
    rcases Set.subset_pair_iff_eq.mp (fun x _ ↦ hpoints x : U ⊆ {η, s}) with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · subst U
      exact (hsη (specializes_of_eq (hηs.mem_open hU rfl : η = s).symm)).elim
    · exact .inr (.inr (h.trans hall))
  · rintro (rfl | rfl | rfl)
    · exact isOpen_empty
    · have : Finite X :=
        Set.finite_univ_iff.mp (hall ▸ (Set.finite_singleton s).insert η)
      refine isOpen_iff_forall_specializes.mpr ?_
      intro x y h hy
      have hy := Set.mem_singleton_iff.mp hy
      subst y
      exact (hpoints x).resolve_right fun e ↦ hsη (e ▸ h)
    · exact isOpen_univ

/-- In the Sierpiński space `Prop`, the singleton `{False}` is closed. -/
@[simp]
theorem isClosed_singleton_false : IsClosed ({False} : Set Prop) := by
  simpa using isOpen_singleton_true.isClosed_compl

/-- In the Sierpiński space `Prop`, the open singleton `{True}` is not closed. -/
@[simp]
theorem not_isClosed_singleton_true : ¬ IsClosed ({True} : Set Prop) := fun h ↦
  false_ne_true <| mem_singleton_iff.1 <| h.closure_eq ▸
    (Topology.IsUpperSet.closure_singleton (a := True)).symm ▸ (bot_le : False ≤ True)

/-- The Sierpiński space `Prop` is irreducible (and hence connected via
`IrreducibleSpace.connectedSpace`), since `{True}` is dense. -/
instance irreducibleSpace_prop : IrreducibleSpace Prop where
  toNonempty := inferInstance
  isPreirreducible_univ := by simpa using (isPreirreducible_singleton (x := True)).closure

end TauCeti

end
