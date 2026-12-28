/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.RelSeries
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient
import TauCeti.RingTheory.Ideal.Idempotent.Reduction

/-!
# Finite heredity chains

A step from `I` to `J` requires strict inclusion and left heredity of the image
of `J` in the quotient by `I`. We allow arbitrary endpoints to support cutting
and concatenating chains. A `RelSeries` records all terms, including the first
and last. Its length counts the steps, so a full chain in the zero ring has
length zero.

## References

* V. Dlab and C. M. Ringel, *A construction for quasi-hereditary algebras*,
  Compositio Math. 70 (1989), §4. We use left modules and list the ideals in
  increasing order.
-/

public section

namespace TwoSidedIdeal

variable {A : Type*} [Ring A]

/-- A strict inclusion whose layer is a left heredity ideal in the lower quotient. -/
def IsHeredityStep (I J : TwoSidedIdeal A) : Prop :=
  I < J ∧ (J.map (Quotient.mk I)).IsLeftHeredity

/-- A series of ideals whose successive layers are left heredity ideals. -/
abbrev HereditySeries (A : Type*) [Ring A] :=
  RelSeries {(I, J) : TwoSidedIdeal A × TwoSidedIdeal A | IsHeredityStep I J}

/-- Existence of a full finite heredity chain, with no finiteness hypothesis on the ring. -/
def _root_.TauCeti.HasHeredityChain (A : Type*) [Ring A] : Prop :=
  ∃ s : HereditySeries A, s.head = ⊥ ∧ s.last = ⊤

open TauCeti

variable {I J : TwoSidedIdeal A}

/-- Read off the inclusion and the layer of a step. -/
theorem isHeredityStep_iff :
    IsHeredityStep I J ↔ I < J ∧ (J.map (Quotient.mk I)).IsLeftHeredity :=
  Iff.rfl

/-- A heredity step is a strict inclusion. -/
theorem IsHeredityStep.lt (e : IsHeredityStep I J) : I < J := e.1

/-- The layer of a heredity step is a left heredity ideal. -/
theorem IsHeredityStep.isLeftHeredity_map_mk (e : IsHeredityStep I J) :
    (J.map (Quotient.mk I)).IsLeftHeredity := e.2

/-- A heredity step survives reduction modulo the Jacobson radical. -/
theorem IsHeredityStep.map_quotientMk_jacobson_lt (h : IsHeredityStep I J) :
    I.asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A)) <
      J.asIdeal.map (Ideal.Quotient.mk (Ring.jacobson A)) := by
  have hi := h.isLeftHeredity_map_mk.idempotent
  have hr := h.isLeftHeredity_map_mk.radical
  rw [Quotient.asIdeal_map_mk] at hi hr
  have hlt : I.asIdeal < J.asIdeal := by
    simpa only [lt_iff_le_not_ge, asIdeal_le_asIdeal] using h.lt
  refine Ideal.map_quotientMk_lt_of_mul_self_eq_of_mul_mul_eq_bot hlt hi ?_
  apply bot_unique
  exact (Ideal.mul_mono_left (Ideal.mul_mono_right
    (Ideal.map_le_iff_le_comap.mpr (Ring.le_comap_jacobson _)))).trans_eq hr

/-- A full chain starts at zero and ends at the whole ring. -/
theorem _root_.TauCeti.hasHeredityChain_iff :
    HasHeredityChain A ↔ ∃ s : HereditySeries A, s.head = ⊥ ∧ s.last = ⊤ :=
  Iff.rfl

/-- A map of ideals preserving heredity steps and both endpoints carries a full
heredity chain to a full heredity chain. -/
theorem _root_.TauCeti.HasHeredityChain.of_map {B : Type*} [Ring B] (h : HasHeredityChain A)
    (f : TwoSidedIdeal A → TwoSidedIdeal B)
    (hf : ∀ U V, IsHeredityStep U V → IsHeredityStep (f U) (f V))
    (h₀ : f ⊥ = ⊥) (h₁ : f ⊤ = ⊤) : HasHeredityChain B := by
  obtain ⟨s, hs, ht⟩ := hasHeredityChain_iff.mp h
  refine hasHeredityChain_iff.mpr ⟨s.map ⟨f, fun e ↦ hf _ _ e⟩, ?_, ?_⟩
  · rw [RelSeries.head_map, hs]
    exact h₀
  · rw [RelSeries.last_map, ht]
    exact h₁

/-- Each term contains the starting ideal. -/
theorem HereditySeries.head_le (s : HereditySeries A) (i : Fin (s.length + 1)) :
    s.head ≤ s i := by
  -- Forget the layer condition while keeping the same indices and ideals.
  let t : LTSeries (TwoSidedIdeal A) := s.ofLE (fun _ h ↦ IsHeredityStep.lt h)
  exact LTSeries.head_le t i

end TwoSidedIdeal
