/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Inseparable

/-!
# Lifting specialization pairs

A map lifts specialization pairs when both endpoints can be lifted together. A surjective
specializing or generalizing map even allows one to prescribe the lift of one endpoint.
-/

public section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : X → Y} {g : Y → Z}

namespace TauCeti

/-- Every specialization in the target lifts to a specialization in the source. -/
def LiftsSpecializationPairs (f : X → Y) : Prop :=
  ∀ ⦃y y' : Y⦄, y ⤳ y' → ∃ x x' : X, x ⤳ x' ∧ f x = y ∧ f x' = y'

/-- The pointwise form of specialization lifting. -/
theorem liftsSpecializationPairs_iff :
    LiftsSpecializationPairs f ↔
      ∀ ⦃y y' : Y⦄, y ⤳ y' → ∃ x x' : X, x ⤳ x' ∧ f x = y ∧ f x' = y' :=
  Iff.rfl

/-- Lifting constant pairs gives surjectivity. -/
theorem LiftsSpecializationPairs.surjective (hf : LiftsSpecializationPairs f) :
    Function.Surjective f := by
  intro y
  obtain ⟨x, _, _, hx, _⟩ := hf (specializes_refl y)
  exact ⟨x, hx⟩

/-- The identity lifts all specialization pairs. -/
@[simp]
theorem LiftsSpecializationPairs.id : LiftsSpecializationPairs (@id X) :=
  fun _ _ h ↦ ⟨_, _, h, rfl, rfl⟩

/-- Lift a specialization pair successively through two maps. -/
theorem LiftsSpecializationPairs.comp (hg : LiftsSpecializationPairs g)
    (hf : LiftsSpecializationPairs f) : LiftsSpecializationPairs (g ∘ f) := by
  intro z z' h
  obtain ⟨y, y', hy, rfl, rfl⟩ := hg h
  obtain ⟨x, x', hx, rfl, rfl⟩ := hf hy
  exact ⟨x, x', hx, rfl, rfl⟩

end TauCeti

/-- A surjective specializing map lifts pairs starting at any lift of the first point. -/
theorem SpecializingMap.liftsSpecializationPairs (hf : SpecializingMap f)
    (hs : Function.Surjective f) : TauCeti.LiftsSpecializationPairs f := by
  intro y y' h
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨x', hx, he⟩ := hf h
  exact ⟨x, x', hx, rfl, he⟩

/-- A surjective generalizing map lifts pairs starting at any lift of the second point. -/
theorem GeneralizingMap.liftsSpecializationPairs (hf : GeneralizingMap f)
    (hs : Function.Surjective f) : TauCeti.LiftsSpecializationPairs f := by
  intro y y' h
  obtain ⟨x', rfl⟩ := hs y'
  obtain ⟨x, hx, he⟩ := hf h
  exact ⟨x, x', hx, he, rfl⟩
