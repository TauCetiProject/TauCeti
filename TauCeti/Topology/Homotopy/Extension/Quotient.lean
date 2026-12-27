/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Homotopy.Extension.Basic
import Mathlib.Tactic.TypeStar
import TauCeti.Topology.Homotopy.OfApplyZero

/-!
# Homotopy left inverses for quotient maps

If the inclusion of a subspace with the homotopy extension property is nullhomotopic, extending
the nullhomotopy from the ambient identity gives a homotopy whose time-one map is constant on the
subspace. This map descends along a quotient identifying distinct points only within the subspace.
Reversing the extended homotopy exhibits the descended map as a homotopy left inverse.

## Main declaration

* `TauCeti.HasHomotopyExtensionProperty.exists_homotopy_left_inverse_of_nullhomotopic` gives a
  homotopy left inverse for such a quotient map.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, proof of Proposition 0.17, for the time-one construction.
-/

public section

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}

/-- A quotient map `q` that identifies distinct points only within a subspace `A` has a homotopy
left inverse if `A` has the homotopy extension property and its inclusion into `X` is
nullhomotopic. -/
theorem HasHomotopyExtensionProperty.exists_homotopy_left_inverse_of_nullhomotopic
    (hA : HasHomotopyExtensionProperty A) {q : C(X, Y)} (hq : Topology.IsQuotientMap q)
    (hf : ∀ x y, q x = q y → x = y ∨ x ∈ A ∧ y ∈ A)
    (hnull : (ContinuousMap.subtypeVal A).Nullhomotopic) :
    ∃ g : C(Y, X), (g.comp q).Homotopic (ContinuousMap.id X) := by
  obtain ⟨p, ⟨H⟩⟩ := hnull
  obtain ⟨F, hF₀, hFA⟩ :=
    hA.exists_extension (ContinuousMap.id X) H.toContinuousMap H.apply_zero
  let f₁ : C(X, X) := F.curry 1
  have hf₁A (a : A) : f₁ a = p := by
    calc
      f₁ a = F (1, a) := ContinuousMap.curry_apply F 1 a
      _ = H (1, a) := hFA 1 a
      _ = p := H.apply_one a
  have hf₁ : Function.FactorsThrough f₁ q := by
    intro x y hxy
    obtain rfl | ⟨hx, hy⟩ := hf x y hxy
    · rfl
    · exact (hf₁A ⟨x, hx⟩).trans (hf₁A ⟨y, hy⟩).symm
  refine ⟨hq.lift f₁ hf₁, ?_⟩
  rw [hq.lift_comp]
  exact ⟨(ContinuousMap.Homotopy.ofApplyZero F hF₀).symm⟩

end TauCeti
