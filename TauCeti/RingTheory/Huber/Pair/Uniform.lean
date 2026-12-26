/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Huber.Uniform

/-!
# Rings of integral elements and uniformity

A ring of integral elements `A⁺` is contained in the set `A°` of power-bounded elements, so it is
bounded when `A` is uniform. If `A` has a pseudouniformiser `ϖ`, then `ϖ A° ⊆ A⁺`, and so the
boundedness of any one ring of integral elements conversely implies that `A` is uniform.

## Main results

* `TauCeti.Huber.IsRingOfIntegralElements.isBounded`: a plus ring in a uniform ring is bounded.
* `TauCeti.Huber.IsRingOfIntegralElements.isUniform_iff_isBounded`: if the ambient ring has a
  pseudouniformiser, it is uniform exactly when one given plus ring is bounded.

## References

* [Wedhorn, *Adic Spaces*][wedhorn_adic], Definition 7.14.
-/

public section

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] {Aplus : Subring A}

/-- A ring of integral elements in a uniform ring is bounded, since it is contained in `A°`. -/
theorem IsRingOfIntegralElements.isBounded [IsUniform A] (h : IsRingOfIntegralElements Aplus) :
    IsBounded (Aplus : Set A) :=
  IsUniform.isBounded_powerBoundedSubring.subset h.le_powerBoundedSubring

/-- **Uniformity is detected on any ring of integral elements.** If the ambient ring has a
pseudouniformiser `ϖ`, it is uniform exactly when a given ring of integral elements `A⁺` is
bounded, because `ϖ A° ⊆ A°° ⊆ A⁺`. -/
theorem IsRingOfIntegralElements.isUniform_iff_isBounded (h : IsRingOfIntegralElements Aplus)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) : IsUniform A ↔ IsBounded (Aplus : Set A) := by
  refine ⟨fun _ ↦ h.isBounded, fun hb ↦ isUniform_iff.mpr ?_⟩
  refine ((isBounded_singleton (↑hϖ.isUnit.unit⁻¹ : A)).mul hb).subset fun x hx ↦ ?_
  exact ⟨_, rfl, x * ϖ, h.mem_of_isTopologicallyNilpotent
    (hx.isTopologicallyNilpotent_mul hϖ.isTopologicallyNilpotent), by
      simp [mul_comm x, ← mul_assoc]⟩

end TauCeti.Huber
