/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import Mathlib.LinearAlgebra.LeftExact

/-!
# Left exactness of the smooth dual

A right exact pair of representations dualizes to an exact pair of smooth duals over a
commutative ring. No smoothness of the original representations or averaging is required.
-/

public section

namespace Representation

variable {R G V W X : Type*} [CommRing R] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X]
  {ρ : Representation R G V} {σ : Representation R G W} {τ : Representation R G X}

/-- A smooth functional on the middle representation lies in the image of `g.smoothDualMap`
exactly when it vanishes on the image of `f`, for a right exact pair `f`, `g`.
The original representations need not be smooth, and no averaging is required. -/
theorem IntertwiningMap.smoothDualMap_exact_of_exact_of_surjective (f : IntertwiningMap ρ σ)
    (g : IntertwiningMap σ τ) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact g.smoothDualMap f.smoothDualMap := by
  have hfg' : Function.Exact f.toLinearMap g.toLinearMap := by
    intro w
    simpa only [Set.mem_range, IntertwiningMap.toLinearMap_apply] using hfg w
  have halg : Function.Exact g.toLinearMap.dualMap f.toLinearMap.dualMap := by
    simpa only [LinearMap.dualMap_eq_lcomp] using
      (LinearMap.exact_lcomp_of_exact_of_surjective R hfg' hg)
  intro l
  constructor
  · intro hl
    have hz : f.toLinearMap.dualMap l.val = 0 := by
      simpa only [IntertwiningMap.coe_smoothDualMap_apply, Submodule.coe_zero] using
        congrArg Subtype.val hl
    obtain ⟨m, hm⟩ := (halg l.val).mp hz
    have hm' : g.dualMap m = l.val := by
      simpa only [← IntertwiningMap.toLinearMap_dualMap,
        IntertwiningMap.toLinearMap_apply] using hm
    have hi : Function.Injective g.dualMap := by
      rw [← IntertwiningMap.coe_toLinearMap, IntertwiningMap.toLinearMap_dualMap]
      exact LinearMap.dualMap_injective_of_surjective hg
    have hsm : m ∈ τ.dual.smoothVectors := by
      rw [mem_smoothVectors_iff, ← g.dualMap.stabilizer_apply_of_injective hi, hm']
      exact mem_smoothVectors_iff.mp (Subrepresentation.mem_toSubmodule.mp l.property)
    refine ⟨⟨m, hsm⟩, Subtype.ext ?_⟩
    simpa only [IntertwiningMap.coe_smoothDualMap_apply] using hm
  · rintro ⟨m, rfl⟩
    apply Subtype.ext
    simpa only [IntertwiningMap.coe_smoothDualMap_apply, Submodule.coe_zero] using
      halg.apply_apply_eq_zero m.val
end Representation
