/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Naturality
public import TauCeti.Topology.Instances.AddCircle.MobiusModule.Complex
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Invertible

/-!
# Complexification kills the Möbius class in projective K₀

Write `R` for the ring of continuous real functions on the circle and `M` for the sections
of the Möbius line. By `TauCeti.addOrderOf_kZero_mobiusSections`, the class `[M] - [R]`
has order two.
It belongs to the kernel of extension to continuous complex functions, since
`TauCeti.mobiusSectionsComplexTrivializationEquiv` identifies the complexification of `M`
with the free complex line. In particular this inclusion of rings induces a noninjective
map on projective K₀.

See C. A. Weibel, *The K-book*, Chapter I, (4.9.1), for the real and complex bundles
on the circle.
-/

public section

namespace TauCeti

local notation "R" => C(AddCircle (1 : ℝ), ℝ)
local notation "ofRealCM" =>
  RingHom.compLeftContinuous (AddCircle (1 : ℝ)) (algebraMap ℝ ℂ) Complex.continuous_ofReal

/-- The order-two class of the real Möbius line maps to zero under complexification. -/
theorem kZero_map_ofReal_mobiusSections_eq_zero :
    KZero.map ofRealCM
      (SplitK0.of.{0} ((KZero.finiteProjectiveRightEquivalence R).functor.obj
          (FiniteProjectiveModules.of R (mobiusSections ℝ))) -
        SplitK0.of.{0} (finiteProjectiveModulesRegular Rᵐᵒᵖ)) = 0 := by
  rw [← one_nsmul (SplitK0.of.{0} (finiteProjectiveModulesRegular Rᵐᵒᵖ)),
    ← KZero.splitK0Equiv_symm_classOf, KZero.map_splitK0Equiv_symm,
    FiniteProjectiveModules.map_extendScalars_classOf,
    FiniteProjectiveModules.classOf_one_eq_zero_iff.mpr ⟨mobiusSectionsComplexTrivializationEquiv⟩,
    map_zero]

/-- Extension from real to complex continuous functions on the circle is not injective
on projective K₀. -/
theorem not_injective_kZero_map_ofReal_addCircle :
    ¬ Function.Injective (KZero.map ofRealCM) := by
  intro h
  have hzero := h (kZero_map_ofReal_mobiusSections_eq_zero.trans (map_zero _).symm)
  have horder := addOrderOf_kZero_mobiusSections
  rw [hzero] at horder
  simp at horder

end TauCeti
