/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Real and imaginary parts of complex-valued continuous alternating maps

A real-valued continuous alternating map `c : M [⋀^ι]→L[ℝ] ℝ` is viewed as complex-valued by
composing with `Complex.ofRealCLM`. Its real part, the composition with `Complex.reCLM`, is `c`
again, and its imaginary part, the composition with `Complex.imCLM`, is zero.

## Main results

* `Complex.reCLM_compContinuousAlternatingMap_ofRealCLM`: the real part of a real-valued map.
* `Complex.imCLM_compContinuousAlternatingMap_ofRealCLM`: the imaginary part of a real-valued
  map.
* `ContinuousAlternatingMap.ext_reCLM_imCLM`: complex-valued maps with the same real and imaginary
  parts are equal.
-/

public section

namespace Complex

variable {M ι : Type*} [TopologicalSpace M] [AddCommGroup M] [Module ℝ M]

/-- The real part of a real-valued alternating map, viewed as complex-valued, is itself. -/
@[simp]
theorem reCLM_compContinuousAlternatingMap_ofRealCLM (c : M [⋀^ι]→L[ℝ] ℝ) :
    reCLM.compContinuousAlternatingMap (ofRealCLM.compContinuousAlternatingMap c) = c := by
  ext v
  simp

/-- The imaginary part of a real-valued alternating map, viewed as complex-valued, is zero. -/
@[simp]
theorem imCLM_compContinuousAlternatingMap_ofRealCLM (c : M [⋀^ι]→L[ℝ] ℝ) :
    imCLM.compContinuousAlternatingMap (ofRealCLM.compContinuousAlternatingMap c) = 0 := by
  ext v
  simp

end Complex

namespace ContinuousAlternatingMap

variable {M ι : Type*} [TopologicalSpace M] [AddCommGroup M] [Module ℝ M]

/-- Complex-valued continuous alternating maps with the same real and imaginary parts are
equal. -/
theorem ext_reCLM_imCLM {f g : M [⋀^ι]→L[ℝ] ℂ}
    (hre : Complex.reCLM.compContinuousAlternatingMap f =
      Complex.reCLM.compContinuousAlternatingMap g)
    (him : Complex.imCLM.compContinuousAlternatingMap f =
      Complex.imCLM.compContinuousAlternatingMap g) : f = g := by
  ext v
  exact Complex.ext congr($hre v) congr($him v)

end ContinuousAlternatingMap
