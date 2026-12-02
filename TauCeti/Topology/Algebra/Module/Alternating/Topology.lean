/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Topology

/-!
# Alternatization of continuous alternating maps

Mathlib's continuous linear alternatization `ContinuousMultilinearMap.alternatizationL` sends a
continuous multilinear map `g` to `∑ σ, sign σ • g ∘ σ`. On an alternating map, every term equals
the map itself, so the alternatization multiplies alternating maps by `(card ι)!`. When `(card ι)!`
is invertible in `𝕜`, the alternatization divided by `(card ι)!` is therefore a left inverse of
forgetting that a map is alternating.

## Main declarations

* `ContinuousAlternatingMap.alternatizationL_toContinuousMultilinearMap`: the alternatization of
  an alternating map is `(card ι)!` times it.
* `ContinuousAlternatingMap.inv_factorial_smul_alternatizationL_toContinuousMultilinearMap`:
  dividing the alternatization by `(card ι)!` recovers an alternating map.
-/

public section

namespace ContinuousAlternatingMap

variable {𝕜 ι E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]
  [Fintype ι] [DecidableEq ι]

/-- The alternatization of an alternating map, as a multilinear map, is `(card ι)!` times it. -/
theorem alternatizationL_toContinuousMultilinearMap (ϕ : E [⋀^ι]→L[𝕜] F) :
    ContinuousMultilinearMap.alternatizationL ϕ.toContinuousMultilinearMap =
      (Fintype.card ι).factorial • ϕ := by
  ext v
  rw [ContinuousMultilinearMap.alternatizationL_apply,
    ← ContinuousMultilinearMap.alternatization_apply_apply,
    alternatization_toContinuousMultilinearMap]

/-- When `(card ι)!` is invertible in `𝕜`, dividing the alternatization of an alternating map, as a
multilinear map, by `(card ι)!` recovers the alternating map. -/
theorem inv_factorial_smul_alternatizationL_toContinuousMultilinearMap
    (hι : ((Fintype.card ι).factorial : 𝕜) ≠ 0) (ϕ : E [⋀^ι]→L[𝕜] F) :
    ((Fintype.card ι).factorial : 𝕜)⁻¹ •
        ContinuousMultilinearMap.alternatizationL ϕ.toContinuousMultilinearMap = ϕ := by
  rw [alternatizationL_toContinuousMultilinearMap, ← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ hι]

end ContinuousAlternatingMap
