/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.BanachModule.ProductNorm
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Scalar equalizer in the completed tensor product

For a complete nontrivially normed field K and an ultrametric normed extension C,
`tmul_one_eq_one_tmul_iff_mem_range` identifies the elements of C with equal images
under the two maps to the completed tensor product of C with itself over K.
These elements are precisely the scalars from K.

## References

* K. Kedlaya and R. Liu, *Relative p-adic Hodge theory II: imperfect period rings*,
  Proposition 8.2.1, p. 162, for the scalar equalizer.
* Mathlib, `Algebra.IsEffective.of_faithfullyFlat`, and Tau Ceti,
  `Huber.BanachModule.CompletedTensor.toCompletion_inj`.
-/

public section

namespace TauCeti.Huber.BanachModule.CompletedTensor

/-- Over a complete nontrivially normed field K, an element of an ultrametric
normed field extension C comes from K exactly when its two elementary tensors
with one agree in the completed tensor product. -/
theorem tmul_one_eq_one_tmul_iff_mem_range (K : Type*) [NontriviallyNormedField K]
    [CompleteSpace K] {C : Type*} [NormedField C] [IsUltrametricDist C]
    [NormedAlgebra K C] (x : C) :
    tmul K C C x 1 = tmul K C C 1 x ↔ x ∈ Set.range (algebraMap K C) := by
  rw [← toCompletion_tmul, ← toCompletion_tmul, toCompletion_inj, ← sub_eq_zero,
    ← Algebra.TensorProduct.includeLeftSubRight_apply]
  exact Algebra.IsEffective.of_faithfullyFlat K C x

end TauCeti.Huber.BanachModule.CompletedTensor
