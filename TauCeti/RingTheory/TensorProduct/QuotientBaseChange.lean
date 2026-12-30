/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.IsTensorProduct

import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

/-!
# Base change of quotient modules

Let `j : M → M'` be a base change of modules along `R → S`, and let `K` be a submodule of `M`. The
quotient of `M'` by the `S`-span of the image of `K` is then a base change of `M ⧸ K`: right
exactness of the tensor product, stated for the predicate `IsBaseChange` so that it applies to
explicit models of the base change, such as `(ι → R) → (ι → S)`. No flatness is needed.

## Main results

* `IsBaseChange.quotient`: the quotient by the span of the image of `K` is a base change of `M ⧸ K`.
-/

public section

open Submodule TensorProduct

/-- **Quotients commute with base change.** Let `j : M → M'` be a base change along `R → S`, let `K`
be a submodule of `M` and `K'` the `S`-span of its image. Then the map `M ⧸ K → M' ⧸ K'` induced
by `j` is a base change. -/
theorem IsBaseChange.quotient {R S M M' : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [Module S M']
    [IsScalarTower R S M']
    {j : M →ₗ[R] M'} (hj : IsBaseChange S j) {K : Submodule R M} {K' : Submodule S M'}
    (hK : K' = span S (j '' K)) {g : M ⧸ K →ₗ[R] M' ⧸ K'}
    (hg : ∀ m, g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (j m)) : IsBaseChange S g := by
  -- The scalar extension of `K` maps onto `K'`, so both quotients are right exact sequences.
  have hrange : LinearMap.range (hj.equiv.toLinearMap ∘ₗ K.subtype.baseChange S) = K' := by
    rw [LinearMap.range_comp, hK, ← Submodule.baseChange, baseChange_eq_span, map_span]
    congr 1
    ext
    simp
  refine .of_right_exact S (TensorProduct.mk R S K 1) j g (f := K.subtype) (g := K.mkQ)
    (f' := hj.equiv.toLinearMap ∘ₗ K.subtype.baseChange S) (g' := K'.mkQ) ?_ ?_
    (TensorProduct.isBaseChange R K S) hj (LinearMap.exact_subtype_mkQ K) K.mkQ_surjective ?_
    K'.mkQ_surjective
  · ext
    simp [hj.equiv_tmul]
  · ext
    simp [hg]
  · rw [LinearMap.exact_iff, ker_mkQ, hrange]
