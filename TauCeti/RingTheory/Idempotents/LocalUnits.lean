/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import TauCeti.RingTheory.Idempotents.Module

/-!
# Orthogonal idempotents whose finite sums are local units on a module

Let `e i` be orthogonal idempotents of a semiring `R`, and let `M` be an `R`-module. The sum of the
`e i • M` is always direct. It is `M` exactly when every element of `M` is fixed by a finite sum of
the `e i`. The family can be infinite, and different elements can need different finite sums. The
file `TauCeti.RingTheory.Idempotents.Module` has the case of one finite sum equal to `1`.

## Main results

* `TauCeti.isInternal_smul_top_iff`: the criterion.
* `TauCeti.coe_decompose_smul_top`: the component of `x` at `i` is `e i • x`.
-/

public section

open DirectSum
open scoped Pointwise

namespace TauCeti

variable {S M R ι : Type*} [Semiring S] [Semiring R] [AddCommMonoid M] [Module S M] [Module R M]
  [SMulCommClass R S M] {e : ι → R} [DecidableEq ι]

/-- For orthogonal idempotents `e i`, the component of `x` at `i` in a decomposition of `M` into the
`e i • M` is `e i • x`. -/
theorem coe_decompose_smul_top (he : OrthogonalIdempotents e)
    [Decomposition fun i => e i • (⊤ : Submodule S M)] (x : M) (i : ι) :
    (decompose (fun i => e i • (⊤ : Submodule S M)) x i : M) = e i • x := by
  rw [← smul_coeLinearMap_smul_top he]
  -- the inverse of `decompose` is by definition the sum of the components
  exact congrArg (e i • ·) ((decompose fun i => e i • (⊤ : Submodule S M)).symm_apply_apply x)

/-- **Orthogonal idempotents with finite sums as local units decompose a module.** For orthogonal
idempotents `e i`, the module `M` is the direct sum of the `e i • M` exactly when every element of
`M` is fixed by a finite sum of the `e i`. -/
theorem isInternal_smul_top_iff (he : OrthogonalIdempotents e) :
    (IsInternal fun i => e i • (⊤ : Submodule S M)) ↔
      ∀ x : M, ∃ s : Finset ι, ∑ i ∈ s, e i • x = x := by
  classical
  refine ⟨fun h x => ?_,
    fun h => ⟨fun z w hzw => DFinsupp.ext fun j => Subtype.ext ?_, fun x => ?_⟩⟩
  · let _ := h.chooseDecomposition
    refine ⟨(decompose (fun i => e i • (⊤ : Submodule S M)) x).support, ?_⟩
    simp only [← coe_decompose_smul_top (S := S) he]
    exact sum_support_decompose _ x
  · -- `coeAddMonoidHom` and `coeLinearMap` are by definition the same function
    replace hzw : coeLinearMap (fun i => e i • (⊤ : Submodule S M)) z =
      coeLinearMap (fun i => e i • (⊤ : Submodule S M)) w := hzw
    rw [← smul_coeLinearMap_smul_top he z j, ← smul_coeLinearMap_smul_top he w j, hzw]
  · obtain ⟨s, hs⟩ := h x
    refine ⟨∑ i ∈ s, DirectSum.of (fun i => ↥(e i • (⊤ : Submodule S M))) i
      ⟨e i • x, Submodule.smul_mem_pointwise_smul _ _ _ trivial⟩, ?_⟩
    rw [map_sum]
    simpa only [coeAddMonoidHom_of] using hs

end TauCeti
