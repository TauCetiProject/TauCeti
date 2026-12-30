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

Let `e i` be orthogonal idempotents of a semiring `R`, and let `M` be an `R`-module with a commuting
action of a semiring `S`. The `e i • M` are `S`-submodules of `M`, in general not `R`-submodules.
For `S = ℕ` they are additive submonoids. Their sum is always direct. It is `M` exactly when every
element of `M` is fixed by a finite sum of the `e i`. The family can be infinite, and different
elements can need different finite sums. The file `TauCeti.RingTheory.Idempotents.Module` has the
case of one finite sum equal to `1`.

## Main results

* `OrthogonalIdempotents.isInternal_smul_top_iff`: the criterion.
* `OrthogonalIdempotents.coe_decompose_smul_top`: the component of `x` at `i` is `e i • x`.
-/

public section

open DirectSum TauCeti
open scoped Pointwise

namespace OrthogonalIdempotents

variable {S M R ι : Type*} [Semiring S] [Semiring R] [AddCommMonoid M] [Module S M] [Module R M]
  [SMulCommClass R S M] {e : ι → R} [DecidableEq ι]

/-- For orthogonal idempotents `e i`, the component of `x` at `i` in a decomposition of `M` into the
`S`-submodules `e i • M` is `e i • x`. -/
theorem coe_decompose_smul_top (he : OrthogonalIdempotents e)
    [Decomposition fun i => e i • (⊤ : Submodule S M)] (x : M) (i : ι) :
    (decompose (fun i => e i • (⊤ : Submodule S M)) x i : M) = e i • x := by
  rw [← smul_coeLinearMap_smul_top he]
  -- the inverse of `decompose` is by definition the sum of the components
  exact congrArg (e i • ·) ((decompose fun i => e i • (⊤ : Submodule S M)).symm_apply_apply x)

/-- The map from the external direct sum of the `S`-submodules `e i • M` to `M` is injective, for
orthogonal idempotents `e i`. -/
theorem coeLinearMap_smul_top_injective (he : OrthogonalIdempotents e) :
    Function.Injective (coeLinearMap fun i => e i • (⊤ : Submodule S M)) := fun z w h =>
  DFinsupp.ext fun j => Subtype.ext <| by
    rw [← smul_coeLinearMap_smul_top he z j, ← smul_coeLinearMap_smul_top he w j, h]

/-- **Orthogonal idempotents with finite sums as local units decompose a module.** Let `e i` be
orthogonal idempotents of `R`, and let `S` act on the `R`-module `M`, commuting with `R`. Then `M`
is the direct sum of the `S`-submodules `e i • M` exactly when every element of `M` is fixed by a
finite sum of the `e i`. For `S = ℕ` this is a decomposition into additive submonoids. -/
theorem isInternal_smul_top_iff (he : OrthogonalIdempotents e) :
    (IsInternal fun i => e i • (⊤ : Submodule S M)) ↔
      ∀ x : M, ∃ s : Finset ι, ∑ i ∈ s, e i • x = x := by
  classical
  -- `coeAddMonoidHom` and `coeLinearMap` are by definition the same function
  refine ⟨fun h x => ?_, fun h => ⟨he.coeLinearMap_smul_top_injective, fun x => ?_⟩⟩
  · let _ := h.chooseDecomposition
    refine ⟨(decompose (fun i => e i • (⊤ : Submodule S M)) x).support, ?_⟩
    simp only [← he.coe_decompose_smul_top (S := S)]
    exact sum_support_decompose _ x
  · obtain ⟨s, hs⟩ := h x
    refine ⟨∑ i ∈ s, DirectSum.of (fun i => ↥(e i • (⊤ : Submodule S M))) i
      ⟨e i • x, Submodule.smul_mem_pointwise_smul _ _ _ trivial⟩, ?_⟩
    rw [map_sum]
    simpa only [coeAddMonoidHom_of] using hs

end OrthogonalIdempotents
