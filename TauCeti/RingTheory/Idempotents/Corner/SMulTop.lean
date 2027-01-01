/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Scalar extensions of ideals in a corner ring

Let `A` be an algebra over a commutative ring `R`, `I` an ideal of `R` and `e` an idempotent of `A`.
The submodule `I (eAe)` of the corner ring is the intersection of `eAe` with `I A`
(`IsIdempotentElem.Corner.mem_smul_top_iff`), since `eAe` is a direct summand of `A`.
-/

public section

namespace IsIdempotentElem

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {e : A}
  {he : IsIdempotentElem e} {I : Ideal R}

/-- An element of the corner `eAe` lies in `I (eAe)` if and only if it lies in `I A`. -/
theorem Corner.mem_smul_top_iff {c : he.Corner} :
    c ∈ I • (⊤ : Submodule R he.Corner) ↔ c.val ∈ I • (⊤ : Submodule R A) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := Submodule.smul_top_le_comap_smul_top I (he.cornerValLinearMap (R := R)) h
    rwa [Submodule.mem_comap, he.cornerValLinearMap_apply] at this
  · have := Submodule.smul_top_le_comap_smul_top I (he.compressLinearMap (R := R)) h
    rwa [Submodule.mem_comap, he.compressLinearMap_apply, he.compress_val] at this

end IsIdempotentElem
