/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite generation of the summands of an internal direct sum

A module over a semiring that is the internal direct sum of a family of submodules projects onto
each of them. So if the module is finitely generated, then so is every summand.

## Main results

* `DirectSum.IsInternal.finite_submodule`: the summands of an internal direct sum decomposition of
  a finitely generated module are finitely generated.
-/

public section

namespace DirectSum.IsInternal

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  {N : ι → Submodule R M}

/-- **The summands of an internal direct sum decomposition of a finitely generated module are
finitely generated**, over every semiring and for every index type. -/
theorem finite_submodule [Module.Finite R M] (hN : DirectSum.IsInternal N) (i : ι) :
    Module.Finite R (N i) :=
  .of_surjective (DirectSum.component R ι (fun i ↦ N i) i ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap N) hN).symm.toLinearMap) fun x ↦
      ⟨x, hN.ofBijective_coeLinearMap_same x⟩

end DirectSum.IsInternal
