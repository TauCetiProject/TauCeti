/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Decomposition
public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Criterion

/-!
# Finite projective standard kernels for adapted orders

Adaptedness restricts the possible labels of the indecomposable projective
summands of a finite projective standard kernel to strictly higher strata.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}

variable [Preorder I] {D : LabelledCovers.{u, v} R I}

/-- Under adaptedness, every finite projective standard kernel is a sum of covers
from strictly higher strata. -/
theorem IsAdapted.exists_iso_biproduct_standardKernel (h : IsAdapted D) (i : I)
    [Module.Finite R (standardKernel D.P i)]
    [Projective (ModuleCat.of R (standardKernel D.P i))] :
    ∃ (n : ℕ) (j : Fin n → I), (∀ k, i < j k) ∧
      Nonempty (ModuleCat.of R (standardKernel D.P i) ≅ ⨁ fun k ↦ D.P (j k)) :=
  D.exists_iso_biproduct_of_projective _ (s := Set.Ioi i)
    ((higherKernelHeads_def D).mp h.higherKernelHeads i)

end TauCeti.StratifiedAlgebras
