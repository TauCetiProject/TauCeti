/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Conjugate
public import TauCeti.Topology.VectorBundle.Conjugate
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Continuous Hermitian data on conjugate bundles

The conjugate bundle has the original fibre norms and total space topology. Its conjugate
Hermitian inner products therefore give a continuous fibre metric whenever the original does.
-/

public section

open Bundle

namespace TauCeti.ConjugateBundle

variable {B F : Type*} {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- Conjugation preserves continuity of the native fibre norm. -/
instance instContinuousFiberNormConjugate [ContinuousFiberNorm F E] :
    ContinuousFiberNorm (Conjugate F) (ConjugateBundle E) :=
  by
    have h := (ContinuousFiberNorm.continuous_norm (F := F) (E := E)).comp
      (toConjHomeomorph F E).symm.continuous
    refine ⟨h.congr fun p ↦ ?_⟩
    dsimp only [Function.comp_def]
    rw [toConjHomeomorph_symm_apply]
    exact Conjugate.norm_ofConj p.snd

end TauCeti.ConjugateBundle
