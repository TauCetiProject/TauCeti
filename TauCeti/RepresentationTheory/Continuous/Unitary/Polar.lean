/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

/-!
# Isometric embeddings from dense-range unitary intertwiners

A bounded intertwiner with dense range between unitary representations gives an equivariant
linear isometric embedding in the reverse direction. The embedding is the polar isometry
of the adjoint intertwiner.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Proposition A.1.4.
-/

public section

namespace ContIntertwiningMap

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}

/-- A dense-range intertwiner between unitary group representations on Hilbert spaces over an
`RCLike` field yields an equivariant linear isometric embedding from the target into the source. -/
theorem exists_linearIsometry_intertwines_of_denseRange (T : ContIntertwiningMap π ρ)
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) (hT : DenseRange T.toContinuousLinearMap) :
    ∃ U : W →ₗᵢ[𝕜] V, ∀ g w, U (ρ g w) = π g (U w) := by
  let A := T.adjoint hπ hρ
  have hA : Function.Injective A.toContinuousLinearMap := by
    simpa only [A, toContinuousLinearMap_adjoint] using
      ContinuousLinearMap.adjoint_injective_iff_denseRange.mpr hT
  refine ⟨A.toContinuousLinearMap.polarIsometry hA, ?_⟩
  intro g w
  have h := ContinuousLinearMap.polarFactor_comp_eq_comp_polarFactor_of_mem_unitary
    (T := A.toContinuousLinearMap) (hρ.mem_unitary g) (hπ.mem_unitary g)
    (A.isIntertwining' g)
  simpa only [ContinuousLinearMap.coe_polarIsometry, ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun h w

end ContIntertwiningMap
