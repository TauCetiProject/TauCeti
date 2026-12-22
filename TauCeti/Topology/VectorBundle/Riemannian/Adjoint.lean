/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Topology.VectorBundle.BundleMap
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Adjoints of bundle maps out of a trivial bundle

Let `A y : V →L[𝕜] E y` be a bundle map from the trivial bundle `M × V`, whose fibre `V` is a
finite-dimensional inner product space, to a vector bundle `E` whose fibres are inner product
spaces with a continuous norm (`TauCeti.ContinuousFiberNorm`). The fibrewise adjoints
`(A y)† : E y →L[𝕜] V` form a bundle map from `E` back to `M × V`, and this file shows that it is
continuous in charts when `A` is. In an orthonormal basis of `V`, its coordinates are inner
products of continuous sections of `E`, which are continuous since the fibre norm is
(`ContinuousOn.inner_bundle_of_continuousFiberNorm`).

## Main results

* `TauCeti.IsContinuousBundleMap.adjoint`: the adjoint of a bundle map out of a trivial bundle with
  finite-dimensional inner product fibre is continuous in charts.
-/

public section

open Bundle Set
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 M F V : Type*} [RCLike 𝕜] [TopologicalSpace M] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [∀ x, CompleteSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

/-- **The adjoint of a bundle map out of a trivial bundle.** Let `A y : V →L[𝕜] E y` be a bundle map
from the trivial bundle `M × V`, whose fibre `V` is a finite-dimensional inner product space, to a
vector bundle `E` whose fibres are inner product spaces with a continuous norm. If `A` is continuous
in charts, so are the fibrewise adjoints `(A y)† : E y →L[𝕜] V`, a bundle map from `E` to `M × V`.
-/
theorem IsContinuousBundleMap.adjoint [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 V]
    {A : ∀ y, V →L[𝕜] E y} (hA : IsContinuousBundleMap 𝕜 V F id (E := Trivial M V) A) :
    IsContinuousBundleMap 𝕜 F V id (E' := Trivial M V)
      fun y ↦ ContinuousLinearMap.adjoint (A y) := by
  -- In the chart `e` of `E` and the chart of the trivial bundle, the chart expression applied to
  -- `u` is `y ↦ (A y)† (e.symm y u)`. In an orthonormal basis `b` of `V` its coordinates are the
  -- inner products `⟪A y (b i), e.symm y u⟫` of two families of vectors continuous into the total
  -- space of `E`, which are continuous since the fibre norm is.
  refine isContinuousBundleMap_iff.2 fun e _ e' _ u ↦ ?_
  obtain rfl := Trivial.eq_trivialization M V e'
  simp only [Trivial.trivialization_baseSet, preimage_id_eq, id_eq, inter_univ,
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  have hu : ContinuousOn (fun y ↦ TotalSpace.mk' F y (e.symmL 𝕜 y u)) e.baseSet :=
    (e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy ↦ ⟨hy, mem_univ u⟩).congr fun y hy ↦ by
        simp only [Function.comp_apply, id_eq, e.symmL_apply (R := 𝕜) hy]
  let b := stdOrthonormalBasis 𝕜 V
  have hb (i : Fin (Module.finrank 𝕜 V)) :
      Continuous fun y ↦ TotalSpace.mk' F y (A y (b i)) :=
    hA.continuous_section continuous_id
      (Trivial.continuous_section_iff.2 (continuous_const (y := b i)))
  refine (continuousOn_finsetSum Finset.univ fun i _ ↦
    (ContinuousOn.inner_bundle_of_continuousFiberNorm (𝕜 := 𝕜) (b := id)
      (hb i).continuousOn hu).smul (continuousOn_const (c := b i))).congr
    fun y _ ↦ ?_
  conv_lhs => rw [← b.sum_repr' (ContinuousLinearMap.adjoint (A y) (e.symmL 𝕜 y u))]
  simp only [ContinuousLinearMap.adjoint_inner_right, Pi.smul_apply']

end TauCeti
