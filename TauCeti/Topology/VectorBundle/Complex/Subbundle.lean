/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Structure
public import TauCeti.Topology.VectorBundle.Subbundle
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Complex structures on invariant subbundles

Let `J` be a continuous complex structure on a real vector bundle `E`
(`TauCeti.Bundle.ContinuousComplexStructure`), and let `V` be a family of subspaces of the fibres
of `E` with continuous local frames near every point (`TauCeti.HasLocalSubbundleFrames`), so that
`V`, with the topology of a subspace of the total space of `E`, is a topological vector bundle. If
`J` maps every `V x` into itself, its restrictions to the `V x` form a continuous complex structure
on `V` (`TauCeti.HasLocalSubbundleFrames.subbundleComplexStructure`): on the total space of `V`,
a subspace of that of `E`, the restricted map of total spaces is the restriction of that of `J`.
Through its complex orientation (`TauCeti.Bundle.ContinuousComplexStructure.orientation`) such a
subbundle is oriented, which is how the negative normal bundles of Morse–Bott functions with
`J`-invariant Hessians are oriented.

The counterpart for smooth local frames, with a smooth complex structure, is
`TauCeti.HasLocalContMDiffSubbundleFrames.subbundleComplexStructure`.

## Main definitions

* `TauCeti.HasLocalSubbundleFrames.subbundleComplexStructure`: the complex structure of an
  invariant subbundle.

## Main results

* `TauCeti.HasLocalSubbundleFrames.subbundleComplexStructure_coe_apply`: it acts by `J` on the
  underlying vectors.
-/

public section

noncomputable section

open Bundle

namespace TauCeti.HasLocalSubbundleFrames

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)] [VectorBundle ℝ F E]
  {ι : Type*} [Fintype ι] {V : Π x, Submodule ℝ (E x)}
  (hV : HasLocalSubbundleFrames F ι V) (J : TauCeti.Bundle.ContinuousComplexStructure F E)
  (hInv : ∀ x v, v ∈ V x → J x v ∈ V x)

/-- **The complex structure of an invariant subbundle.** If a continuous complex structure `J` on
`E` maps every fibre of a subbundle `V` with continuous local frames into itself, its restrictions
to the fibres of `V` form a continuous complex structure on `V`. -/
def subbundleComplexStructure :
    letI := subbundleTopology F (F' := ι → ℝ) V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    TauCeti.Bundle.ContinuousComplexStructure (ι → ℝ) (fun x ↦ V x) :=
  letI := subbundleTopology F (F' := ι → ℝ) V
  letI := hV.fiberBundle
  letI := hV.vectorBundle
  .ofContinuous (fun x ↦ (J x).restrict (hInv x))
    ((isEmbedding_totalSpace_subbundle F (ι → ℝ) V).continuous_iff.2 <|
      ((continuous_hom_bundle_iff (fun x ↦ J x)).1 J.continuous).comp
        (isEmbedding_totalSpace_subbundle F (ι → ℝ) V).continuous)
    fun x v ↦ Subtype.ext (J.apply_apply x v)

/-- The complex structure of an invariant subbundle acts by `J` on the underlying vectors. -/
@[simp]
theorem subbundleComplexStructure_coe_apply (x : B) (v : V x) :
    letI := subbundleTopology F (F' := ι → ℝ) V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    (hV.subbundleComplexStructure J hInv x v : E x) = J x v := by
  simp only [subbundleComplexStructure,
    TauCeti.Bundle.ContinuousComplexStructure.ofContinuous_apply]
  exact ContinuousLinearMap.coe_restrict_apply (hInv x) v

end TauCeti.HasLocalSubbundleFrames
