/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Topology.VectorBundle.Coordinates.Apply
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Convergence of vectors in the total space of a vector bundle

Let `x i → x₀` be converging points of the base of a vector bundle `E`, along an arbitrary filter.
This file records how convergence of vectors `ξ i ∈ E (x i)` in the total space interacts with the
fibrewise linear structure, in the form in which the vectors are not the values of a section:

* `Bundle.tendsto_base_of_tendsto_mk`: the base points of converging vectors converge, in any fibre
  bundle;
* `Bundle.tendsto_mk_add`, `Bundle.tendsto_mk_sub`, `Bundle.tendsto_mk_const_smul`: sums,
  differences and constant multiples of converging vectors converge;
* `Bundle.tendsto_mk_clm_apply`: linear maps between the fibres of two bundles, converging in the
  Hom bundle, applied to converging vectors, converge;
* `Bundle.tendsto_continuousLinearMapAt_comp`: linear maps `Φ i : G → E (x i)` from a
  finite-dimensional space which converge pointwise in the total space converge in operator norm
  when read in the preferred trivialization at `x₀`;
* `Bundle.tendsto_mk_apply`: linear maps `Φ i : G → E (x i)` from a finite-dimensional space which
  converge pointwise in the total space, applied to converging vectors of `G`, converge;
* `Bundle.eventually_isInvertible_of_tendsto_mk_apply`: linear maps `Φ i : G → E (x i)` from a
  finite-dimensional space which converge pointwise to an isomorphism are eventually isomorphisms;
* `Bundle.tendsto_of_tendsto_mk_apply`: coordinates in converging frames converge. If linear maps
  `Φ i : G → E (x i)` from a finite-dimensional space converge pointwise to an isomorphism
  `Φ₀ : G ≃ E x₀`, and `Φ i (c i)` converges to `Φ₀ c₀`, then `c i → c₀`.

The continuity versions for sections, `ContinuousAt.clm_bundle_apply` and
`ContinuousAt.add_section`, are about maps from a topological space; the versions here allow limits
along filters which are not neighbourhood filters, such as the ends of a noncompact surface.
-/

public section

open Filter
open scoped Topology

namespace Bundle

/-- **Base points of converging vectors converge.** Vectors `w i ∈ E (x i)` which converge in the
total space of a fibre bundle `E` to a vector over `x₀` have base points `x i` converging to `x₀`.
-/
theorem tendsto_base_of_tendsto_mk {B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] {ι : Type*} {l : Filter ι} {x : ι → B} {x₀ : B} {w : ∀ i, E (x i)} {w₀ : E x₀}
    (h : Tendsto (fun i ↦ TotalSpace.mk' F (x i) (w i)) l (𝓝 (TotalSpace.mk' F x₀ w₀))) :
    Tendsto x l (𝓝 x₀) :=
  ((FiberBundle.continuous_proj F E).tendsto _).comp h

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  {ι : Type*} {l : Filter ι} {x : ι → B} {x₀ : B}

section Algebra

variable {ξ η : ∀ i, E (x i)} {ξ₀ η₀ : E x₀}

variable (𝕜) in
include 𝕜 in
/-- The sums of converging vectors over the same points converge in the total space. -/
theorem tendsto_mk_add (hξ : Tendsto (fun i ↦ TotalSpace.mk' F (x i) (ξ i)) l
      (𝓝 (TotalSpace.mk' F x₀ ξ₀)))
    (hη : Tendsto (fun i ↦ TotalSpace.mk' F (x i) (η i)) l (𝓝 (TotalSpace.mk' F x₀ η₀))) :
    Tendsto (fun i ↦ TotalSpace.mk' F (x i) (ξ i + η i)) l
      (𝓝 (TotalSpace.mk' F x₀ (ξ₀ + η₀))) := by
  have h₀ := FiberBundle.mem_baseSet_trivializationAt F E x₀
  rw [(trivializationAt F E x₀).tendsto_mk_nhds_mk_iff 𝕜 h₀] at hξ hη ⊢
  simpa only [map_add] using And.intro hξ.1 (hξ.2.add hη.2)

variable (𝕜) in
include 𝕜 in
/-- The differences of converging vectors over the same points converge in the total space. -/
theorem tendsto_mk_sub (hξ : Tendsto (fun i ↦ TotalSpace.mk' F (x i) (ξ i)) l
      (𝓝 (TotalSpace.mk' F x₀ ξ₀)))
    (hη : Tendsto (fun i ↦ TotalSpace.mk' F (x i) (η i)) l (𝓝 (TotalSpace.mk' F x₀ η₀))) :
    Tendsto (fun i ↦ TotalSpace.mk' F (x i) (ξ i - η i)) l
      (𝓝 (TotalSpace.mk' F x₀ (ξ₀ - η₀))) := by
  have h₀ := FiberBundle.mem_baseSet_trivializationAt F E x₀
  rw [(trivializationAt F E x₀).tendsto_mk_nhds_mk_iff 𝕜 h₀] at hξ hη ⊢
  simpa only [map_sub] using And.intro hξ.1 (hξ.2.sub hη.2)

/-- The multiples of converging vectors by a constant converge in the total space. -/
theorem tendsto_mk_const_smul (c : 𝕜) (hξ : Tendsto (fun i ↦ TotalSpace.mk' F (x i) (ξ i)) l
      (𝓝 (TotalSpace.mk' F x₀ ξ₀))) :
    Tendsto (fun i ↦ TotalSpace.mk' F (x i) (c • ξ i)) l (𝓝 (TotalSpace.mk' F x₀ (c • ξ₀))) := by
  have h₀ := FiberBundle.mem_baseSet_trivializationAt F E x₀
  rw [(trivializationAt F E x₀).tendsto_mk_nhds_mk_iff 𝕜 h₀] at hξ ⊢
  simpa only [map_smul] using And.intro hξ.1 (hξ.2.const_smul c)

end Algebra

section Hom

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {E' : B → Type*}
  [TopologicalSpace (TotalSpace F' E')] [∀ x, AddCommGroup (E' x)] [∀ x, Module 𝕜 (E' x)]
  [∀ x, TopologicalSpace (E' x)] [∀ x, IsTopologicalAddGroup (E' x)]
  [∀ x, ContinuousSMul 𝕜 (E' x)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']

/-- Linear maps `A i : E (x i) → E' (x i)` converging in the Hom bundle, applied to vectors
converging in the total space of `E`, converge in the total space of `E'`. -/
theorem tendsto_mk_clm_apply {A : ∀ i, E (x i) →L[𝕜] E' (x i)} {A₀ : E x₀ →L[𝕜] E' x₀}
    {ξ : ∀ i, E (x i)} {ξ₀ : E x₀}
    (hA : Tendsto (fun i ↦ TotalSpace.mk' (F →L[𝕜] F') (E := fun y ↦ E y →L[𝕜] E' y) (x i) (A i)) l
      (𝓝 (TotalSpace.mk' (F →L[𝕜] F') (E := fun y ↦ E y →L[𝕜] E' y) x₀ A₀)))
    (hξ : Tendsto (fun i ↦ TotalSpace.mk' F (x i) (ξ i)) l (𝓝 (TotalSpace.mk' F x₀ ξ₀))) :
    Tendsto (fun i ↦ TotalSpace.mk' F' (x i) (A i (ξ i))) l
      (𝓝 (TotalSpace.mk' F' x₀ (A₀ ξ₀))) := by
  have h₀ := FiberBundle.mem_baseSet_trivializationAt F E x₀
  rw [(trivializationAt F E x₀).tendsto_mk_nhds_mk_iff 𝕜 h₀] at hξ
  have hA' := ((Trivialization.tendsto_nhds_iff _ (FiberBundle.mem_trivializationAt_proj_source
    (F := F →L[𝕜] F') (E := fun y ↦ E y →L[𝕜] E' y))).1 hA).2
  simp only [hom_trivializationAt_apply] at hA'
  rw [(trivializationAt F' E' x₀).tendsto_mk_nhds_mk_iff 𝕜
    (FiberBundle.mem_baseSet_trivializationAt F' E' x₀),
    ← ContinuousLinearMap.inCoordinates_apply_continuousLinearMapAt h₀]
  refine ⟨hξ.1, ((isBoundedBilinearMap_apply.continuous.tendsto _).comp
    (hA'.prodMk_nhds hξ.2)).congr' ?_⟩
  filter_upwards [hξ.1 ((trivializationAt F E x₀).open_baseSet.mem_nhds h₀)] with i hi
  exact ContinuousLinearMap.inCoordinates_apply_continuousLinearMapAt hi (A i) (ξ i)

end Hom

section Frame

variable [CompleteSpace 𝕜] {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [FiniteDimensional 𝕜 G]

omit [CompleteSpace 𝕜] in
/-- The coordinate reading, in the preferred trivialization at the limit point, of linear maps
`Φ i : G → E (x i)` converging pointwise in the total space converges in operator norm. -/
theorem tendsto_continuousLinearMapAt_comp {Φ : ∀ i, G →L[𝕜] E (x i)} {Φ₀ : G →L[𝕜] E x₀}
    (hΦ : ∀ v, Tendsto (fun i ↦ TotalSpace.mk' F (x i) (Φ i v)) l
      (𝓝 (TotalSpace.mk' F x₀ (Φ₀ v)))) :
    Tendsto (fun i ↦ ((trivializationAt F E x₀).continuousLinearMapAt 𝕜 (x i)).comp (Φ i)) l
      (𝓝 (((trivializationAt F E x₀).continuousLinearMapAt 𝕜 x₀).comp Φ₀)) :=
  ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional.1 fun v ↦
    (((trivializationAt F E x₀).tendsto_mk_nhds_mk_iff 𝕜
      (FiberBundle.mem_baseSet_trivializationAt F E x₀)).1 (hΦ v)).2

omit [CompleteSpace 𝕜] in
/-- **Converging frames applied to converging vectors converge.** If linear maps
`Φ i : G → E (x i)` from a finite-dimensional space converge pointwise, in the total space, to
`Φ₀ : G → E x₀`, and vectors `c i` of `G` converge to `c₀`, then `Φ i (c i)` converges to `Φ₀ c₀` in
the total space. -/
theorem tendsto_mk_apply {Φ : ∀ i, G →L[𝕜] E (x i)} {Φ₀ : G →L[𝕜] E x₀}
    (hΦ : ∀ v, Tendsto (fun i ↦ TotalSpace.mk' F (x i) (Φ i v)) l
      (𝓝 (TotalSpace.mk' F x₀ (Φ₀ v))))
    {c : ι → G} {c₀ : G} (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun i ↦ TotalSpace.mk' F (x i) (Φ i (c i))) l (𝓝 (TotalSpace.mk' F x₀ (Φ₀ c₀))) := by
  have h₀ := FiberBundle.mem_baseSet_trivializationAt F E x₀
  exact ((trivializationAt F E x₀).tendsto_mk_nhds_mk_iff 𝕜 h₀).2
    ⟨(((trivializationAt F E x₀).tendsto_mk_nhds_mk_iff 𝕜 h₀).1 (hΦ 0)).1,
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        ((tendsto_continuousLinearMapAt_comp hΦ).prodMk_nhds hc)⟩

/-- **Invertibility is an open condition along converging frames.** If linear maps
`Φ i : G → E (x i)` from a finite-dimensional space converge pointwise, in the total space, to an
invertible map `Φ₀ : G → E x₀`, then they are eventually invertible. -/
theorem eventually_isInvertible_of_tendsto_mk_apply {Φ : ∀ i, G →L[𝕜] E (x i)}
    {Φ₀ : G →L[𝕜] E x₀} (hΦ₀ : Φ₀.IsInvertible)
    (hΦ : ∀ v, Tendsto (fun i ↦ TotalSpace.mk' F (x i) (Φ i v)) l
      (𝓝 (TotalSpace.mk' F x₀ (Φ₀ v)))) :
    ∀ᶠ i in l, (Φ i).IsInvertible := by
  have h₀ := FiberBundle.mem_baseSet_trivializationAt F E x₀
  have : CompleteSpace G := FiniteDimensional.completeSpace 𝕜 G
  have hx := (((trivializationAt F E x₀).tendsto_mk_nhds_mk_iff 𝕜 h₀).1 (hΦ 0)).1
  filter_upwards [hx ((trivializationAt F E x₀).open_baseSet.mem_nhds h₀),
    (tendsto_continuousLinearMapAt_comp hΦ).eventually
      (((trivializationAt F E x₀).isInvertible_continuousLinearMapAt_comp_iff h₀).2
        hΦ₀).eventually_nhds] with i hi hinv
  exact ((trivializationAt F E x₀).isInvertible_continuousLinearMapAt_comp_iff hi).1 hinv

/-- **Coordinates in converging frames converge.** Let linear maps `Φ i : G → E (x i)` from a
finite-dimensional space converge pointwise, in the total space, to an invertible map
`Φ₀ : G → E x₀`. If the vectors `Φ i (c i)` converge to `Φ₀ c₀`, then `c i → c₀`. -/
theorem tendsto_of_tendsto_mk_apply {Φ : ∀ i, G →L[𝕜] E (x i)} {Φ₀ : G →L[𝕜] E x₀}
    (hΦ₀ : Φ₀.IsInvertible)
    (hΦ : ∀ v, Tendsto (fun i ↦ TotalSpace.mk' F (x i) (Φ i v)) l
      (𝓝 (TotalSpace.mk' F x₀ (Φ₀ v))))
    {c : ι → G} {c₀ : G} (hc : Tendsto (fun i ↦ TotalSpace.mk' F (x i) (Φ i (c i))) l
      (𝓝 (TotalSpace.mk' F x₀ (Φ₀ c₀)))) :
    Tendsto c l (𝓝 c₀) := by
  have h₀ := FiberBundle.mem_baseSet_trivializationAt F E x₀
  have : CompleteSpace G := FiniteDimensional.completeSpace 𝕜 G
  -- The coordinate readings `A i` of the frames converge in operator norm to an invertible map.
  have hA := tendsto_continuousLinearMapAt_comp hΦ
  have hA₀ := ((trivializationAt F E x₀).isInvertible_continuousLinearMapAt_comp_iff h₀).2 hΦ₀
  have hinv := (hA₀.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp hA
  have h := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
    (hinv.prodMk_nhds (((trivializationAt F E x₀).tendsto_mk_nhds_mk_iff 𝕜 h₀).1 hc).2)
  have h' := hA₀.inverse_apply_self c₀
  rw [ContinuousLinearMap.comp_apply] at h'
  simp only [h'] at h
  exact h.congr' ((hA.eventually hA₀.eventually_nhds).mono fun i hi ↦ hi.inverse_apply_self (c i))

end Frame

end Bundle
