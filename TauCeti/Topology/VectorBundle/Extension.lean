/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.PartitionOfUnity
public import TauCeti.Topology.VectorBundle.Hom

import TauCeti.Topology.FiberBundle.Extension
import TauCeti.Topology.VectorBundle.Ball

/-!
# Extending sections and bundle maps from closed subsets

Let `E` be a vector bundle over a normal paracompact base `B` whose model fibre has the Tietze
extension property, for instance a finite-dimensional real or complex normed space. A section of
`E` which is continuous on a closed subset `s` of `B` agrees on `s` with a continuous section
defined on all of `B` (`TauCeti.exists_continuous_section_extension`). In each trivialization the
coordinates of the section are extended by the Tietze extension theorem, and these local
extensions are glued with a partition of unity subordinate to the trivializations.
If the fibre norm is continuous on the total space, the extension can preserve a uniform norm
bound on `s` (`TauCeti.exists_continuous_section_extension_norm_le`).

Applied to Mathlib's Hom bundle, this extends a fibrewise continuous linear map between finite-rank
real or complex vector bundles from a closed subset to the whole base. If the given map is
invertible at every point of `s`, the extension is invertible on an open neighbourhood of `s`
(`TauCeti.exists_continuous_clm_bundle_extension_isInvertible`), because invertibility is an open
condition along a continuous Hom-bundle section
(`Continuous.isOpen_setOf_clm_bundle_isInvertible`). This is the classical statement that an
isomorphism of vector bundles over a closed subset extends to an isomorphism over a neighbourhood,
which underlies clutching constructions and relative K-theory. If the fibre operator norm is
continuous, radial retraction preserves a given uniform norm bound on the extension
(`TauCeti.exists_continuous_clm_bundle_extension_isInvertible_norm_le`).

## References

* M. F. Atiyah, *K-theory*, §1.4, where the compact Hausdorff case is proved by the same
  extend-locally-and-glue argument.
-/

public section

open Bundle Set Function
open scoped Topology

namespace TauCeti

universe u w

section Section

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {B : Type u} [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TietzeExtension.{u, w} F]
  {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

include 𝕜 in
/-- **Tietze extension for sections of a vector bundle.** Over a normal paracompact base, a
section which is continuous on a closed set agrees there with a continuous global section,
provided the model fibre has the Tietze extension property. The scalar field `𝕜` of the
bundle is explicit: it does not occur in the statement. -/
theorem exists_continuous_section_extension {s : Set B} (hs : IsClosed s) {σ : ∀ x, E x}
    (hσ : ContinuousOn (fun x ↦ TotalSpace.mk' F x (σ x)) s) :
    ∃ τ : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (τ x)) ∧ ∀ x ∈ s, τ x = σ x := by
  classical
  let e : B → Trivialization F (π F E) := fun i ↦ trivializationAt F E i
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i ↦ (e i).baseSet) (fun i ↦ (e i).open_baseSet)
    fun x _ ↦ mem_iUnion.2 ⟨x, mem_baseSet_trivializationAt F E x⟩
  -- In the chart `e i`, extend the coordinates of `σ` from `s ∩ tsupport (ρ i)` to `B`.
  have hext (i : B) : ∃ g : C(B, F), ∀ x ∈ s ∩ tsupport (ρ i), g x = (e i ⟨x, σ x⟩).2 :=
    exists_continuousMap_eq_trivialization_of_continuousOn hs hσ (e i) (isClosed_tsupport _)
      (hρ i)
  choose g hg using hext
  -- Glue the local extensions with the partition of unity.
  let w : B → B → 𝕜 := fun i x ↦ algebraMap ℝ 𝕜 (ρ i x)
  let t : B → ∀ x, E x := fun i x ↦ w i x • (e i).symm x (g i x)
  have ht (x : B) : support (t · x) ⊆ ρ.finsupport x := fun i hi ↦
    (ρ.mem_finsupport x).2 fun h ↦ hi (by simp [t, w, h])
  refine ⟨fun x ↦ ∑ᶠ i, t i x, ?_, fun x hx ↦ ?_⟩
  · refine continuous_iff_continuousAt.2 fun x₀ ↦ (FiberBundle.continuousAt_section F x₀).2 ?_
    -- Near `x₀` only the charts in a finite set `I` contribute, and the coordinates of the
    -- glued section in the chart at `x₀` are a finite sum.
    obtain ⟨I, hI⟩ := ρ.exists_finset_nhds x₀
    let e₀ := trivializationAt F E x₀
    have hx₀ : x₀ ∈ e₀.baseSet := mem_baseSet_trivializationAt F E x₀
    have hcoord : (fun x ↦ ∑ i ∈ I, w i x • (e₀ ⟨x, (e i).symm x (g i x)⟩).2) =ᶠ[𝓝 x₀]
        fun x ↦ (e₀ ⟨x, ∑ᶠ i, t i x⟩).2 := by
      filter_upwards [hI, e₀.open_baseSet.mem_nhds hx₀] with x hx hxe
      rw [finsum_eq_sum_of_support_subset _ fun i hi ↦ hx.2 ((ρ.mem_finsupport x).1 (ht x hi)),
        ← e₀.continuousLinearMapAt_apply_of_mem (R := 𝕜) hxe, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, e₀.continuousLinearMapAt_apply_of_mem (R := 𝕜) hxe]
    refine ContinuousAt.congr (tendsto_finsetSum I fun i _ ↦ ?_) hcoord
    by_cases hi : x₀ ∈ tsupport (ρ i)
    · -- The chart `e i` is defined near `x₀`, where the local extension is continuous.
      have hsec : ContinuousAt (fun x ↦ TotalSpace.mk' F x ((e i).symm x (g i x))) x₀ :=
        ((e i).continuousOn_symm.continuousAt (prod_mem_nhds
          ((e i).open_baseSet.mem_nhds (hρ i hi)) Filter.univ_mem)).comp_of_eq
            (continuousAt_id.prodMk (g i).continuous.continuousAt) rfl
      have he₀ : ContinuousAt e₀ (TotalSpace.mk' F x₀ ((e i).symm x₀ (g i x₀))) :=
        e₀.continuousOn.continuousAt (e₀.open_source.mem_nhds (e₀.mem_source.2 hx₀))
      exact ((continuous_algebraMap ℝ 𝕜).comp (ρ i).continuous).continuousAt.smul
        (he₀.comp_of_eq hsec rfl).snd
    · -- Away from the support of `ρ i` the corresponding term vanishes.
      refine (continuousAt_const (y := (0 : F))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hi] with x hx
      simp [w, hx]
  · have hti (i : B) : t i x = w i x • σ x := by
      by_cases h : ρ i x = 0
      · simp [t, w, h]
      · have hxi : x ∈ s ∩ tsupport (ρ i) := ⟨hx, subset_tsupport _ h⟩
        simp only [t, hg i x hxi, (e i).symm_apply_apply_mk (hρ i hxi.2)]
    dsimp only
    rw [finsum_eq_sum_of_support_subset _ (ht x)]
    simp only [hti, ← Finset.sum_smul, w, ← map_sum, ρ.sum_finsupport (mem_univ x), map_one,
      one_smul]

end Section

section Hom

variable {𝕜 : Type*} [RCLike 𝕜]
  {B : Type u} [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  {E₁ E₂ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

/-- **Extending a bundle isomorphism from a closed subset.** Over a normal paracompact base, let
`ϕ` be a fibrewise continuous linear map between real or complex vector bundles of finite rank,
continuous as a Hom-bundle section on a closed set `s` and invertible at every point of `s`. Then
`ϕ` agrees on `s` with a continuous Hom-bundle section on the whole base which is invertible on an
open neighbourhood of `s`. -/
theorem exists_continuous_clm_bundle_extension_isInvertible {s : Set B} (hs : IsClosed s)
    {ϕ : ∀ x, E₁ x →L[𝕜] E₂ x}
    (hϕ : ContinuousOn (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (ϕ x)) s)
    (hinv : ∀ x ∈ s, (ϕ x).IsInvertible) :
    ∃ ψ : ∀ x, E₁ x →L[𝕜] E₂ x,
      Continuous (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (ψ x)) ∧
      (∀ x ∈ s, ψ x = ϕ x) ∧ ∃ U, IsOpen U ∧ s ⊆ U ∧ ∀ x ∈ U, (ψ x).IsInvertible := by
  have := FiniteDimensional.completeSpace 𝕜 F₁
  obtain ⟨ψ, hψ, hψϕ⟩ := exists_continuous_section_extension 𝕜 hs hϕ
  exact ⟨ψ, hψ, hψϕ, _, hψ.isOpen_setOf_clm_bundle_isInvertible,
    fun x hx ↦ by simpa [hψϕ x hx] using hinv x hx, fun _ hx ↦ hx⟩

end Hom

section BoundedSection

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {B : Type u} [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TietzeExtension.{u, w} F]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]

include 𝕜 in
/-- Over a normal paracompact base, a section continuous on a closed set `s` and bounded there
in norm by `R` extends to a continuous section with the same bound, provided the model fibre
has the Tietze extension property and the fibre norm is continuous on the total space. -/
theorem exists_continuous_section_extension_norm_le {s : Set B} (hs : IsClosed s)
    (hnorm : Continuous (fun z : TotalSpace F E ↦ ‖z.snd‖)) {σ : ∀ x, E x}
    (hσ : ContinuousOn (fun x ↦ TotalSpace.mk' F x (σ x)) s)
    {R : NNReal} (hR : ∀ x ∈ s, ‖σ x‖ ≤ (R : ℝ)) :
    ∃ τ : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (τ x)) ∧
      (∀ x ∈ s, τ x = σ x) ∧ ∀ x, ‖τ x‖ ≤ (R : ℝ) := by
  obtain ⟨τ, hτ, hagree⟩ := exists_continuous_section_extension 𝕜 hs hσ
  let : ∀ x, NormedSpace ℝ (E x) := fun x ↦ NormedSpace.restrictScalars ℝ 𝕜 (E x)
  have : ∀ x, IsScalarTower ℝ 𝕜 (E x) := fun x ↦ IsScalarTower.restrictScalars ℝ 𝕜 (E x)
  have hτnorm : Continuous fun x ↦ ‖τ x‖ := hnorm.comp hτ
  refine ⟨fun x ↦ radialRetraction (R : ℝ) (τ x),
    hτ.radialRetraction_totalSpace (𝕜 := 𝕜) (fun x _ ↦ hτnorm.continuousAt (x := x)) R, ?_, ?_⟩
  · intro x hx
    simpa only [hagree x hx] using radialRetraction_of_norm_le (hR x hx)
  · intro x
    exact (norm_radialRetraction R.coe_nonneg (τ x)).trans_le (min_le_right _ _)

end BoundedSection

section BoundedHom

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {B : Type u} [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [TietzeExtension.{u} (F₁ →L[𝕜] F₂)]
  {E₁ E₂ : B → Type*} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, NormedSpace 𝕜 (E₁ x)]
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, NormedSpace 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

/-- A Hom-bundle section `ϕ` that is continuous, invertible and of operator norm at most `R`
on a closed set `s` extends to a continuous section of operator norm at most `R` everywhere
that is invertible on an open neighbourhood of `s`, provided the model Hom space has the
Tietze extension property and the fibre operator norm is continuous on the total space. -/
theorem exists_continuous_clm_bundle_extension_isInvertible_norm_le {s : Set B} (hs : IsClosed s)
    (hnorm : Continuous (fun z : TotalSpace (F₁ →L[𝕜] F₂) (fun x ↦ E₁ x →L[𝕜] E₂ x) ↦ ‖z.snd‖))
    {ϕ : ∀ x, E₁ x →L[𝕜] E₂ x}
    (hϕ : ContinuousOn (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (ϕ x)) s)
    (hinv : ∀ x ∈ s, (ϕ x).IsInvertible) {R : NNReal} (hR : ∀ x ∈ s, ‖ϕ x‖ ≤ (R : ℝ)) :
    ∃ ψ : ∀ x, E₁ x →L[𝕜] E₂ x,
      Continuous (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (ψ x)) ∧
      (∀ x ∈ s, ψ x = ϕ x) ∧ (∀ x, ‖ψ x‖ ≤ (R : ℝ)) ∧
      ∃ U, IsOpen U ∧ s ⊆ U ∧ ∀ x ∈ U, (ψ x).IsInvertible := by
  obtain ⟨ψ, hψ, hagree, hψnorm⟩ := exists_continuous_section_extension_norm_le 𝕜 hs hnorm hϕ hR
  exact ⟨ψ, hψ, hagree, hψnorm, _, hψ.isOpen_setOf_clm_bundle_isInvertible,
    fun x hx ↦ by simpa only [mem_ofPred_eq, hagree x hx] using hinv x hx, fun _ hx ↦ hx⟩

end BoundedHom

end TauCeti
