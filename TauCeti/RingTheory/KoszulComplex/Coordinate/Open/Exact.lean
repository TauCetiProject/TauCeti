/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Coordinate.Open.Basic
import TauCeti.Geometry.Manifold.Algebra.LocalSolution

/-!
# Exactness on arbitrary open sets

On a Lindelöf open subset of a normed space with smooth bumps, extend
a cycle to the ambient space using a bump equal to one near a given point.
Restricting an ambient primitive gives a local primitive of the original
cycle. Gluing gives exactness on the whole domain. In degree zero, if a
single cutoff for the common kernel is supplied, no gluing is needed.
-/

public section

open Filter Topology
open scoped ContDiff Manifold

namespace TauCeti.koszulComplex.Smooth

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  (L : ι → E →L[ℝ] ℝ) (U : TopologicalSpace.Opens E)

local notation "res" => ContMDiffMap.restrictAlgHom (I := 𝓘(ℝ, E)) (n := ∞) (A := ℝ) U
local notation "A" => C^∞⟮𝓘(ℝ, E), E; ℝ⟯
local notation "B" => C^∞⟮𝓘(ℝ, E), U; ℝ⟯

variable (v : ι → E) (hv : ∀ i, L i (v i) = 1)
  (hoff : ∀ i j, j ≠ i → L j (v i) = 0)

include hv hoff in
private theorem smul_mem_range_koszulDifferential [LinearOrder ι] (σ : A)
    (hσ : tsupport (⇑σ) ⊆ U) (n : ℕ) {x : ⋀[B]^(n + 1) (ι → B)}
    (hx : koszulDifferential (equationsOn L U) n x = 0) :
    res σ • x ∈ LinearMap.range (koszulDifferential (equationsOn L U) (n + 1)) := by
  refine smul_mem_range_of_transfer (Pi.basisFun B ι) (division L v hv hoff)
    (ContMDiffMap.cutoffExtendAddHom σ hσ) (res).toRingHom.toAddMonoidHom 0
    (equationsOn L U) ?_ ?_ ?_ n hx
  · intro i r
    rw [equationsOn_basis, equations_basis, ContMDiffMap.cutoffExtendAddHom_restrictAlgHom_mul]
  · intro i r
    rw [equations_basis, equationsOn_basis]
    exact map_mul res _ _
  · intro r
    rw [map_zero, sub_zero]
    exact ContMDiffMap.restrictAlgHom_cutoffExtendAddHom σ hσ r

include hv hoff in
private theorem mul_mem_range_equationsOn (σ : A) (hσ : tsupport (⇑σ) ⊆ U) (f : B)
    (hf : ∀ x : U, (∀ i, L i x = 0) → f x = 0) :
    res σ * f ∈ LinearMap.range (equationsOn L U) := by
  have h : ContMDiffMap.cutoffExtendAddHom σ hσ f ∈ LinearMap.range (equations L) := by
    rw [mem_range_iff L v hv hoff]
    intro x hx
    by_cases hu : x ∈ U
    · rw [ContMDiffMap.cutoffExtendAddHom_apply_val σ hσ f ⟨x, hu⟩, hf _ hx, mul_zero]
    · exact ContMDiffMap.cutoffExtendAddHom_apply_of_notMem _ _ _ hu
  obtain ⟨w, hw⟩ := h
  exact ⟨fun i ↦ res (w i), by
    rw [← restrictAlgHom_equations, hw, ContMDiffMap.restrictAlgHom_cutoffExtendAddHom]⟩

private theorem eq_zero_of_mem_range_equationsOn {f : B}
    (hf : f ∈ LinearMap.range (equationsOn L U)) (x : U) (hx : ∀ i, L i x = 0) : f x = 0 := by
  obtain ⟨w, rfl⟩ := hf
  rw [equationsOn_apply, ContMDiffMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i]

include hv hoff in
/-- Given a cutoff for the common kernel, the restricted equations generate
the ideal of smooth functions vanishing at the common zeros in the domain. -/
theorem mem_range_equationsOn_iff_of_cutoff (ρ : Cutoff L U) (f : B) :
    f ∈ LinearMap.range (equationsOn L U) ↔ ∀ x : U, (∀ i, L i x = 0) → f x = 0 := by
  refine ⟨eq_zero_of_mem_range_equationsOn L U, fun hf ↦ ?_⟩
  have h₁ := mul_mem_range_equationsOn L U v hv hoff ρ.val ρ.tsupport_subset f hf
  have h₂ : (1 - res ρ.val) * f ∈ LinearMap.range (equationsOn L U) := by
    rw [← ρ.equationsOn_correction v hv hoff, mul_comm, ← smul_eq_mul]
    exact Submodule.smul_mem _ f ⟨_, rfl⟩
  simpa only [← add_mul, add_sub_cancel, one_mul] using Submodule.add_mem _ h₁ h₂

variable [HasContDiffBump E]

private theorem exists_cutoff_eq_one_near (x : U) :
    ∃ σ : A, tsupport (⇑σ) ⊆ U ∧ ∀ᶠ y in 𝓝 x, res σ y = 1 := by
  obtain ⟨σ, hσ, hs⟩ :=
    ContMDiffMap.exists_eq_one_near_tsupport_subset (U.isOpen.mem_nhds x.property)
  refine ⟨σ, hs, ?_⟩
  filter_upwards [(continuous_subtypeVal.tendsto x).eventually hσ] with y hy
  rw [ContMDiffMap.restrictAlgHom_apply U σ, ContMDiffMap.restrict_apply]
  exact hy

variable [LindelofSpace U]

include hv hoff in
/-- The Koszul complex is exact in positive degrees on a Lindelöf open domain
in a space with smooth bumps. -/
theorem exactAt_succ_on (n : ℕ) :
    (koszulComplex (equationsOn L U)).ExactAt (n + 1) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  rw [exactAt_succ_iff]
  intro x
  constructor
  · intro hx
    refine ContMDiffMap.mem_range_of_locally_one_smul_mem_range
      ((Pi.basisFun B ι).exteriorPower (n + 1 + 1)) ((Pi.basisFun B ι).exteriorPower (n + 1))
      (koszulDifferential (equationsOn L U) (n + 1)) x ?_
    intro y
    obtain ⟨σ, hσ, he⟩ := exists_cutoff_eq_one_near U y
    exact ⟨res σ, he, smul_mem_range_koszulDifferential L U v hv hoff σ hσ n hx⟩
  · rintro ⟨y, rfl⟩
    exact koszulDifferential_koszulDifferential _ n y

include hv hoff in
/-- The ideal generated by the restrictions is exactly the ideal of functions
vanishing at all common zeros in the open set. -/
theorem mem_range_equationsOn_iff (f : B) :
    f ∈ LinearMap.range (equationsOn L U) ↔ ∀ x : U, (∀ i, L i x = 0) → f x = 0 := by
  refine ⟨eq_zero_of_mem_range_equationsOn L U, fun hf ↦ ?_⟩
  refine ContMDiffMap.mem_range_of_locally_one_smul_mem_range
    (Pi.basisFun B ι) (Module.Basis.singleton Unit B) (equationsOn L U) f ?_
  intro y
  obtain ⟨σ, hσ, he⟩ := exists_cutoff_eq_one_near U y
  exact ⟨res σ, he, mul_mem_range_equationsOn L U v hv hoff σ hσ f hf⟩

end TauCeti.koszulComplex.Smooth
