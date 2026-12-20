/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Milnor
import Mathlib.Topology.Category.TopCat.Limits.Cofiltered
import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete

/-!
# The topology on continuous cohomology of an inverse limit

For a compact group and a tower of discrete coefficients with surjective transitions, the kernels
of the finite-level maps form a neighbourhood basis at zero in continuous cohomology of the
coefficient limit. Indeed, a class that vanishes at one level has a cocycle
representative vanishing at that level: lift a cochain witnessing that its reduction is a
coboundary, and subtract the differential of the lift.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopRep Topology TopologicalSpace Filter

namespace TauCeti.ContinuousCohomology

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (X : ℕᵒᵖ ⥤ TopRep.{v} R G)

private abbrev cochainProjection (m : ℕ) :
    homogeneousCochains (limit X) ⟶ homogeneousCochains (X.obj (op m)) :=
  (ContinuousCohomology.homogeneousCochainsFunctor R G).map (limit.π X (op m))

private theorem exists_cochainProjection_eq_zero_subset (n : ℕ)
    {s : Set ((homogeneousCochains (limit X)).X n)} (hs : s ∈ 𝓝 0) :
    ∃ m : ℕ, {x | (cochainProjection X m).f n x = 0} ⊆ s := by
  let F := ContinuousCohomology.homogeneousCochainsFunctor R G ⋙ HomologicalComplex.eval _ _ n ⋙
    forget₂ (TopModuleCat R) TopCat
  let c := F.mapCone (limit.cone X)
  have hc : IsLimit c := isLimitOfPreserves F (limit.isLimit X)
  have hb := TopCat.isTopologicalBasis_cofiltered_limit (X ⋙ F) c hc
    (fun j ↦ {U : Set ((X ⋙ F).obj j) | IsOpen U})
    (fun _ ↦ isTopologicalBasis_opens) (fun _ ↦ Set.mem_ofPred_eq.mpr isOpen_univ)
    (fun _ _ _ hU hV ↦ Set.mem_ofPred_eq.mpr
      ((Set.mem_ofPred_eq.mp hU).inter (Set.mem_ofPred_eq.mp hV)))
    (fun _ _ f _ hU ↦ Set.mem_ofPred_eq.mpr
      ((Set.mem_ofPred_eq.mp hU).preimage ((X ⋙ F).map f).hom.continuous))
  obtain ⟨_, ⟨⟨j, U, _, rfl⟩, hz⟩, hsub⟩ := hb.nhds_hasBasis.mem_iff.mp hs
  refine ⟨j.unop, fun x hx ↦ hsub ?_⟩
  have hleg (y : (homogeneousCochains (limit X)).X n) :
      c.π.app j y = (cochainProjection X j.unop).f n y := rfl
  have he : c.π.app j x = c.π.app j (0 : (homogeneousCochains (limit X)).X n) := by
    rw [hleg, hleg]
    exact hx.trans (_root_.map_zero ((cochainProjection X j.unop).f n).hom).symm
  exact Set.mem_preimage.mpr ((congrArg (· ∈ U) he).mpr (Set.mem_preimage.mp hz))

/-- For a compact group and a tower of discrete representations, the kernels of the
coefficient projections form a neighbourhood basis at zero on homogeneous cochains. -/
theorem hasBasis_nhds_zero_homogeneousCochainsFunctor_map_limitπ_f_ker [CompactSpace G]
    [∀ i, DiscreteTopology (X.obj i).V] (n : ℕ) :
    (𝓝 (0 : (homogeneousCochains (limit X)).X n)).HasBasis (fun _ : ℕ ↦ True)
      (fun m ↦
          {x | ((ContinuousCohomology.homogeneousCochainsFunctor R G).map (limit.π X (op m))).f n
              x = 0}) := by
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · obtain ⟨m, hm⟩ := exists_cochainProjection_eq_zero_subset X n hs
    exact ⟨m, trivial, hm⟩
  · rintro ⟨m, -, hm⟩
    let f := ((cochainProjection X m).f n).hom
    have hzero : ({0} : Set ((homogeneousCochains (X.obj (op m))).X n)) ∈ 𝓝 (f 0) := by
      rw [_root_.map_zero f]
      exact (isOpen_discrete _).mem_nhds rfl
    exact Filter.mem_of_superset (f.continuous.continuousAt.preimage_mem_nhds hzero) hm

/-- The kernels of the finite-level coefficient maps form a neighbourhood basis at zero
in continuous cohomology of a compact group with coefficients in the limit of a surjective tower
of discrete representations. -/
theorem hasBasis_nhds_zero_coeffMap_ker [CompactSpace G]
    [∀ i, DiscreteTopology (X.obj i).V]
    (hX : ∀ i, Continuous fun p : G × (X.obj i).V ↦ (X.obj i).ρ p.1 p.2)
    (hπ : ∀ i : ℕ, Function.Surjective (X.map (homOfLE (Nat.le_succ i)).op).hom)
    (n : ℕ) :
    (𝓝 (0 : continuousCohomology n (limit X))).HasBasis (fun _ : ℕ ↦ True)
      (fun m ↦ {x | (continuousCohomologyFunctor _ _ n).map (limit.π X (op m)) x = 0}) := by
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · let C := (homogeneousCochains (limit X)).sc n
    have hs' : C.homologyπ.hom ⁻¹' s ∈ 𝓝 (0 : C.cycles) :=
      C.homologyπ.hom.continuous.continuousAt.preimage_mem_nhds
        (by simpa only [_root_.map_zero C.homologyπ.hom] using hs)
    rw [C.isInducing_iCycles.nhds_eq_comap, _root_.map_zero C.iCycles.hom, Filter.mem_comap] at hs'
    obtain ⟨U, hU, hsub⟩ := hs'
    obtain ⟨m, -, hm⟩ :=
      (hasBasis_nhds_zero_homogeneousCochainsFunctor_map_limitπ_f_ker X n).mem_iff.mp hU
    refine ⟨m, trivial, fun x hx ↦ ?_⟩
    let f := (HomologicalComplex.shortComplexFunctor _ _ n).map (cochainProjection X m)
    have hf : Function.Surjective f.τ₁.hom := by
      dsimp only [f, HomologicalComplex.shortComplexFunctor,
        HomologicalComplex.shortComplexFunctor']
      exact homogeneousCochainsFunctor_map_limitπ_f_surjective X hX hπ m _
    -- By definition, `(continuousCohomologyFunctor R G n).map g` is the homology map
    -- `ShortComplex.homologyMap` of `(shortComplexFunctor _ _ n).map` applied to the cochain map
    -- of `g`: the functor is a composite with `homologyFunctor`, and
    -- `HomologicalComplex.homologyMap` unfolds to `ShortComplex.homologyMap`.
    have hx' : (ShortComplex.homologyMap f).hom x = 0 := hx
    obtain ⟨z, hz, hz₀⟩ := ShortComplex.exists_cycle_of_homologyMap_eq_zero f hf hx'
    have hmiddle : f.τ₂ = (cochainProjection X m).f n := rfl
    have hmap : (cochainProjection X m).f n (C.iCycles.hom z) = 0 := by
      rw [← hmiddle]
      have h := congrArg (fun g ↦ TopModuleCat.Hom.hom g z) (ShortComplex.cyclesMap_i f)
      exact h.symm.trans (by
        rw [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, hz₀, _root_.map_zero])
    rw [← hz]
    exact hsub (hm hmap)
  · rintro ⟨m, -, hm⟩
    have := discreteTopology_continuousCohomology (X.obj (op m)) n
    let f : continuousCohomology n (limit X) →L[R] continuousCohomology n (X.obj (op m)) :=
      ((continuousCohomologyFunctor R G n).map (limit.π X (op m))).hom
    have hzero : ({0} : Set (continuousCohomology n (X.obj (op m)))) ∈ 𝓝 (f 0) := by
      rw [_root_.map_zero f]
      exact (isOpen_discrete _).mem_nhds rfl
    exact Filter.mem_of_superset (f.continuous.continuousAt.preimage_mem_nhds hzero) hm

end TauCeti.ContinuousCohomology
