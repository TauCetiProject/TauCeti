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

For a tower of discrete coefficients with surjective transitions, the kernels of the
finite-level maps form a neighbourhood basis at zero in the positive-degree continuous
cohomology of the coefficient limit. Indeed, a class that vanishes at one level has a cocycle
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
  (continuousCochainsFunctor R G).map (limit.π X (op m))

private theorem exists_cochainProjection_eq_zero_subset (n : ℕ)
    {s : Set ((homogeneousCochains (limit X)).X n)} (hs : s ∈ 𝓝 0) :
    ∃ m : ℕ, {x | (cochainProjection X m).f n x = 0} ⊆ s := by
  let F := continuousCochainsFunctor R G ⋙ HomologicalComplex.eval _ _ n ⋙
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
  -- The topological cone leg is the underlying cochain projection.
  have he : c.π.app j x = c.π.app j (0 : (homogeneousCochains (limit X)).X n) :=
    hx.trans (_root_.map_zero ((cochainProjection X j.unop).f n).hom).symm
  exact Set.mem_preimage.mpr ((congrArg (· ∈ U) he).mpr (Set.mem_preimage.mp hz))

private theorem cochainProjection_surjective
    [∀ i, DiscreteTopology (X.obj i).V]
    (hX : ∀ i, Continuous fun p : G × (X.obj i).V ↦ (X.obj i).ρ p.1 p.2)
    (hπ : ∀ i : ℕ, Function.Surjective (X.map (homOfLE (Nat.le_succ i)).op).hom)
    (m n : ℕ) : Function.Surjective ((cochainProjection X m).f n).hom := by
  let T := (cochainTower X).term n
  have hT (i : ℕ) : Function.Surjective (T.transition i) := by
    rw [ModuleTower.transition_def]
    exact continuousCochainsFunctor_map_f_surjective_of_discrete _ (hπ i) (hX _) n
  intro x
  obtain ⟨y, hy⟩ := T.limπ_surjective hT m x
  obtain ⟨z, hz⟩ := ((HomologicalComplex.eval _ _ n).mapIso
    (cochainLimitIso X)).toLinearEquiv.surjective y
  refine ⟨z, ?_⟩
  have h := congrArg (fun f ↦ (f.f n).hom z) (cochainLimitIso_hom_comp_π X m)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp,
    ComplexTower.limComplexπ_f_hom] at h
  exact h.symm.trans (congrArg (T.limπ m) hz |>.trans hy)

/-- The kernels of the finite-level coefficient maps form a neighbourhood basis at zero
in positive-degree continuous cohomology of a surjective tower of discrete representations. -/
theorem hasBasis_nhds_zero_coeffMap_ker [CompactSpace G]
    [∀ i, DiscreteTopology (X.obj i).V]
    (hX : ∀ i, Continuous fun p : G × (X.obj i).V ↦ (X.obj i).ρ p.1 p.2)
    (hπ : ∀ i : ℕ, Function.Surjective (X.map (homOfLE (Nat.le_succ i)).op).hom)
    (n : ℕ) :
    (𝓝 (0 : continuousCohomology (n + 1) (limit X))).HasBasis (fun _ : ℕ ↦ True)
      (fun m ↦ {x | coeffMap (limit.π X (op m)) (n + 1) x = 0}) := by
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · let C := (homogeneousCochains (limit X)).sc (n + 1)
    have hs' : C.homologyπ.hom ⁻¹' s ∈ 𝓝 (0 : C.cycles) :=
      C.homologyπ.hom.continuous.continuousAt.preimage_mem_nhds
        (by simpa only [_root_.map_zero C.homologyπ.hom] using hs)
    rw [C.isInducing_iCycles.nhds_eq_comap, _root_.map_zero C.iCycles.hom, Filter.mem_comap] at hs'
    obtain ⟨U, hU, hsub⟩ := hs'
    obtain ⟨m, hm⟩ := exists_cochainProjection_eq_zero_subset X (n + 1) hU
    refine ⟨m, trivial, fun x hx ↦ ?_⟩
    let f := (HomologicalComplex.shortComplexFunctor _ _ (n + 1)).map (cochainProjection X m)
    have hf : Function.Surjective f.τ₁.hom := by
      dsimp only [f, HomologicalComplex.shortComplexFunctor,
        HomologicalComplex.shortComplexFunctor']
      have hprev (k : ℕ) (hk : k = n) : Function.Surjective ((cochainProjection X m).f k).hom :=
        hk ▸ cochainProjection_surjective X hX hπ m n
      exact hprev _ (CochainComplex.prev_nat_succ n)
    have hcoeff : ShortComplex.homologyMap f = coeffMap (limit.π X (op m)) (n + 1) := by
      rw [coeffMap_def]
      rfl
    have hx' : (ShortComplex.homologyMap f).hom x = 0 := by
      rw [hcoeff]
      exact hx
    obtain ⟨z, hz, hz₀⟩ := ShortComplex.exists_cycle_of_homologyMap_eq_zero f hf hx'
    have hmap : (cochainProjection X m).f (n + 1) (C.iCycles.hom z) = 0 := by
      have h := congrArg (fun g ↦ TopModuleCat.Hom.hom g z) (ShortComplex.cyclesMap_i f)
      exact h.symm.trans (by
        rw [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, hz₀, _root_.map_zero])
    rw [← hz]
    exact hsub (hm hmap)
  · rintro ⟨m, -, hm⟩
    have := discreteTopology_continuousCohomology (X.obj (op m)) (n + 1)
    let f := (coeffMap (limit.π X (op m)) (n + 1)).hom
    have hzero : ({0} : Set (continuousCohomology (n + 1) (X.obj (op m)))) ∈ 𝓝 (f 0) := by
      rw [_root_.map_zero f]
      exact (isOpen_discrete _).mem_nhds rfl
    exact Filter.mem_of_superset (f.continuous.continuousAt.preimage_mem_nhds hzero) hm

end TauCeti.ContinuousCohomology
