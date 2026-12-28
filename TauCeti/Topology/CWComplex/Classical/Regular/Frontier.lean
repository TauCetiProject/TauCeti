/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.CWComplex.Classical.ClosedCell
import TauCeti.Topology.CWComplex.Classical.OpenCells

/-!
# The frontier of a cell with injective attaching map

Let `c` be an `(n + 1)`-cell of a relative CW complex `(C, D)` in a Hausdorff space whose
characteristic map is injective on the boundary sphere. Then the frontier of `c` is an embedded
`n`-sphere, and its position relative to the other cells is very restricted:

* every open `n`-cell that meets the frontier of `c` is contained in it
  (`Topology.RelCWComplex.openCell_subset_cellFrontier_of_injOn`);
* apart from the base, the frontier of `c` is covered by the closed `n`-cells it contains
  (`Topology.RelCWComplex.cellFrontier_subset_base_union_iUnion_closedCell_of_injOn`).

In general the frontier of a cell can meet an open cell without containing it: the attaching map of
a `2`-cell may, for instance, run along a segment of an open `1`-cell and back. These two facts are
the inductive step in the proof that regular CW complexes are normal.

Both rest on invariance of domain. The frontier `S` lies in the `n`-skeleton, in which an open
`n`-cell `e` is open. So `S ∩ e` is the injective continuous image of an open subset of the
`n`-sphere, hence open in `e`; it is also closed in `e`, and `e` is connected. The part of `S`
outside the closed `n`-cells contained in `S` is open in `S` and lies in cells of dimension less
than `n` and the base, so by invariance of dimension it lies in the base.

## References

* A. T. Lundell, S. Weingram, *The Topology of CW Complexes*, Van Nostrand Reinhold (1969),
  Chapter III, Section 2.
-/

public section

open Metric Module Set

namespace Topology.RelCWComplex

variable {X : Type*} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

section Coordinates

variable {M : Type*} [TopologicalSpace M] {φ : M → X} {W : Set M} {m : ℕ}

/-- The points of an open set `W` which a continuous map `φ` of `W` into the `m`-skeleton sends into
an open `m`-cell form an open set. -/
private theorem isOpen_inter_preimage_openCell [T2Space X] (hW : IsOpen W) (hφ : ContinuousOn φ W)
    (hφW : MapsTo φ W (skeletonLT C ((m + 1 : ℕ) : ℕ∞))) (e : cell C m) :
    IsOpen (W ∩ φ ⁻¹' openCell m e) := by
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
    (TauCeti.isOpen_preimage_val_openCell m (Subset.refl _) e)
  convert hφ.isOpen_inter_preimage hW hO using 1
  ext y
  refine and_congr_right fun hy ↦ ?_
  exact (Set.ext_iff.1 hOe ⟨φ y, hφW hy⟩).symm

/-- Where `φ` takes values in an open cell, it stays continuous when read through the inverse of the
characteristic map. -/
private theorem continuousOn_symm_comp (hφ : ContinuousOn φ W) (e : cell C m) :
    ContinuousOn ((map m e).symm ∘ φ) (W ∩ φ ⁻¹' openCell m e) :=
  (continuousOn_symm m e).comp (hφ.mono inter_subset_left) fun _ hy ↦ by
    rw [TauCeti.target_map_eq_openCell]
    exact hy.2

omit [TopologicalSpace M] in
/-- Where an injective `φ` takes values in an open cell, it stays injective when read through the
inverse of the characteristic map. -/
private theorem injOn_symm_comp (hφ : InjOn φ W) (e : cell C m) :
    InjOn ((map m e).symm ∘ φ) (W ∩ φ ⁻¹' openCell m e) := fun y hy z hz h ↦
  hφ hy.1 hz.1 <| by
    rw [← TauCeti.map_map_symm m hy.2, ← TauCeti.map_map_symm m hz.2]
    exact congrArg (map m e) h

end Coordinates

/-- The boundary sphere of an `(n + 1)`-cell with injective attaching map, parametrized by the
Euclidean unit sphere. -/
private theorem exists_sphere_parametrization {n : ℕ} {c : cell C (n + 1)}
    (hinj : InjOn (map (n + 1) c) (sphere 0 1)) :
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → X,
      Continuous φ ∧ Function.Injective φ ∧ range φ = cellFrontier (n + 1) c := by
  let h : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ sphere (0 : Fin (n + 1) → ℝ) 1 :=
    TauCeti.sphereHomeomorphOfFinrankEq (by simp)
  refine ⟨(sphere 0 1).domRestrict (map (n + 1) c) ∘ h, ?_, hinj.injective.comp h.injective, ?_⟩
  · exact ((continuousOn (n + 1) c).mono sphere_subset_closedBall).domRestrict.comp h.continuous
  · rw [h.surjective.range_comp, range_domRestrict, cellFrontier]

variable [T2Space X] {n : ℕ} {c : cell C (n + 1)}

/-- **An open cell meeting an embedded frontier of one dimension more lies in it.** If the attaching
map of an `(n + 1)`-cell `c` is injective, then every open `n`-cell that meets the frontier of `c`
is contained in it. -/
theorem openCell_subset_cellFrontier_of_injOn (hinj : InjOn (map (n + 1) c) (sphere 0 1))
    {e : cell C n} (he : (openCell n e ∩ cellFrontier (n + 1) c).Nonempty) :
    openCell n e ⊆ cellFrontier (n + 1) c := by
  obtain ⟨φ, hφ, hφi, hφr⟩ := exists_sphere_parametrization hinj
  have hφs : MapsTo φ univ (skeletonLT C ((n + 1 : ℕ) : ℕ∞)) := fun y _ ↦
    cellFrontier_subset_skeletonLT (n + 1) c (hφr ▸ mem_range_self y)
  -- By invariance of domain, the part of the frontier in the open cell `e` is open, read through
  -- the characteristic map of `e`; it is also closed.
  have hopen : IsOpen (((map n e).symm ∘ φ) '' (univ ∩ φ ⁻¹' openCell n e)) :=
    (isOpen_inter_preimage_openCell isOpen_univ hφ.continuousOn hφs e)
      |>.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin n)) (F := Fin n → ℝ)
        (continuousOn_symm_comp hφ.continuousOn e) (injOn_symm_comp hφi.injOn e) (by simp)
  have hclosed : IsOpen (ball 0 1 ∩ map n e ⁻¹' (cellFrontier (n + 1) c)ᶜ) :=
    ((continuousOn n e).mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
      isClosed_cellFrontier.isOpen_compl
  have hmem {y : Fin n → ℝ} (hy : y ∈ ball (0 : Fin n → ℝ) 1) :
      y ∈ ((map n e).symm ∘ φ) '' (univ ∩ φ ⁻¹' openCell n e) ↔
        map n e y ∈ cellFrontier (n + 1) c := by
    rw [← hφr]
    refine ⟨?_, fun ⟨z, hz⟩ ↦ ⟨z, ⟨mem_univ z, mem_preimage.2 (hz.symm ▸ ⟨y, hy, rfl⟩)⟩, ?_⟩⟩
    · rintro ⟨z, ⟨-, hz⟩, rfl⟩
      exact ⟨z, (TauCeti.map_map_symm n hz).symm⟩
    · rw [Function.comp_apply, hz, (map n e).left_inv (source_eq n e ▸ hy)]
  obtain ⟨_, ⟨y, hy, rfl⟩, hyc⟩ := he
  rintro _ ⟨z, hz, rfl⟩
  refine (hmem hz).1 ((convex_ball (0 : Fin n → ℝ) 1).isPreconnected.subset_left_of_subset_union
    hopen hclosed ?_ (fun w hw ↦ ?_) ⟨y, hy, (hmem hy).2 hyc⟩ hz)
  · exact disjoint_left.2 fun w hw hw' ↦ hw'.2 ((hmem hw'.1).1 hw)
  · exact (em _).imp (hmem hw).2 fun h ↦ ⟨hw, h⟩

/-- A continuous injection of an open subset of an `n`-manifold into a skeleton of dimension less
than `n` takes values in the base. -/
private theorem subset_preimage_base {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {φ : M → X} {W : Set M} (hW : IsOpen W)
    (hφ : ContinuousOn φ W) (hφi : InjOn φ W) {m : ℕ} (hmn : m ≤ n)
    (hφW : MapsTo φ W (skeletonLT C (m : ℕ∞))) : MapsTo φ W D := by
  induction m with
  | zero => simpa [skeletonLT_zero_eq_base] using hφW
  | succ m ih =>
    refine ih (by lia) fun x hx ↦ TauCeti.mem_skeletonLT_of_forall_notMem_openCell m (hφW hx)
      fun e hxe ↦ ?_
    -- Read `φ` near `x` through a chart of `M` and the characteristic map of the `m`-cell `e`.
    let ψ := chartAt (EuclideanSpace ℝ (Fin n)) x
    have hU := isOpen_inter_preimage_openCell hW hφ hφW e
    have hle := (ψ.isOpen_inter_preimage_symm hU).finrank_le_of_continuousOn_of_injOn
      (f := ((map m e).symm ∘ φ) ∘ ψ.symm)
      ⟨ψ x, mem_chart_target _ x, by simpa [ψ] using ⟨hx, hxe⟩⟩
      ((continuousOn_symm_comp hφ e).comp (ψ.continuousOn_symm.mono inter_subset_left)
        fun _ hy ↦ hy.2)
      ((injOn_symm_comp hφi e).comp (ψ.symm.injOn.mono inter_subset_left) fun _ hy ↦ hy.2)
    simp only [finrank_euclideanSpace_fin, finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    lia

/-- **An embedded frontier is covered by closed cells of one dimension less.** If the attaching map
of an `(n + 1)`-cell `c` is injective, then the frontier of `c` lies in the union of the base and
the closed `n`-cells it contains. -/
theorem cellFrontier_subset_base_union_iUnion_closedCell_of_injOn
    (hinj : InjOn (map (n + 1) c) (sphere 0 1)) :
    cellFrontier (n + 1) c ⊆
      D ∪ ⋃ (e : cell C n) (_ : closedCell n e ⊆ cellFrontier (n + 1) c), closedCell n e := by
  obtain ⟨φ, hφ, hφi, hφr⟩ := exists_sphere_parametrization hinj
  set T := ⋃ (e : cell C n) (_ : closedCell n e ⊆ cellFrontier (n + 1) c), closedCell n e
  -- Only finitely many closed `n`-cells lie in the frontier, so `T` is closed.
  have hTc : IsClosed T := by
    obtain ⟨I, hI⟩ := cellFrontier_subset_finite_openCell (n + 1) c
    refine Set.Finite.isClosed_biUnion
      (s := {e : cell C n | closedCell n e ⊆ cellFrontier (n + 1) c})
      ((I n).finite_toSet.subset fun e he ↦ ?_) fun e _ ↦ isClosed_closedCell
    have hx := map_zero_mem_openCell n e
    rcases hI (he (openCell_subset_closedCell n e hx)) with hxD | hx'
    · exact ((disjointBase n e).notMem_of_mem_left hx hxD).elim
    · simp only [mem_iUnion] at hx'
      obtain ⟨m, -, j, hj, hxj⟩ := hx'
      cases eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨_, hx, hxj⟩)
      exact hj
  -- The rest of the frontier is an open subset of the sphere lying in the skeleton of dimension
  -- less than `n`, so it lies in the base.
  have hW : IsOpen (φ ⁻¹' T)ᶜ := (hTc.preimage hφ).isOpen_compl
  have hmaps : MapsTo φ (φ ⁻¹' T)ᶜ (skeletonLT C (n : ℕ∞)) := fun y hy ↦ by
    have hyc : φ y ∈ cellFrontier (n + 1) c := hφr ▸ mem_range_self y
    refine TauCeti.mem_skeletonLT_of_forall_notMem_openCell n
      (cellFrontier_subset_skeletonLT (n + 1) c hyc) fun e hye ↦ hy ?_
    exact mem_iUnion₂.2 ⟨e, (closedCell_subset_iff isClosed_cellFrontier).2
      (openCell_subset_cellFrontier_of_injOn hinj ⟨_, hye, hyc⟩),
      openCell_subset_closedCell n e hye⟩
  have hbase := subset_preimage_base hW hφ.continuousOn hφi.injOn le_rfl hmaps
  rw [← hφr]
  rintro _ ⟨y, rfl⟩
  exact (em (φ y ∈ T)).symm.imp (fun h ↦ hbase h) id

end Topology.RelCWComplex
