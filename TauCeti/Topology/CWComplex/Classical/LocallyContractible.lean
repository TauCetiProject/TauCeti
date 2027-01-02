/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import TauCeti.Topology.CWComplex.CellFamily
import TauCeti.Topology.CWComplex.Classical.Quotient
import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import TauCeti.Topology.Homotopy.LocallyContractible

/-!
# CW complexes are locally contractible

Every point of a Hausdorff CW complex has arbitrarily small contractible neighbourhoods
(`TauCeti.instStronglyLocallyContractibleSpaceCWComplex`, and
`TauCeti.instStronglyLocallyContractibleSpaceOfCWComplexUniv` for a CW structure on the whole
space). No finiteness or countability of the complex is assumed.

By the instances for `StronglyLocallyContractibleSpace`, every Hausdorff CW complex is therefore
locally path-connected and semilocally simply connected, so a path-connected CW complex has a
universal cover. Given an open neighbourhood `U` of a point `x`,
`LocallyContractibleSpace.exists_isOpen_homotopic_const` gives an open neighbourhood `V ⊆ U` of `x`
and a homotopy in `U` from the inclusion of `V` to the constant map at `x`.

The proof applies `TauCeti.IsCellFamily.stronglyLocallyContractibleSpace` to the characteristic maps
of the cells, the cells of each dimension being parametrised by a discrete space.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Appendix, Proposition A.4.
-/

public section

open Metric Set Topology Topology.RelCWComplex

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

section Cells

variable (C : Set X) [CWComplex C]

/-- The space of `n`-cells, with the discrete topology. -/
private def Cells (n : ℕ) : Type _ := cell C n

private instance (n : ℕ) : TopologicalSpace (Cells C n) := ⊥

private instance (n : ℕ) : DiscreteTopology (Cells C n) := ⟨rfl⟩

/-- The characteristic maps of the `n`-cells, as one map into the complex. -/
private noncomputable def cellFamily (n : ℕ) :
    C(Cells C n × closedBall (0 : Fin n → ℝ) 1, C) where
  toFun p := cellMap (C := C) p.1 p.2
  continuous_toFun := continuous_prod_of_discrete_left.2 fun j ↦ (cellMap (C := C) j).continuous

private theorem coe_cellFamily {n : ℕ} (j : Cells C n) (y : closedBall (0 : Fin n → ℝ) 1) :
    (cellFamily C n (j, y) : X) = map (C := C) n j y :=
  coe_cellMap_apply (C := C) j y

private theorem cellFamily_unique {n n' : ℕ} {j : Cells C n} {j' : Cells C n'}
    {y : closedBall (0 : Fin n → ℝ) 1} {y' : closedBall (0 : Fin n' → ℝ) 1}
    (hy : ‖(y : Fin n → ℝ)‖ < 1) (hy' : ‖(y' : Fin n' → ℝ)‖ < 1)
    (h : cellFamily C n (j, y) = cellFamily C n' (j', y')) :
    (⟨n, j, y⟩ : Σ n, Cells C n × closedBall (0 : Fin n → ℝ) 1) = ⟨n', j', y'⟩ := by
  have hX : map (C := C) n j y = map (C := C) n' j' y' := by
    rw [← coe_cellFamily, ← coe_cellFamily, h]
  have hj : (⟨n, j⟩ : Σ n, cell C n) = ⟨n', j'⟩ :=
    eq_of_not_disjoint_openCell (not_disjoint_iff.2
      ⟨_, ⟨y, mem_ball_zero_iff.2 hy, rfl⟩, ⟨y', mem_ball_zero_iff.2 hy', hX.symm⟩⟩)
  cases hj
  rw [Subtype.ext ((map_eq_map_iff hy.le hy').1 hX).2]

private theorem exists_lt_cellFamily {n : ℕ} (j : Cells C n) {y : closedBall (0 : Fin n → ℝ) 1}
    (hy : ‖(y : Fin n → ℝ)‖ = 1) :
    ∃ k < n, ∃ (j' : Cells C k) (y' : closedBall (0 : Fin k → ℝ) 1),
      ‖(y' : Fin k → ℝ)‖ < 1 ∧ cellFamily C k (j', y') = cellFamily C n (j, y) := by
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := C) n j
  have h := hI ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩
  simp only [mem_iUnion, exists_prop] at h
  obtain ⟨k, hk, j', -, y', hy', h⟩ := h
  refine ⟨k, hk, j', ⟨y', ball_subset_closedBall hy'⟩, mem_ball_zero_iff.1 hy', Subtype.ext ?_⟩
  exact (coe_cellFamily C j' _).trans (h.trans (coe_cellFamily C j y).symm)

/-- A set which is open along the `n`-cells together is open along each of them. -/
private theorem isOpen_preimage_cellMap {n : ℕ} {S : Set C} (hS : IsOpen (cellFamily C n ⁻¹' S))
    (j : cell C n) : IsOpen {y : closedBall (0 : Fin n → ℝ) 1 |
      (⟨map n j y, closedCell_subset_complex n j ⟨y, y.property, rfl⟩⟩ : C) ∈ S} := by
  convert hS.preimage (f := fun y ↦ ((j, y) : Cells C n × _)) (by fun_prop) using 1
  ext y
  exact iff_of_eq (congrArg (· ∈ S) (Subtype.ext (coe_cellFamily C j y).symm))

variable [T2Space X]

/-- Openness along the boundary of the `n`-cells is detected on the cells of smaller dimension,
because these cells make up the CW complex `skeletonLT C n`, which contains the boundary. -/
private theorem isOpen_preimage_sphere_cellFamily {n : ℕ} {S : Set C}
    (hS : ∀ k < n, IsOpen (cellFamily C k ⁻¹' S)) :
    IsOpen {p : Cells C n × sphere (0 : Fin n → ℝ) 1 |
      cellFamily C n (p.1, ⟨p.2, sphere_subset_closedBall p.2.property⟩) ∈ S} := by
  have hU : IsOpen {x : (skeletonLT C (n : ℕ∞) : Set X) |
      (⟨x, (skeletonLT C n).subset_complex x.property⟩ : C) ∈ S} := by
    rw [isOpen_iff_continuous_mem, continuous_complex_iff]
    refine ⟨fun k ⟨i, hi⟩ ↦ ?_, continuous_of_discreteTopology⟩
    have hk : k < n := by
      simpa only [RelCWComplex.skeletonLT_I, mem_ofPred_eq, Nat.cast_lt] using hi
    exact isOpen_iff_continuous_mem.1 (isOpen_preimage_cellMap C (hS k hk) i)
  suffices h : ∀ j : Cells C n, IsOpen {y : sphere (0 : Fin n → ℝ) 1 |
      cellFamily C n (j, ⟨y, sphere_subset_closedBall y.property⟩) ∈ S} from
    isOpen_iff_continuous_mem.2 (continuous_prod_of_discrete_left.2 fun j ↦
      isOpen_iff_continuous_mem.1 (h j))
  intro j
  have hc : Continuous fun y : sphere (0 : Fin n → ℝ) 1 ↦
      (⟨map (C := C) n j y, map_mem_skeletonLT_of_norm_eq_one j
        (mem_sphere_zero_iff_norm.1 y.property)⟩ : (skeletonLT C (n : ℕ∞) : Set X)) :=
    ((continuousOn n j).comp_continuous continuous_subtypeVal
      fun y ↦ sphere_subset_closedBall y.property).subtype_mk _
  convert hU.preimage hc using 1
  ext y
  exact iff_of_eq (congrArg (· ∈ S) (Subtype.ext (coe_cellFamily C j _)))

/-- The characteristic maps exhibit a Hausdorff CW complex as a space built from discrete families
of cells. -/
private theorem isCellFamily_cellFamily : IsCellFamily (cellFamily C) where
  exists_cell z := by
    have hz := (CWComplex.iUnion_openCell_eq_complex (C := C)).ge z.property
    simp only [mem_iUnion] at hz
    obtain ⟨n, j, y, hy, h⟩ := hz
    exact ⟨n, j, ⟨y, ball_subset_closedBall hy⟩, mem_ball_zero_iff.1 hy,
      Subtype.ext ((coe_cellFamily C j _).trans h)⟩
  cell_unique := cellFamily_unique C
  exists_lt_of_norm_eq_one := exists_lt_cellFamily C
  isOpen_of_forall_preimage {S} hS := by
    rw [isOpen_iff_continuous_mem, continuous_complex_iff]
    exact ⟨fun n j ↦ isOpen_iff_continuous_mem.1 (isOpen_preimage_cellMap C (hS n) j),
      continuous_of_discreteTopology⟩
  isOpen_preimage_sphere := isOpen_preimage_sphere_cellFamily C

end Cells

/-- **A Hausdorff CW complex is strongly locally contractible**: every point has arbitrarily small
contractible neighbourhoods. -/
instance instStronglyLocallyContractibleSpaceCWComplex [T2Space X] {C : Set X} [CWComplex C] :
    StronglyLocallyContractibleSpace C :=
  (isCellFamily_cellFamily C).stronglyLocallyContractibleSpace

/-- **A Hausdorff space with a CW structure on the whole space is strongly locally
contractible.** -/
instance instStronglyLocallyContractibleSpaceOfCWComplexUniv [T2Space X]
    [CWComplex (univ : Set X)] : StronglyLocallyContractibleSpace X :=
  (Homeomorph.Set.univ X).symm.isOpenEmbedding.stronglyLocallyContractibleSpace

end TauCeti
