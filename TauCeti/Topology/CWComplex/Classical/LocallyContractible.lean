/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Homotopy.LocallyContractible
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
  have hj : (⟨n, j⟩ : Σ n, cell C n) = ⟨n', j'⟩ := by
    by_contra hne
    exact (disjoint_openCell_of_ne hne).ne_of_mem ⟨y, mem_ball_zero_iff.2 hy, rfl⟩
      ⟨y', mem_ball_zero_iff.2 hy', rfl⟩ hX
  cases hj
  have hyy : (y : Fin n → ℝ) = y' := (map (C := C) n j).injOn
    (source_eq (C := C) n j ▸ mem_ball_zero_iff.2 hy)
    (source_eq (C := C) n j ▸ mem_ball_zero_iff.2 hy') hX
  rw [Subtype.ext hyy]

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

variable [T2Space X]

/-- Openness along the boundary of the `n`-cells is detected on the cells of smaller dimension,
because the boundary of a cell lies in finitely many of them. -/
private theorem isOpen_preimage_sphere_cellFamily {n : ℕ} {S : Set C}
    (hS : ∀ k < n, IsOpen (cellFamily C k ⁻¹' S)) :
    IsOpen {p : Cells C n × sphere (0 : Fin n → ℝ) 1 |
      cellFamily C n (p.1, ⟨p.2, sphere_subset_closedBall p.2.property⟩) ∈ S} := by
  have hA (k : ℕ) (hk : k < n) (j : cell C k) :
      IsClosed ((Subtype.val '' Sᶜ : Set X) ∩ closedCell k j) := by
    have hc : Continuous fun y : closedBall (0 : Fin k → ℝ) 1 ↦ cellFamily C k (j, y) := by fun_prop
    have hK := ((((hS k hk).preimage (f := fun y ↦ ((j, y) : Cells C k × _))
      (by fun_prop)).isClosed_compl).isCompact.image (continuous_subtypeVal.comp hc)).isClosed
    convert hK using 1
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, y, hy, h⟩
      have hyz : cellFamily C k (j, ⟨y, hy⟩) = z :=
        Subtype.ext ((coe_cellFamily C j _).trans h)
      exact ⟨⟨y, hy⟩, fun hyS ↦ hz (hyz ▸ hyS), congrArg Subtype.val hyz⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨_, hy, rfl⟩, y, y.property, (coe_cellFamily C j y).symm⟩
  suffices h : ∀ j : Cells C n, IsClosed {y : sphere (0 : Fin n → ℝ) 1 |
      cellFamily C n (j, ⟨y, sphere_subset_closedBall y.property⟩) ∈ S}ᶜ from
    isOpen_iff_continuous_mem.2 (continuous_prod_of_discrete_left.2 fun j ↦
      isOpen_iff_continuous_mem.1 (isClosed_compl_iff.1 (h j)))
  intro j
  cases n with
  | zero =>
    have : IsEmpty (sphere (0 : Fin 0 → ℝ) 1) := sphere_isEmpty_of_subsingleton
    exact isClosed_discrete _
  | succ n =>
    have hc : Continuous fun y : sphere (0 : Fin (n + 1) → ℝ) 1 ↦
        (cellFamily C (n + 1) (j, ⟨y, sphere_subset_closedBall y.property⟩) : X) := by fun_prop
    convert (CWComplex.isClosed_inter_cellFrontier_succ_of_le_isClosed_inter_closedCell
      (fun m hm j' ↦ hA m (Nat.lt_succ_of_le hm) j') j).preimage hc using 1
    ext y
    exact ⟨fun hy ↦ ⟨⟨_, hy, rfl⟩, y, y.property,
        (coe_cellFamily C j ⟨y, sphere_subset_closedBall y.property⟩).symm⟩,
      fun ⟨⟨z, hz, h⟩, _⟩ hy ↦ hz (Subtype.ext h ▸ hy)⟩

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
    refine (isQuotientMap_sumElim_base_map (C := C)).isOpen_preimage.1 ?_
    rw [isOpen_sum_iff]
    refine ⟨isOpen_discrete _, isOpen_sigma_iff.2 fun ⟨n, j⟩ ↦ ?_⟩
    convert (hS n).preimage (f := fun y ↦ ((j, y) : Cells C n × _)) (by fun_prop) using 1
    ext y
    exact iff_of_eq (congrArg (· ∈ S) (Subtype.ext (coe_cellFamily C j y).symm))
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
