/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.CWComplex.Classical.Basic
public import TauCeti.Topology.CWComplex.Classical.Map

/-!
# Actions on the cells of a relative CW complex

A monoid action carrying each open `n`-cell onto an open `n`-cell induces an action on the
`n`-cells. Continuous translations also carry closed cells onto the corresponding closed cells when
the ambient space is Hausdorff. For a group action, freeness on `n`-cells is equivalent to trivial
stabilizers of open `n`-cells.

## Main results

* `TauCeti.smul_mem_complex` and `TauCeti.smul_mem_skeletonLT`: a fixed translation carrying open
  cells onto open cells of the same dimension preserves a CW complex and its skeletal filtration.
* `TauCeti.smul_closedCell_of_smul_openCell`: continuous translations carrying an open cell onto
  another also carry the corresponding closed cells onto each other.
* `TauCeti.smul_openCell_eq_of_mem`: a translation sending an open cell onto some open cell and
  mapping one of its points into an open cell sends it onto that open cell.
* `TauCeti.cellMulAction`: the induced monoid action on `n`-cells.
* `TauCeti.smul_openCell` and `TauCeti.smul_mem_openCell_smul`: compatibility with open cells.
* `TauCeti.smul_closedCell`: compatibility with closed cells for continuous translations.
* `TauCeti.isCancelSMul_cell_iff`: freeness of the induced group action on `n`-cells in terms of
  open-cell stabilizers.
* `TauCeti.cellActionSMul` and `TauCeti.isCellular_cellActionSMul`: continuous translations
  preserving open cells restrict to cellular self-maps of a CW complex.

## References

* T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, Section II.1 (free `G`-CW complexes).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Appendix, Topology of Cell Complexes.
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex
open scoped Pointwise

universe u

namespace TauCeti

variable {E : Type u} [TopologicalSpace E] {G : Type*}

/-- Translation by a fixed element carrying each open cell onto an open cell of the same dimension
preserves a CW complex. -/
lemma smul_mem_complex {C : Set E} [CWComplex C] [SMul G E]
    {g : G} (hcell : ∀ (n : ℕ) (i : cell C n),
      ∃ j : cell C n, g • openCell n i = openCell n j)
    {z : E} (hz : z ∈ C) :
    g • z ∈ C := by
  obtain ⟨m, i, hi⟩ := mem_iUnion₂.1 ((CWComplex.iUnion_openCell_eq_complex (C := C)).symm ▸ hz)
  obtain ⟨j, hj⟩ := hcell m i
  exact openCell_subset_complex m j (hj ▸ smul_mem_smul_set hi)

/-- Translation by a fixed element carrying each open cell of dimension `< n` onto an open cell of
the same dimension preserves `skeletonLT C n`. -/
lemma smul_mem_skeletonLT {C : Set E} [CWComplex C] [T2Space E] [SMul G E]
    {g : G} {n : ℕ∞}
    (hcell : ∀ (m : ℕ), (m : ℕ∞) < n → ∀ (i : cell C m),
      ∃ j : cell C m, g • openCell m i = openCell m j)
    {z : E} (hz : z ∈ (skeletonLT C n : Set E)) :
    g • z ∈ (skeletonLT C n : Set E) := by
  obtain ⟨m, hm, i, hi⟩ := CWComplex.mem_skeletonLT_iff.1 hz
  obtain ⟨j, hj⟩ := hcell m hm i
  exact CWComplex.mem_skeletonLT_iff.2 ⟨m, hm, j, hj ▸ smul_mem_smul_set hi⟩

/-- A continuous translation carrying an open cell onto another also carries the corresponding
closed cell onto the other closed cell. -/
@[to_additive /-- A continuous additive translation carrying an open cell onto another also carries
the corresponding closed cell onto the other closed cell. -/]
lemma smul_closedCell_of_smul_openCell {C D C' D' : Set E} [RelCWComplex C D] [RelCWComplex C' D']
    [T2Space E] [SMul G E] [ContinuousConstSMul G E] {n m : ℕ} {g : G}
    {i : cell C n} {j : cell C' m}
    (h : g • openCell n i = openCell m j) : g • closedCell n i = closedCell m j := by
  have hcompact : IsCompact (closure (openCell n i)) := by
    rw [closure_openCell_eq_closedCell]
    exact isCompact_closedCell
  simpa only [image_smul, h, closure_openCell_eq_closedCell] using
    image_closure_of_isCompact hcompact (continuous_const_smul g).continuousOn

/-- If `g` carries `openCell n i` onto some open cell and maps a point of `openCell n i` into
`openCell m j`, then `g • openCell n i = openCell m j`. -/
@[to_additive /-- If `g` carries `openCell n i` onto some open cell and maps a point of
`openCell n i` into `openCell m j`, then `g +ᵥ openCell n i = openCell m j`. -/]
lemma smul_openCell_eq_of_mem {C D : Set E} [RelCWComplex C D] [SMul G E]
    {n m : ℕ} {i : cell C n} {j : cell C m} {g : G}
    (hcell : ∃ (k : ℕ) (l : cell C k), g • openCell n i = openCell k l)
    {z : E} (hz : z ∈ openCell n i) (hgz : g • z ∈ openCell m j) :
    g • openCell n i = openCell m j := by
  obtain ⟨k, l, hl⟩ := hcell
  have hkl : (⟨k, l⟩ : Σ r, cell C r) = ⟨m, j⟩ :=
    eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨g • z, hl ▸ smul_mem_smul_set hz, hgz⟩)
  cases hkl
  exact hl

section CellAction

variable {C D : Set E} [RelCWComplex C D] [Monoid G] [MulAction G E] {n : ℕ}
  (hcell : ∀ (g : G) (i : cell C n), ∃ j : cell C n, g • openCell n i = openCell n j)

/-- If a monoid `G` acts on `E` and carries every open `n`-cell of the relative CW complex
`(C, D)` onto an open `n`-cell, this translation of open cells is an action of `G` on the
`n`-cells. It is the unique such action, since a cell is determined by its open cell
(`TauCeti.smul_openCell`). -/
@[to_additive (attr := implicit_reducible) /-- If an additive monoid `G` acts on `E`
and carries every open `n`-cell of the relative CW complex `(C, D)` onto an open `n`-cell, this
translation of open cells is an additive action of `G` on the `n`-cells. It is the unique such
action, since a cell is determined by its open cell (`TauCeti.vadd_openCell`). -/]
def cellMulAction : MulAction G (cell C n) :=
  letI : SMul G (cell C n) := ⟨fun g i ↦ (hcell g i).choose⟩
  Function.Injective.mulAction (openCell (C := C) n) (fun _ _ ↦ openCell_congr n)
    fun g i ↦ (hcell g i).choose_spec.symm

/-- **The action on cells translates open cells.** -/
@[to_additive /-- **The additive action on cells translates open cells.** -/]
theorem smul_openCell (g : G) (i : cell C n) :
    letI := cellMulAction hcell
    g • openCell n i = openCell n (g • i) :=
  (hcell g i).choose_spec

/-- The translate by `g` of a point of the open cell of `i` lies in the open cell of `g • i`. -/
@[to_additive /-- The translate by `g` of a point of the open cell of `i` lies in the open cell of
`g +ᵥ i`. -/]
theorem smul_mem_openCell_smul (g : G) {i : cell C n} {y : E} (hy : y ∈ openCell n i) :
    letI := cellMulAction hcell
    g • y ∈ openCell n (g • i) :=
  smul_openCell hcell g i ▸ smul_mem_smul_set hy

/-- The action on cells translates closed cells. -/
@[to_additive /-- The additive action on cells translates closed cells. -/]
theorem smul_closedCell [T2Space E] [ContinuousConstSMul G E] (g : G) (i : cell C n) :
    letI := cellMulAction hcell
    g • closedCell n i = closedCell n (g • i) :=
  smul_closedCell_of_smul_openCell (smul_openCell hcell g i)

end CellAction

section FreeCellAction

/-- The induced group action on `n`-cells is free iff `g` carries an open `n`-cell onto itself
only when `g = 1`. -/
theorem isCancelSMul_cell_iff {C D : Set E} [RelCWComplex C D] [Group G] [MulAction G E] {n : ℕ}
    (hcell : ∀ (g : G) (i : cell C n), ∃ j : cell C n, g • openCell n i = openCell n j) :
    (letI := cellMulAction hcell; IsCancelSMul G (cell C n)) ↔
      ∀ (g : G) (i : cell C n), g • openCell n i = openCell n i → g = 1 := by
  let := cellMulAction hcell
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  exact ⟨fun h g i hi ↦ h g i (openCell_congr n ((smul_openCell hcell g i).symm.trans hi)),
    fun h g i hi ↦ h g i (by rw [smul_openCell hcell, hi])⟩

end FreeCellAction

section CellularMap

variable (C : Set E) [CWComplex C]

/-- Continuous translation by `g`, restricted to a CW complex `C` whose open cells it carries
onto open cells of the same dimension. -/
def cellActionSMul [SMul G E] [ContinuousConstSMul G E] (g : G)
    (hg : ∀ (n : ℕ) (i : cell C n), ∃ j : cell C n, g • openCell n i = openCell n j) :
    TopCat.of C ⟶ TopCat.of C :=
  TopCat.ofHom ⟨fun x ↦ ⟨g • x.val, smul_mem_complex hg x.property⟩, by fun_prop⟩

/-- On the ambient space, `TauCeti.cellActionSMul` acts by scalar multiplication by `g`. -/
@[simp]
theorem coe_cellActionSMul_apply [SMul G E] [ContinuousConstSMul G E] (g : G)
    (hg : ∀ (n : ℕ) (i : cell C n), ∃ j : cell C n, g • openCell n i = openCell n j) (x : C) :
    (cellActionSMul C g hg x : E) = g • (x : E) :=
  (rfl)

/-- Translation by the identity is the identity morphism on the CW complex. -/
@[simp]
theorem cellActionSMul_one [Monoid G] [MulAction G E] [ContinuousConstSMul G E]
    (h1 : ∀ (n : ℕ) (i : cell C n), ∃ j : cell C n, (1 : G) • openCell n i = openCell n j) :
    cellActionSMul C (1 : G) h1 = 𝟙 _ := by
  ext x
  exact (coe_cellActionSMul_apply C (1 : G) h1 x).trans (one_smul G x.val)

/-- Translation by a product factors as successive translations on the CW complex. -/
theorem cellActionSMul_mul [Mul G] [SMul G E] [IsScalarTower G G E] [ContinuousConstSMul G E]
    {g h : G}
    (hg : ∀ (n : ℕ) (i : cell C n), ∃ j : cell C n, g • openCell n i = openCell n j)
    (hh : ∀ (n : ℕ) (i : cell C n), ∃ j : cell C n, h • openCell n i = openCell n j)
    (hgh : ∀ (n : ℕ) (i : cell C n), ∃ j : cell C n, (g * h) • openCell n i = openCell n j) :
    cellActionSMul C (g * h) hgh = cellActionSMul C h hh ≫ cellActionSMul C g hg := by
  ext x
  exact (coe_cellActionSMul_apply C (g * h) hgh x).trans ((smul_assoc g h x.val).trans
    ((coe_cellActionSMul_apply C g hg (cellActionSMul C h hh x)).trans
      (congrArg (g • ·) (coe_cellActionSMul_apply C h hh x))).symm)

/-- **Continuous translation carrying open cells onto open cells of the same dimension is
cellular.** -/
theorem isCellular_cellActionSMul [T2Space E] [SMul G E] [ContinuousConstSMul G E] (g : G)
    (hg : ∀ (n : ℕ) (i : cell C n), ∃ j : cell C n, g • openCell n i = openCell n j) :
    IsCellular C C (cellActionSMul C g hg) :=
  fun _ _ hx ↦ smul_mem_skeletonLT (fun m _ ↦ hg m) hx

end CellularMap

end TauCeti
