/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.CellAction.Basic

/-!
# Cellular actions on CW complexes

An action of a group `G` on the ambient space of a CW complex `C` is cellular
(`TauCeti.IsCellularAction`) if every element of `G` carries each open cell onto an open cell. The
definition asks nothing about dimensions or about continuity. The open cells partition `C`, so such
an action permutes them: `TauCeti.IsCellularAction.mulAction` is the resulting action on the type
`Σ n, cell C n` of all cells, and its orbits are the orbits of cells.

If every element carries `n`-cells to `n`-cells, this action restricts in dimension `n` to
`TauCeti.cellMulAction` (`TauCeti.IsCellularAction.smul_mk`). For actions by homeomorphisms that is
automatic; see `TauCeti.isCellularAction_iff_forall_exists_smul_openCell_eq`.

## Main definitions

* `TauCeti.IsCellularAction`: every group element carries each open cell onto an open cell.
* `TauCeti.IsCellularAction.mulAction`: the induced action on the cells of all dimensions.

## Main results

* `TauCeti.IsCellularAction.smul_openCell`: the action on cells translates open cells, and
  `TauCeti.IsCellularAction.smul_eq_iff` characterizes it by this.
* `TauCeti.IsCellularAction.smul_mem_openCell_smul`: the same for the points of an open cell.
* `TauCeti.IsCellularAction.smul_closedCell`: for continuous actions on Hausdorff spaces it also
  translates closed cells.
* `TauCeti.IsCellularAction.smul_set_eq`: a cellular group action preserves the complex.

## References

* T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, Section II.1.
-/

public section

open Set Topology Topology.RelCWComplex
open scoped Pointwise

namespace TauCeti

variable (G : Type*) {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C]

/-- An action on the ambient space of a CW complex is cellular if every element carries each open
cell onto an open cell. The dimensions of the two cells are not required to agree. -/
@[to_additive IsCellularAddAction /-- An additive action on the ambient space of a CW complex is
cellular if every element carries each open cell onto an open cell. The dimensions of the two cells
are not required to agree. -/]
def IsCellularAction [SMul G X] : Prop :=
  ∀ (g : G) (e : Σ n, cell C n), ∃ e' : Σ n, cell C n, g • openCell e.1 e.2 = openCell e'.1 e'.2

/-- An action is cellular exactly when every element carries each open cell onto an open cell. -/
@[to_additive isCellularAddAction_def /-- An additive action is cellular exactly when every element
carries each open cell onto an open cell. -/]
theorem isCellularAction_def [SMul G X] : IsCellularAction G C ↔
    ∀ (g : G) (e : Σ n, cell C n), ∃ e' : Σ n, cell C n,
      g • openCell e.1 e.2 = openCell e'.1 e'.2 :=
  Iff.rfl

variable {G C}

/-- An action carrying each open cell onto an open cell of the same dimension is cellular. -/
@[to_additive isCellularAddAction_of_forall_exists_vadd_openCell_eq
/-- An additive action carrying each open cell onto an open cell of the same dimension
is cellular. -/]
theorem isCellularAction_of_forall_exists_smul_openCell_eq [SMul G X]
    (hcell : ∀ (g : G) (n : ℕ) (i : cell C n), ∃ j : cell C n, g • openCell n i = openCell n j) :
    IsCellularAction G C :=
  fun g e ↦ (hcell g e.1 e.2).imp' (Sigma.mk e.1) fun _ h ↦ h

namespace IsCellularAction

section Monoid

variable [Monoid G] [MulAction G X] (h : IsCellularAction G C)

/-- A cellular action carries open cells onto open cells. This is the resulting action on the cells
of all dimensions. It is the unique such action, since a cell is determined by its open cell
(`TauCeti.IsCellularAction.smul_openCell`). -/
@[to_additive (attr := implicit_reducible) /-- A cellular additive action carries open
cells onto open cells. This is the resulting additive action on the cells of all dimensions. It is
the unique such action, since a cell is determined by its open cell
(`TauCeti.IsCellularAddAction.vadd_openCell`). -/]
noncomputable def mulAction : MulAction G (Σ n, cell C n) :=
  letI : SMul G (Σ n, cell C n) := ⟨fun g e ↦ (h g e).choose⟩
  Function.Injective.mulAction (fun e : Σ n, cell C n ↦ openCell e.1 e.2)
    (fun e _ he ↦ pairwiseDisjoint.eq_of_le trivial trivial (openCell_nonempty e.1 e.2).ne_empty
      he.le)
    fun g e ↦ (h g e).choose_spec.symm

/-- **The action on cells translates open cells.** -/
@[to_additive /-- **The additive action on cells translates open cells.** -/]
theorem smul_openCell (g : G) (e : Σ n, cell C n) :
    letI := h.mulAction
    g • openCell e.1 e.2 = openCell (g • e).1 (g • e).2 :=
  -- `g • e` is by definition the cell chosen from `h g e`.
  (h g e).choose_spec

/-- The translate by `g` of a point of the open cell of `e` lies in the open cell of `g • e`. -/
@[to_additive /-- The translate by `g` of a point of the open cell of `e` lies in the open cell of
`g +ᵥ e`. -/]
theorem smul_mem_openCell_smul (g : G) {e : Σ n, cell C n} {x : X} (hx : x ∈ openCell e.1 e.2) :
    letI := h.mulAction
    g • x ∈ openCell (g • e).1 (g • e).2 :=
  h.smul_openCell g e ▸ smul_mem_smul_set hx

/-- A cellular action by continuous maps on a Hausdorff space translates closed cells. -/
@[to_additive /-- A cellular additive action by continuous maps on a Hausdorff space translates
closed cells. -/]
theorem smul_closedCell [T2Space X] [ContinuousConstSMul G X] (g : G) (e : Σ n, cell C n) :
    letI := h.mulAction
    g • closedCell e.1 e.2 = closedCell (g • e).1 (g • e).2 :=
  smul_closedCell_of_smul_openCell (h.smul_openCell g e)

/-- An element `g` carries the cell `e` to `e'` exactly when it carries the open cell of `e` onto
that of `e'`. -/
@[to_additive /-- An element `g` carries the cell `e` to `e'` exactly when it carries the open cell
of `e` onto that of `e'`. -/]
theorem smul_eq_iff {g : G} {e e' : Σ n, cell C n} :
    letI := h.mulAction
    g • e = e' ↔ g • openCell e.1 e.2 = openCell e'.1 e'.2 := by
  let := h.mulAction
  rw [h.smul_openCell]
  refine ⟨fun he ↦ he ▸ rfl, fun he ↦ ?_⟩
  exact pairwiseDisjoint.eq_of_le trivial trivial (openCell_nonempty _ _).ne_empty he.le

/-- If each element carries `n`-cells to `n`-cells, the action on the cells of all dimensions
restricts to `TauCeti.cellMulAction` on the `n`-cells. -/
@[to_additive /-- If each element carries `n`-cells to `n`-cells, the additive action on the cells
of all dimensions restricts to `TauCeti.cellAddAction` on the `n`-cells. -/]
theorem smul_mk {n : ℕ}
    (hcell : ∀ (g : G) (i : cell C n), ∃ j : cell C n, g • openCell n i = openCell n j)
    (g : G) (i : cell C n) :
    letI := h.mulAction
    letI := cellMulAction hcell
    g • (⟨n, i⟩ : Σ n, cell C n) = ⟨n, g • i⟩ :=
  h.smul_eq_iff.2 (TauCeti.smul_openCell hcell g i)

end Monoid

section Group

variable [Group G] [MulAction G X] (h : IsCellularAction G C)

include h in
/-- A cellular group action preserves the complex. -/
@[to_additive /-- A cellular additive group action preserves the complex. -/]
theorem smul_set_eq (g : G) : g • C = C := by
  have hsub (g : G) : g • C ⊆ C := by
    conv_lhs => rw [← CWComplex.iUnion_openCell_eq_complex (C := C)]
    simp only [smul_set_iUnion, iUnion_subset_iff]
    intro n i
    obtain ⟨e, he⟩ := h g ⟨n, i⟩
    exact he.subset.trans (openCell_subset_complex e.1 e.2)
  exact (hsub g).antisymm (subset_smul_set_iff.2 (hsub g⁻¹))

end Group

end IsCellularAction

end TauCeti
