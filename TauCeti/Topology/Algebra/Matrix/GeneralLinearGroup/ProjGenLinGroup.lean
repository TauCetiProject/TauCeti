/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GLPos.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Topology.Algebra.Group.Cocompact

/-!
# The quotient topology on the projective general linear group

Mathlib defines `PGL(n, R)` as the quotient of `GL n R` by its centre, as a `def` carrying no
topology. For a commutative ring `R` with a topology we give it the quotient topology of `GL n R`,
the topology Mathlib puts on the quotient group `GL n R ⧸ Subgroup.center (GL n R)`, so that the
projection `GL n R → PGL(n, R)` is a continuous quotient map. When `R` is moreover a topological
ring, `PGL(n, R)` is a topological group, the projection is an open quotient map, and the map
`PSL(n, R) → PGL(n, R)`, induced by the inclusion of `SL n R` in `GL n R`, is continuous. If in
addition `R` is Hausdorff, the centre of `GL n R` is closed, so `PGL(n, R)` is a regular Hausdorff
space.

Over `ℝ` the map `PSL(n, ℝ) → PGL(n, ℝ)` is an open embedding. Its inverse on the image is induced
by the determinant-one rescaling `Matrix.GLPos.toPSL`, by `(det g) ^ (-1 / n)` in positive
dimension `n`, of the open subgroup `GLPos n ℝ` of matrices of positive determinant, which is
continuous (`Matrix.GLPos.continuous_toPSL`, in
`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GLPos.Basic`). In even dimension the image is
the subgroup of classes of positive determinant (`Matrix.ProjGenLinGroup.ker_signDet`), which is
open because the sign of the determinant is continuous; for `n` nonempty it has index two
(`Matrix.ProjectiveSpecialLinearGroup.index_range_toPGL_eq_two`). Both results are in the algebraic
module `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.SignDet`. In odd dimension
the map is a homeomorphism. In dimension two this compares discrete subgroups of the
orientation-preserving isometry group `PSL(2, ℝ)` of the hyperbolic plane with discrete subgroups
of the full isometry group `PGL(2, ℝ)`.

## Main definitions

* `Matrix.ProjGenLinGroup.instTopologicalSpacePGL`: the quotient topology on `PGL(n, R)`.

## Main results

* `Matrix.ProjGenLinGroup.isQuotientMap_mk`: for any topology on `R`, the projection
  `GL n R → PGL(n, R)` is a quotient map.
* `Matrix.ProjGenLinGroup.isOpenQuotientMap_mk`: for a topological commutative ring `R`, the
  projection is an open quotient map.
* For a topological commutative ring `R`, `PGL(n, R)` is a topological group (an
  `IsTopologicalGroup` instance), and a `T3Space` when `R` is moreover Hausdorff.
* `Matrix.ProjectiveSpecialLinearGroup.continuous_toPGL`: for a topological commutative ring `R`,
  the map `PSL(n, R) → PGL(n, R)` is continuous.
* `Matrix.ProjGenLinGroup.continuous_signDet`: in even dimension, over a linearly ordered
  topological commutative ring whose open half-lines are open, the sign of the determinant is
  continuous.
* `Matrix.ProjectiveSpecialLinearGroup.isOpenEmbedding_toPGL`: over `ℝ`, the map
  `PSL(n, ℝ) → PGL(n, ℝ)` is an open embedding.
* `Matrix.ProjectiveSpecialLinearGroup.discreteTopology_map_toPGL`: the image of a discrete
  subgroup under `toPGL` is discrete over `ℝ`.
* `Matrix.SpecialLinearGroup.isProperMap_toPGL`: over `ℝ`, the map `SL n ℝ → PGL(n, ℝ)` is proper,
  with open range (`Matrix.SpecialLinearGroup.isOpen_range_toPGL`).

## References

* S. Katok, *Fuchsian Groups*, University of Chicago Press, 1992, Chapter 1.
* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021, §33.
-/

public section

open scoped MatrixGroups
open Topology

namespace Matrix.ProjGenLinGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]

/-- The quotient topology of `GL n R` on `PGL(n, R)`, the topology of the quotient group
`GL n R ⧸ Subgroup.center (GL n R)`. -/
instance instTopologicalSpacePGL : TopologicalSpace PGL(n, R) :=
  inferInstanceAs (TopologicalSpace (GL n R ⧸ Subgroup.center (GL n R)))

/-- The projection `GL n R → PGL(n, R)` is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk : GL n R → PGL(n, R)) :=
  QuotientGroup.isQuotientMap_mk _

/-- The projection `GL n R → PGL(n, R)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk : Continuous (mk : GL n R → PGL(n, R)) :=
  QuotientGroup.continuous_mk

variable [IsTopologicalRing R]

/-- For a topological commutative ring `R`, the projection `GL n R → PGL(n, R)` is an open quotient
map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk : GL n R → PGL(n, R)) :=
  QuotientGroup.isOpenQuotientMap_mk

/-- For a topological commutative ring `R`, `PGL(n, R)` is a topological group, as the quotient of
the topological group `GL n R` by a normal subgroup. -/
instance : IsTopologicalGroup PGL(n, R) :=
  inferInstanceAs (IsTopologicalGroup (GL n R ⧸ Subgroup.center (GL n R)))

/-- For a Hausdorff topological commutative ring `R`, the centre of `GL n R` is closed, so the
quotient `PGL(n, R)` is regular Hausdorff. -/
instance [T2Space R] : T3Space PGL(n, R) :=
  inferInstanceAs (T3Space (GL n R ⧸ Subgroup.center (GL n R)))

section Sign

variable [Fact (Even (Fintype.card n))] [LinearOrder R] [IsStrictOrderedRing R]
  [ClosedIicTopology R] [ClosedIciTopology R]

/-- In even dimension, over a linearly ordered topological commutative ring whose open half-lines
are open, the sign of the determinant is continuous on `PGL(n, R)`: the determinant of an invertible
matrix is nonzero, and the sign is locally constant on the open half-lines `(0, ∞)` and
`(-∞, 0)`. -/
@[continuity, fun_prop]
theorem continuous_signDet : Continuous (signDet : PGL(n, R) → SignTypeˣ) := by
  have hdet : Continuous fun g : GL n R ↦ (g.det : R) :=
    Units.continuous_val.comp GeneralLinearGroup.continuous_det
  have h : Continuous fun x : PGL(n, R) ↦ (signDet x : SignType) := by
    refine isQuotientMap_mk.continuous_iff.mpr (continuous_iff_continuousAt.mpr fun g ↦ ?_)
    simp only [Function.comp_def, val_signDet_mk]
    rcases g.det.ne_zero.lt_or_gt with hg | hg
    · exact continuousAt_const.congr <| Filter.eventually_of_mem
        ((isOpen_Iio.preimage hdet).mem_nhds hg) fun x hx ↦ (sign_neg hx).symm
    · exact continuousAt_const.congr <| Filter.eventually_of_mem
        ((isOpen_Ioi.preimage hdet).mem_nhds hg) fun x hx ↦ (sign_pos hx).symm
  exact Units.continuous_iff.mpr
    ⟨h, by simpa only [Function.comp_def, map_inv] using h.comp continuous_inv⟩

end Sign

end Matrix.ProjGenLinGroup

namespace Matrix.ProjectiveSpecialLinearGroup

open ProjGenLinGroup

section Continuous

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R]

/-- For a topological commutative ring `R`, the map `PSL(n, R) → PGL(n, R)` induced by the
inclusion of `SL n R` in `GL n R` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toPGL : Continuous (toPGL : ProjectiveSpecialLinearGroup n R → PGL(n, R)) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr <| by
    simpa only [Function.comp_def, toPGL_mk] using
      ProjGenLinGroup.continuous_mk.comp SpecialLinearGroup.continuous_toGL

end Continuous

section Real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over `ℝ`, the map `PSL(n, ℝ) → PGL(n, ℝ)` is open: composed with the continuous surjective
rescaling `Matrix.GLPos.toPSL`, it is the projection `mk` restricted to the open subgroup
`GLPos n ℝ`. -/
theorem isOpenMap_toPGL : IsOpenMap (toPGL : ProjectiveSpecialLinearGroup n ℝ → PGL(n, ℝ)) := by
  refine .of_comp GLPos.continuous_toPSL GLPos.toPSL_surjective ?_
  have h : toPGL ∘ GLPos.toPSL = mk ∘ ((↑) : GLPos n ℝ → GL n ℝ) :=
    funext GLPos.toPGL_toPSL
  rw [h]
  exact isOpenQuotientMap_mk.isOpenMap.comp GLPos.isOpen.isOpenMap_subtypeVal

/-- Over `ℝ`, the map `PSL(n, ℝ) → PGL(n, ℝ)` is an open embedding. In even dimension its image is
the open subgroup of classes of positive determinant (`Matrix.ProjGenLinGroup.ker_signDet`, in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.SignDet`). -/
theorem isOpenEmbedding_toPGL :
    IsOpenEmbedding (toPGL : ProjectiveSpecialLinearGroup n ℝ → PGL(n, ℝ)) :=
  .of_continuous_injective_isOpenMap continuous_toPGL toPGL_injective isOpenMap_toPGL

/-- A discrete subgroup of `PSL(n, ℝ)` has discrete image in `PGL(n, ℝ)`. -/
instance discreteTopology_map_toPGL (Γ : Subgroup (ProjectiveSpecialLinearGroup n ℝ))
    [DiscreteTopology Γ] : DiscreteTopology (Γ.map toPGL) :=
  (isOpenEmbedding_toPGL.isEmbedding.homeomorphImage
    (Γ : Set (ProjectiveSpecialLinearGroup n ℝ))).discreteTopology

end Real

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over `ℝ`, the image of `SL n ℝ` in `PGL(n, ℝ)` consists of the classes of the matrices of
positive determinant. -/
theorem range_toPGL : Set.range (toPGL : SpecialLinearGroup n ℝ → PGL(n, ℝ)) =
    ProjGenLinGroup.mk '' (GLPos n ℝ : Set (GL n ℝ)) := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨toGL g, (toGLPos g).property, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    have h := GLPos.toPGL_toPSL ⟨g, hg⟩
    rw [GLPos.toPSL_apply, ProjectiveSpecialLinearGroup.toPGL_mk] at h
    exact ⟨GLPos.toSL ⟨g, hg⟩, h⟩

/-- Over `ℝ`, the image of `SL n ℝ` in `PGL(n, ℝ)` is open. -/
theorem isOpen_range_toPGL : IsOpen (Set.range (toPGL : SpecialLinearGroup n ℝ → PGL(n, ℝ))) := by
  rw [range_toPGL]
  exact ProjGenLinGroup.isOpenQuotientMap_mk.isOpenMap _ GLPos.isOpen

/-- **The homomorphism `SL n ℝ → PGL(n, ℝ)` is proper**: it is the quotient by the finite centre
followed by an embedding onto an open, hence closed, subgroup. -/
theorem isProperMap_toPGL : IsProperMap (toPGL : SpecialLinearGroup n ℝ → PGL(n, ℝ)) := by
  have hrange : Set.range (ProjectiveSpecialLinearGroup.toPGL (n := n) (R := ℝ)) =
      ((ProjectiveSpecialLinearGroup.toPGL (n := n) (R := ℝ)).range : Set PGL(n, ℝ)) :=
    (MonoidHom.coe_range _).symm
  have hclosed : IsClosed (Set.range (ProjectiveSpecialLinearGroup.toPGL (n := n) (R := ℝ))) := by
    rw [hrange]
    exact Subgroup.isClosed_of_isOpen _
      (hrange ▸ ProjectiveSpecialLinearGroup.isOpenEmbedding_toPGL.isOpen_range)
  exact (Topology.IsClosedEmbedding.isProperMap
    ⟨ProjectiveSpecialLinearGroup.isOpenEmbedding_toPGL.isEmbedding, hclosed⟩).comp
      (QuotientGroup.isProperMap_mk_of_isCompact (Set.finite_coe_iff.1 finite_center).isCompact)

end Matrix.SpecialLinearGroup
