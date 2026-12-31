/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.ClosedImmersion
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Projective.Space
public import Mathlib.Topology.Algebra.Projectivization
import TauCeti.Topology.Algebra.Field

/-!
# The points of projective space and the space of lines

Projective space over a field `K` is represented in two ways: as the scheme
`Proj (Sym_K (ι → K))` for a finite type `ι`, with its `K`-points, and as the space `ℙ K (ι → K)` of
lines in `K^ι`. Homogeneous coordinates identify them: the line spanned by `v` corresponds to the
point `TauCeti.SchemePointTopology.projPoint v`. This file defines this bijection and proves that it
is a homeomorphism over any topological field, for the quotient topology on the space of lines and
the topology `TauCeti.SchemePointTopology.topology` on the points.

Consequently a morphism `g : X ⟶ Proj (Sym_K (ι → K))` over `Spec K` gives a map
`X(K) → ℙ K (ι → K)`, which is continuous over a topological field `K`. If the topology of `K` is T1
it is an embedding if `g` is an immersion, and a closed embedding if `g` is a closed immersion.

For `K` complete and nontrivially normed the bijection is an analytic diffeomorphism, as proved in
`TauCeti/Topology/Algebra/PointTopology/Scheme/Manifold/Projectivization.lean`.

## Main definitions

* `TauCeti.SchemePointTopology.projectivizationEquivPoints`: the bijection of
  `ℙ K (ι → K)` with the `K`-points of `Proj (Sym_K (ι → K))`, over any field.
* `TauCeti.SchemePointTopology.projectivizationHomeomorphPoints`: it is a homeomorphism over a
  topological field.
* `AlgebraicGeometry.Scheme.Hom.toProjectivization`: the map `X(K) → ℙ K (ι → K)` of a
  morphism `X ⟶ Proj (Sym_K (ι → K))`.

## Main results

* `TauCeti.SchemePointTopology.projectivizationEquivPoints_symm_chartPoint`: on the standard chart
  `D₊(X_k)` the line of a point is spanned by the values of the functions `X_j / X_k`.
* `AlgebraicGeometry.Scheme.Hom.continuous_toProjectivization`,
  `AlgebraicGeometry.Scheme.Hom.isEmbedding_toProjectivization`,
  `AlgebraicGeometry.Scheme.Hom.isClosedEmbedding_toProjectivization`: over a topological field the
  map to the space of lines given by a morphism is continuous, and if the field is T1 that of an
  immersion is an embedding and that of a closed immersion a closed embedding.

## References

* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956), §2.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Topology

open TauCeti.SymmetricAlgebra

open scoped LinearAlgebra.Projectivization TauCeti.PointTopology TauCeti.SchemePointTopology

universe u

namespace TauCeti.SchemePointTopology

section Equiv

variable {K : Type u} [Field K] {ι : Type u} [Fintype ι]

variable (K ι) in
/-- **Lines are points of projective space.** The bijection of the lines in `K^ι` with the
`K`-points of `Proj (Sym_K (ι → K))` that sends the line spanned by `v` to the point with
homogeneous coordinates `v`. -/
noncomputable def projectivizationEquivPoints :
    ℙ K (ι → K) ≃ Points (R := K) (projToSpec K (ι → K)) :=
  .ofBijective (Projectivization.lift (fun v : {v : ι → K // v ≠ 0} ↦ projPoint v.val v.property)
    fun v w c h ↦ by
      have hc : c ≠ 0 := by rintro rfl; exact v.property (by simpa using h)
      simp only [h, projPoint_smul w.property hc]) <| by
    refine ⟨fun x y h ↦ ?_, fun x ↦ ?_⟩
    · induction x with | h v hv
      induction y with | h w hw
      obtain ⟨c, -, rfl⟩ := (projPoint_eq_projPoint_iff hv hw).1 h
      exact ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨c, rfl⟩).symm
    · obtain ⟨v, hv, -, -, rfl⟩ := exists_projPoint_eq x
      exact ⟨.mk K v hv, rfl⟩

/-- The line spanned by `v` corresponds to the point with homogeneous coordinates `v`. -/
@[simp]
theorem projectivizationEquivPoints_mk (v : ι → K) (hv : v ≠ 0) :
    projectivizationEquivPoints K ι (.mk K v hv) = projPoint v hv :=
  (rfl)

/-- The point with homogeneous coordinates `v` corresponds to the line spanned by `v`. -/
@[simp]
theorem projectivizationEquivPoints_symm_projPoint (v : ι → K) (hv : v ≠ 0) :
    (projectivizationEquivPoints K ι).symm (projPoint v hv) = .mk K v hv := by
  rw [Equiv.symm_apply_eq, projectivizationEquivPoints_mk]

/-- **The inverse on a standard chart.** The line of the `K`-point of the chart `D₊(X_k)` given by
an algebra homomorphism `a` is spanned by the vector of the values `a (X_j / X_k)`. -/
theorem projectivizationEquivPoints_symm_chartPoint [DecidableEq ι] (k : ι)
    (a : Away (homogeneousSubmodule K (ι → K)) (projCoord K k) →ₐ[K] K) :
    ∃ ha : (fun j ↦ a (Away.mk _ (projCoord_mem k) 1 (projCoord K j)
        (by simpa using projCoord_mem j))) ≠ 0,
      (projectivizationEquivPoints K ι).symm (chartPoint (projToSpec K (ι → K))
        (CommAlgCat.of K (Away (homogeneousSubmodule K (ι → K)) (projCoord K k)))
          _ (awayι_projCoord_projToSpec k) a) = .mk K _ ha := by
  obtain ⟨u, hu, rfl⟩ := exists_eq_projChartEval k a
  have huk : u k ≠ 0 := hu.trans_ne one_ne_zero
  have hcoord : (fun j ↦ projChartEval u (IsUnit.mk0 _ huk) (Away.mk _ (projCoord_mem k) 1
      (projCoord K j) (by simpa using projCoord_mem j))) = u := by
    ext j
    simp [hu]
  refine ⟨by rw [hcoord]; exact Function.ne_iff.2 ⟨k, huk⟩, ?_⟩
  simp only [hcoord]
  rw [← projectivizationEquivPoints_symm_projPoint, projPoint_eq_chartPoint huk]

section Topology

variable [TopologicalSpace K] [IsTopologicalDivisionRing K]

/-- The map from lines in `K^ι` to `K`-points of `Proj (Sym_K (ι → K))` is continuous. -/
theorem continuous_projectivizationEquivPoints : Continuous (projectivizationEquivPoints K ι) :=
  Projectivization.continuous_iff.2 continuous_projPoint

/-- The map from `K`-points of `Proj (Sym_K (ι → K))` to lines in `K^ι` is continuous. -/
theorem continuous_projectivizationEquivPoints_symm :
    Continuous (projectivizationEquivPoints K ι).symm := by
  classical
  by_cases hK : T1Space K
  swap
  · -- then `K`, and with it the space of lines, is indiscrete
    have := DivisionRing.indiscreteTopology_of_not_t1Space hK
    have : IndiscreteTopology (ℙ K (ι → K)) :=
      .of_forall_inseparable <| Projectivization.isQuotientMap_mk'.surjective.forall₂.2
        fun v w ↦ (Inseparable.all v w).map Projectivization.continuous_mk'
    exact continuous_of_indiscreteTopology
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨v, hv, k, hk, rfl⟩ := exists_projPoint_eq x
  rw [projPoint_eq_chartPoint (hk.trans_ne one_ne_zero),
    ← (isOpenEmbedding_chartPoint _ _ _ _).continuousAt_iff]
  choose h₀ h using projectivizationEquivPoints_symm_chartPoint (K := K) k
  rw [show (projectivizationEquivPoints K ι).symm ∘ chartPoint _ _ _ _ =
    fun b ↦ Projectivization.mk K _ (h₀ b) from funext h]
  exact (Projectivization.continuous_mk
    (continuous_pi fun j ↦ PointTopology.continuous_eval _) h₀).continuousAt

variable (K ι) in
/-- **The `K`-points of projective space are the space of lines.** Over a topological field, the
bijection `projectivizationEquivPoints` is a homeomorphism from the space of lines in `K^ι`, with
the quotient topology, to the `K`-points of `Proj (Sym_K (ι → K))`. -/
noncomputable def projectivizationHomeomorphPoints :
    ℙ K (ι → K) ≃ₜ Points (R := K) (projToSpec K (ι → K)) where
  toEquiv := projectivizationEquivPoints K ι
  continuous_toFun := continuous_projectivizationEquivPoints
  continuous_invFun := continuous_projectivizationEquivPoints_symm

/-- The bijection underlying `projectivizationHomeomorphPoints` is `projectivizationEquivPoints`. -/
@[simp]
theorem toEquiv_projectivizationHomeomorphPoints :
    (projectivizationHomeomorphPoints K ι).toEquiv = projectivizationEquivPoints K ι :=
  (rfl)

/-- The homeomorphism `projectivizationHomeomorphPoints` is the bijection
`projectivizationEquivPoints`. -/
@[simp]
theorem coe_projectivizationHomeomorphPoints :
    ⇑(projectivizationHomeomorphPoints K ι) = projectivizationEquivPoints K ι :=
  (rfl)

/-- The inverse of `projectivizationHomeomorphPoints` is the inverse of the bijection
`projectivizationEquivPoints`. -/
@[simp]
theorem coe_projectivizationHomeomorphPoints_symm :
    ⇑(projectivizationHomeomorphPoints K ι).symm = (projectivizationEquivPoints K ι).symm :=
  (rfl)

end Topology

end Equiv

/-! ### Morphisms to projective space -/

section ToProjectivization

variable {K ι : Type u} [Field K] [Fintype ι] {X : Scheme.{u}}
  (g : X ⟶ Proj (homogeneousSubmodule K (ι → K))) {f : X ⟶ Spec (.of K)}
  (hg : g ≫ projToSpec K _ = f)

/-- The map from the `K`-points of `X` to the lines in `K^ι` given by a morphism
`g : X ⟶ Proj (Sym_K (ι → K))` over `Spec K`: it sends `x` to the line of homogeneous coordinates
of the point `g x`. -/
noncomputable def _root_.AlgebraicGeometry.Scheme.Hom.toProjectivization
    (x : Points (R := K) f) : ℙ K (ι → K) :=
  (projectivizationEquivPoints K ι).symm (map g hg x)

/-- The map to the space of lines is the map to the points of projective space followed by the
inverse of `projectivizationEquivPoints`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.toProjectivization_def :
    g.toProjectivization hg = (projectivizationEquivPoints K ι).symm ∘ map g hg :=
  (rfl)

/-- The `K`-point of the line `g.toProjectivization hg x` is `g x`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.projectivizationEquivPoints_toProjectivization
    (x : Points (R := K) f) :
    projectivizationEquivPoints K ι (g.toProjectivization hg x) = map g hg x :=
  Equiv.apply_symm_apply _ _

/-- The line of `x` is spanned by `v` exactly when `v` is a vector of homogeneous coordinates of
`g x`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.toProjectivization_eq_mk_iff {x : Points (R := K) f}
    {v : ι → K} (hv : v ≠ 0) :
    g.toProjectivization hg x = .mk K v hv ↔ map g hg x = projPoint v hv := by
  rw [← projectivizationEquivPoints_mk, ← g.projectivizationEquivPoints_toProjectivization hg,
    EmbeddingLike.apply_eq_iff_eq]

section Topology

variable [TopologicalSpace K] [IsTopologicalDivisionRing K]

/-- Over a topological field the map to the space of lines given by a morphism to projective space
is continuous. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.continuous_toProjectivization :
    Continuous (g.toProjectivization hg) := by
  by_cases hK : T1Space K
  · rw [g.toProjectivization_def]
    exact continuous_projectivizationEquivPoints_symm.comp (continuous_map g hg)
  · -- then `K`, and with it the space of lines, is indiscrete
    have := DivisionRing.indiscreteTopology_of_not_t1Space hK
    have : IndiscreteTopology (ℙ K (ι → K)) :=
      .of_forall_inseparable <| Projectivization.isQuotientMap_mk'.surjective.forall₂.2
        fun v w ↦ (Inseparable.all v w).map Projectivization.continuous_mk'
    exact continuous_of_indiscreteTopology

/-- Over a T1 topological field the map to the space of lines given by an immersion into projective
space is an embedding. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isEmbedding_toProjectivization [T1Space K]
    [IsImmersion g] : IsEmbedding (g.toProjectivization hg) := by
  rw [g.toProjectivization_def, ← coe_projectivizationHomeomorphPoints_symm]
  exact (projectivizationHomeomorphPoints K ι).symm.isEmbedding.comp (g.isEmbedding_pointsMap hg)

/-- **A closed subscheme of projective space has closed image** in the space of lines over a T1
topological field, and its points carry the subspace topology. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isClosedEmbedding_toProjectivization
    [T1Space K] [IsClosedImmersion g] :
    IsClosedEmbedding (g.toProjectivization hg) := by
  rw [g.toProjectivization_def, ← coe_projectivizationHomeomorphPoints_symm]
  exact (projectivizationHomeomorphPoints K ι).symm.isClosedEmbedding.comp
    (isClosedEmbedding_of_isClosedImmersion g hg)

end Topology

end ToProjectivization

end TauCeti.SchemePointTopology
