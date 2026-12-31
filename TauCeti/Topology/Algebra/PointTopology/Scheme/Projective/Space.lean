/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.HomogeneousCoordinates
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
import TauCeti.RingTheory.Ideal.Span.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring
public import TauCeti.Topology.Algebra.Field

/-!
# Points of projective space in homogeneous coordinates

Let `K` be a field and `ι` a finite type. The projective space `ℙ(K^ι)` is the projective
spectrum `Proj (Sym_K (ι → K))`, with the homogeneous coordinates `X_i` of
`TauCeti.projCoord`. A nonzero vector `v : ι → K` gives the `K`-point
`TauCeti.SchemePointTopology.projPoint v` with homogeneous coordinates `v`, the morphism
`Spec K ⟶ Proj (Sym_K (ι → K))` of Mathlib's `AlgebraicGeometry.Proj.fromOfGlobalSections` for
the evaluation `X_i ↦ v i`. Every `K`-point has this form, and two nonzero vectors give the same
point exactly when they are proportional.

For a topological field `K`, with the chart topology `TauCeti.SchemePointTopology.topology` on
the points, `v ↦ projPoint v` is continuous on the nonzero vectors: on the standard chart
`D₊(X_k)` it is the chart map applied to the evaluation `X_i / X_k ↦ v i / v k`. So
`ℙ(K^ι)(K)` is a continuous image of the nonzero vectors of `K^ι`.

Over a nonarchimedean local field `K` every point has homogeneous coordinates in the valuation
ring with one coordinate equal to `1`: divide by a coordinate of largest valuation. These
coordinate vectors form a compact set, so `ℙ(K^ι)(K)` is compact. This is the projective case
of the compactness of the points of a proper scheme over a local field. The same normalization
argument applies over a lifted proper normed field, in particular over the complex numbers.

## Main declarations

* `TauCeti.SchemePointTopology.projPoint`: the `K`-point with given homogeneous coordinates.
* `TauCeti.SchemePointTopology.projPoint_eq_projPoint_iff`: two coordinate vectors give the
  same point exactly when they are proportional.
* `TauCeti.SchemePointTopology.exists_projPoint_eq`: every `K`-point has homogeneous
  coordinates, which may be chosen with a coordinate equal to `1`.
* `TauCeti.SchemePointTopology.continuous_projPoint`: over a topological field, the point
  depends continuously on its nonzero coordinate vector.
* `TauCeti.SchemePointTopology.compactSpace_points_projToSpec_of_isNonarchimedeanLocalField`:
  over a nonarchimedean local field `K`, the `K`-points of `Proj (Sym_K (ι → K))` form a compact
  space.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  proof of Prop. 4.4, p. 11, and Cor. 5.6, p. 16.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization TauCeti.SymmetricAlgebra
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {K : Type u} [Field K] {ι : Type u}

section Coordinates

variable [Fintype ι]

section Points

variable [DecidableEq ι] in
/-- The morphism `Spec K ⟶ ℙ(K^ι)` with homogeneous coordinates `v` is the chart `D₊(X_k)`
applied to the evaluation at `v`, for any `k` with `v k ≠ 0`. -/
private theorem fromOfGlobalSections_projEval_eq {v : ι → K} {k : ι} (hk : v k ≠ 0) :
    Proj.fromOfGlobalSections (homogeneousSubmodule K (ι → K))
        ((Scheme.ΓSpecIso (.of K)).inv.hom.comp (projEval v : _ →+* K))
        (by exact map_irrelevant_comp_projEval_eq_top _ fun h ↦ hk (congrFun h k)) =
      Spec.map (CommRingCat.ofHom (projChartEval v (IsUnit.mk0 _ hk)).toRingHom) ≫
        Proj.awayι (homogeneousSubmodule K (ι → K)) (projCoord K k) (projCoord_mem k) one_pos := by
  rw [projChartEval_toRingHom]
  have hv : v ≠ 0 := Function.ne_iff.mpr ⟨k, hk⟩
  exact Proj.fromOfGlobalSections_Spec_eq_awayLift _
    (map_irrelevant_projEval_eq_top (v := v) (span_range_eq_top_of_ne_zero hv))
    one_pos (projCoord_mem k) _

/-- The `K`-point of `ℙ(K^ι) = Proj (Sym_K (ι → K))` with homogeneous coordinates `v ≠ 0`: the
morphism `Spec K ⟶ ℙ(K^ι)` of `Proj.fromOfGlobalSections` for the evaluation `X_i ↦ v i`. -/
noncomputable def projPoint (v : ι → K) (hv : v ≠ 0) : Points (R := K) (projToSpec K (ι → K)) :=
  ⟨Proj.fromOfGlobalSections (homogeneousSubmodule K (ι → K))
      ((Scheme.ΓSpecIso (.of K)).inv.hom.comp (projEval v : _ →+* K))
      (by exact map_irrelevant_comp_projEval_eq_top _ hv), by
    classical
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    have h := (chartPoint (projToSpec K (ι → K))
      (CommAlgCat.of K (Away (homogeneousSubmodule K (ι → K)) (projCoord K k)))
      _ (awayι_projCoord_projToSpec k) (projChartEval v (IsUnit.mk0 _ hk))).property
    rw [chartPoint_val] at h
    rw [fromOfGlobalSections_projEval_eq hk]
    exact h⟩

/-- The underlying morphism of `projPoint v` is `Proj.fromOfGlobalSections` of the evaluation
at `v`. -/
theorem projPoint_val (v : ι → K) (hv : v ≠ 0) :
    (projPoint v hv).val = Proj.fromOfGlobalSections (homogeneousSubmodule K (ι → K))
      ((Scheme.ΓSpecIso (.of K)).inv.hom.comp (projEval v : _ →+* K))
      (by exact map_irrelevant_comp_projEval_eq_top _ hv) :=
  (rfl)

/-- **Homogeneous coordinates are defined up to a scalar.** Rescaling the coordinates by a
nonzero scalar does not change the point. -/
theorem projPoint_smul {v : ι → K} (hv : v ≠ 0) {c : K} (hc : c ≠ 0) :
    projPoint (c • v) (smul_ne_zero hc hv) = projPoint v hv :=
  Subtype.ext <| TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling _ _ _
    (Units.map (Scheme.ΓSpecIso (.of K)).inv.hom.toMonoidHom (Units.mk0 c hc))
    (fun n a ha ↦ by simp [projEval_smul_of_mem c v ha]) _

section StandardChart

variable [DecidableEq ι]

/-- On the standard chart `D₊(X_k)`, the point with homogeneous coordinates `v` is the chart
applied to the evaluation `X_i / X_k ↦ v i / v k`. -/
theorem projPoint_eq_chartPoint {v : ι → K} {k : ι} (hk : v k ≠ 0) :
    projPoint v (Function.ne_iff.mpr ⟨k, hk⟩) = chartPoint (projToSpec K (ι → K))
      (CommAlgCat.of K (Away (homogeneousSubmodule K (ι → K)) (projCoord K k)))
      _ (awayι_projCoord_projToSpec k) (projChartEval v (IsUnit.mk0 _ hk)) :=
  Subtype.ext <| by
    rw [chartPoint_val, projPoint_val]
    exact fromOfGlobalSections_projEval_eq hk

/-- The point with homogeneous coordinates `v` pulls the standard chart `D₊(X_k)` back to the
basic open of `v k` in `Spec K`. -/
theorem projPoint_preimage_basicOpen (v : ι → K) (hv : v ≠ 0) (k : ι) :
    (projPoint v hv).val ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule K (ι → K)) (projCoord K k) =
      (Spec (.of K)).basicOpen ((Scheme.ΓSpecIso (.of K)).inv.hom (v k)) := by
  rw [projPoint_val, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos (projCoord_mem k),
    RingHom.comp_apply, RingHom.coe_coe, projEval_projCoord]

/-- The point with homogeneous coordinates `v` lies on the standard chart `D₊(X_k)` exactly when
`v k ≠ 0`. -/
theorem projPoint_mem_basicOpen_iff (v : ι → K) (hv : v ≠ 0) (k : ι) :
    (projPoint v hv).val (IsLocalRing.closedPoint K) ∈
        Proj.basicOpen (homogeneousSubmodule K (ι → K)) (projCoord K k) ↔ v k ≠ 0 := by
  rw [← Scheme.Hom.mem_preimage (projPoint v hv).val (x := IsLocalRing.closedPoint K),
    projPoint_preimage_basicOpen]
  by_cases hk : v k = 0
  · rw [hk, map_zero, Scheme.basicOpen_zero]
    exact iff_of_false id (not_not_intro rfl)
  · rw [Scheme.basicOpen_of_isUnit _ ((IsUnit.mk0 _ hk).map _)]
    exact iff_of_true trivial hk

end StandardChart

/-- **Homogeneous coordinates are unique up to a scalar.** Two nonzero coordinate vectors give
the same point exactly when they are proportional. -/
theorem projPoint_eq_projPoint_iff {v w : ι → K} (hv : v ≠ 0) (hw : w ≠ 0) :
    projPoint v hv = projPoint w hw ↔ ∃ c : K, c ≠ 0 ∧ w = c • v := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    -- The point lies on the chart `D₊(X_k)`, so `w k ≠ 0` as well.
    have hwk : w k ≠ 0 := by
      rw [← projPoint_mem_basicOpen_iff w hw k, ← h]
      exact (projPoint_mem_basicOpen_iff v hv k).2 hk
    rw [projPoint_eq_chartPoint hk, projPoint_eq_chartPoint hwk] at h
    have hα := chartPoint_injective _ _ _ _ h
    refine ⟨w k / v k, div_ne_zero hwk hk, funext fun i ↦ ?_⟩
    -- Compare the two evaluations at the chart coordinate `X_i / X_k`.
    have hi := congrArg (· (Away.mk _ (projCoord_mem k) 1 (projCoord K i)
      (by simpa using projCoord_mem i))) hα
    simp only [projChartEval_awayMk, projEval_projCoord, pow_one, Ring.inverse_eq_inv,
      ← div_eq_mul_inv] at hi
    rw [div_eq_div_iff hk hwk] at hi
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
    linear_combination -hi
  · rintro ⟨c, hc, rfl⟩
    exact (projPoint_smul hv hc).symm

/-- **Every point has homogeneous coordinates.** Every `K`-point of `ℙ(K^ι)` is `projPoint v` for
a coordinate vector `v` with some coordinate equal to `1`. -/
theorem exists_projPoint_eq (x : Points (R := K) (projToSpec K (ι → K))) :
    ∃ (v : ι → K) (hv : v ≠ 0) (k : ι), v k = 1 ∧ projPoint v hv = x := by
  classical
  have hspan : Submodule.span K (Set.range fun i : ι ↦ (Pi.single i 1 : ι → K)) = ⊤ := by
    simpa only [← Pi.basisFun_apply] using (Pi.basisFun K ι).span_eq
  have hx : x.val (IsLocalRing.closedPoint K) ∈
      ⨆ i, Proj.basicOpen (homogeneousSubmodule K (ι → K)) (projCoord K i) := by
    rw [show (⨆ i, Proj.basicOpen (homogeneousSubmodule K (ι → K)) (projCoord K i)) = ⊤ by
      simpa only [projCoord_def] using iSup_basicOpen_ι_eq_top K (ι → K) _ hspan]
    trivial
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  rw [← Proj.opensRange_awayι _ _ (projCoord_mem k) one_pos] at hk
  obtain ⟨α, rfl⟩ := (mem_range_chartPoint_iff_closedPoint (projToSpec K (ι → K))
    (CommAlgCat.of K (Away (homogeneousSubmodule K (ι → K)) (projCoord K k))) _
    (awayι_projCoord_projToSpec k) x).2 hk
  obtain ⟨v, hk1, rfl⟩ := exists_eq_projChartEval k α
  have hk0 : v k ≠ 0 := hk1.trans_ne one_ne_zero
  exact ⟨v, Function.ne_iff.mpr ⟨k, hk0⟩, k, hk1, projPoint_eq_chartPoint hk0⟩

end Points

section Topology

/-- A homogeneous polynomial depends continuously on the coordinate vector at which it is
evaluated. -/
theorem continuous_projEval {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] (s : _root_.SymmetricAlgebra R (ι → R)) :
    Continuous fun v : ι → R ↦ projEval v s := by
  induction s using _root_.SymmetricAlgebra.induction with
  | algebraMap r => simpa only [AlgHom.commutes] using continuous_const
  | ι m =>
    simp only [projEval_ι]
    fun_prop
  | mul a b ha hb =>
    simp only [map_mul]
    exact ha.mul hb
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb

variable [TopologicalSpace K] [IsTopologicalDivisionRing K]

variable [DecidableEq ι] in
/-- On the coordinate vectors with `v k ≠ 0`, the chart evaluation `X_i / X_k ↦ v i / v k`
depends continuously on `v`. -/
theorem continuous_projChartEval (k : ι) :
    Continuous fun v : {v : ι → K // v k ≠ 0} ↦
      projChartEval v.val (IsUnit.mk0 _ v.property) := by
  refine PointTopology.continuous_iff.2 fun z ↦ ?_
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ (projCoord_mem k) z
  simp only [projChartEval_awayMk, Ring.inverse_eq_inv, ← div_eq_mul_inv]
  exact ((continuous_projEval a).comp continuous_subtypeVal).div
    (((continuous_apply k).comp continuous_subtypeVal).pow n) fun v ↦ pow_ne_zero n v.property

/-- **Homogeneous coordinates are continuous.** Over a topological field, the point with
homogeneous coordinates `v` depends continuously on the nonzero vector `v`, for the chart
topology on the points of `ℙ(K^ι)`. -/
theorem continuous_projPoint :
    Continuous fun v : {v : ι → K // v ≠ 0} ↦ projPoint v.val v.property := by
  classical
  have hchart (k : ι) : ContinuousOn
      (fun v : {v : ι → K // v ≠ 0} ↦ projPoint v.val v.property) {v | v.val k ≠ 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hw : Continuous fun w : {v : {v : ι → K // v ≠ 0} | v.val k ≠ 0} ↦
        (⟨w.val.val, w.property⟩ : {v : ι → K // v k ≠ 0}) :=
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    have h1 := continuous_chartPoint (R := K) (projToSpec K (ι → K))
      (CommAlgCat.of K (Away (homogeneousSubmodule K (ι → K)) (projCoord K k))) _
      (awayι_projCoord_projToSpec k)
    exact (h1.comp ((continuous_projChartEval k).comp hw)).congr fun w ↦
      (projPoint_eq_chartPoint w.property).symm
  by_cases h : T1Space K
  · refine continuous_of_cover_nhds (s := fun k : ι ↦ {v : {v : ι → K // v ≠ 0} | v.val k ≠ 0})
      (fun v ↦ ?_) hchart
    obtain ⟨k, hk⟩ := Function.ne_iff.mp v.property
    exact ⟨k, (isOpen_compl_singleton.preimage
      ((continuous_apply k).comp continuous_subtypeVal)).mem_nhds hk⟩
  have := DivisionRing.indiscreteTopology_of_not_t1Space h
  -- The all-ones vector lies in every chart, so specialization passes between charts.
  refine continuous_iff_continuousAt.2 fun v ↦
    Tendsto.specializes tendsto_const_nhds fun w ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp v.property
  obtain ⟨j, hj⟩ := Function.ne_iff.mp w.property
  let e : {v : ι → K // v ≠ 0} := ⟨fun _ ↦ 1, Function.ne_iff.mpr ⟨i, one_ne_zero⟩⟩
  exact ((Inseparable.all w e).specializes.map_of_continuousOn (hchart j) hj one_ne_zero).trans
    ((Inseparable.all e v).specializes.map_of_continuousOn (hchart i) one_ne_zero hi)

/-- A compact set of nonzero homogeneous coordinates covering the projective points makes
those points compact. -/
theorem compactSpace_points_projToSpec_of_compact_coordinates (S : Set (ι → K))
    (hS : IsCompact S) (hS0 : S ⊆ {v | v ≠ 0})
    (hSc : ∀ x : Points (R := K) (projToSpec K (ι → K)),
      ∃ v : {v : ι → K // v ≠ 0}, v.val ∈ S ∧ projPoint v.val v.property = x) :
    CompactSpace (Points (R := K) (projToSpec K (ι → K))) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let g : S → {v : ι → K // v ≠ 0} := Set.inclusion hS0
  have hg : Continuous g := continuous_inclusion hS0
  let f : S → Points (R := K) (projToSpec K (ι → K)) :=
    (fun v : {v : ι → K // v ≠ 0} ↦ projPoint v.val v.property) ∘ g
  have hf : Continuous f := continuous_projPoint.comp hg
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨v, hv, hx⟩ := hSc x
    exact ⟨⟨v.val, hv⟩, hx⟩
  exact hsurj.compactSpace hf

omit [Fintype ι] in
/-- A compact coordinate set containing every vector after normalization at some
nonzero coordinate makes the projective points compact. -/
theorem compactSpace_points_projToSpec_of_compact_normalization [Finite ι] (B : Set K)
    (hB : IsCompact B)
    (h : ∀ v : ι → K, v ≠ 0 → ∃ k, v k ≠ 0 ∧ ∀ i, v i / v k ∈ B) :
    CompactSpace (Points (R := K) (projToSpec K (ι → K))) := by
  classical
  have := Fintype.ofFinite ι
  let S : Set (ι → K) := ⋃ k, Set.univ.pi (fun i ↦ if i = k then {1} else B)
  have hS : IsCompact S := isCompact_iUnion fun k ↦
    isCompact_univ_pi fun i ↦ by
      split_ifs
      · exact isCompact_singleton
      · exact hB
  have hS0 : S ⊆ {v | v ≠ 0} := by
    intro v hv
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    have hk' : v k = 1 := by simpa using (hk k (Set.mem_univ _))
    intro hv0
    exact zero_ne_one (by simpa only [hv0, Pi.zero_apply] using hk')
  refine compactSpace_points_projToSpec_of_compact_coordinates S hS hS0 fun x ↦ ?_
  obtain ⟨v, hv, -, -, rfl⟩ := exists_projPoint_eq x
  obtain ⟨k, hk, hBv⟩ := h v hv
  have hc : (v k)⁻¹ ≠ 0 := inv_ne_zero hk
  refine ⟨⟨(v k)⁻¹ • v, smul_ne_zero hc hv⟩, Set.mem_iUnion.mpr ⟨k, ?_⟩,
    projPoint_smul hv hc⟩
  intro i _
  by_cases hi : i = k
  · subst i
    simp [hk]
  · simpa [hi, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using hBv i

end Topology

end Coordinates

section Reindex

variable {K : Type u} [CommRing K] [TopologicalSpace K]

/-- Compactness of projective points is unchanged by reindexing the coordinates. -/
theorem compactSpace_points_projToSpec_of_equiv {ι : Type} {ι' : Type u} (e : ι ≃ ι')
    [CompactSpace (Points (R := K) (projToSpec K (ι' → K)))] :
    CompactSpace (Points (R := K) (projToSpec K (ι → K))) := by
  let l := LinearEquiv.piCongrLeft K (fun _ : ι' ↦ K) e
  let g := (Proj.symmetricAlgebraMapIso K l).hom
  have hg : g ≫ projToSpec K (ι → K) = projToSpec K (ι' → K) :=
    Proj.symmetricAlgebraMapIso_hom_projToSpec K l
  have hc : Continuous (map (R := K) g hg) := by
    refine (continuous_iff _ _).2 fun A i hi _ ↦ ?_
    have he : map (R := K) g hg ∘ chartPoint _ A i hi =
        chartPoint _ A (i ≫ g) (by rw [Category.assoc, hg, hi]) :=
      funext (map_chartPoint g hg A i hi)
    rw [he]
    exact continuous_chartPoint _ A (i ≫ g) _
  apply Function.Surjective.compactSpace hc
  intro x
  rw [← Set.mem_range, mem_range_map_iff]
  exact Set.subset_range_of_surjective (ConcreteCategory.bijective_of_isIso g.base).surjective _

end Reindex

section LocalField

open ValuativeRel

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Projective space over a nonarchimedean local field is compact.** For a nonarchimedean local
field `K`, the `K`-points of `ℙ(K^ι) = Proj (Sym_K (ι → K))` form a compact space for the chart
topology. -/
instance compactSpace_points_projToSpec_of_isNonarchimedeanLocalField [Finite ι] :
    CompactSpace (Points (R := K) (projToSpec K (ι → K))) := by
  classical
  have := Fintype.ofFinite ι
  refine compactSpace_points_projToSpec_of_compact_normalization
    {x | valuation K x ≤ 1} (IsNonarchimedeanLocalField.isCompact_closedBall K 1) fun v hv ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  obtain ⟨k, -, hvk, hdiv⟩ := (valuation K).valuationSubring.exists_ne_zero_and_div_mem
    (s := Finset.univ) (g := v) ⟨i₀, Finset.mem_univ _, hi₀⟩
  exact ⟨k, hvk, fun i ↦
    (Valuation.mem_valuationSubring_iff _ _).1 (hdiv i (Finset.mem_univ _))⟩

end LocalField

section NormedField

/-- The projective space of a finite coordinate type over a lifted proper normed field is
compact. Normalize by a coordinate of largest norm. -/
theorem compactSpace_points_projToSpec_ulift_normedField {L : Type} [NormedField L]
    [ProperSpace L] {ι : Type u} [Finite ι] :
    CompactSpace (Points (R := ULift.{u} L) (projToSpec (ULift.{u} L) (ι → ULift.{u} L))) := by
  classical
  have := Fintype.ofFinite ι
  let B := (ULift.down : ULift.{u} L → L) ⁻¹' Metric.closedBall 0 1
  have hB : IsCompact B :=
    Homeomorph.ulift.isCompact_preimage.mpr (isCompact_closedBall _ _)
  apply compactSpace_points_projToSpec_of_compact_normalization B hB
  intro v hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j : ι ↦ ‖(v j).down‖)
    ⟨i, Finset.mem_univ _⟩
  have hk0 : v k ≠ 0 := by
    intro h
    have hi' : ‖(v i).down‖ ≤ 0 := by
      simpa only [h, ULift.zero_down, norm_zero] using hk i (Finset.mem_univ _)
    apply hi
    apply ULift.ext
    simpa only [Pi.zero_apply, ULift.zero_down] using
      (norm_eq_zero.mp (le_antisymm hi' (norm_nonneg _)))
  refine ⟨k, hk0, fun j ↦ ?_⟩
  simp only [B, Set.mem_preimage, ULift.div_down, Metric.mem_closedBall, dist_zero_right, norm_div]
  exact (div_le_one (norm_pos_iff.mpr (fun h ↦ hk0 (ULift.ext h)))).mpr
    (hk j (Finset.mem_univ _))

/-- Compactness for complex projective points with an arbitrary finite coordinate type. -/
instance compactSpace_points_projToSpec_complex {ι : Type} [Finite ι] :
    CompactSpace (Points (R := ULift.{u} ℂ) (projToSpec (ULift.{u} ℂ) (ι → ULift.{u} ℂ))) := by
  classical
  have : CompactSpace (Points (R := ULift.{u} ℂ)
      (projToSpec (ULift.{u} ℂ) (ULift.{u} ι → ULift.{u} ℂ))) :=
    compactSpace_points_projToSpec_ulift_normedField
  exact compactSpace_points_projToSpec_of_equiv (K := ULift.{u} ℂ)
    (Equiv.ulift.symm : ι ≃ ULift.{u} ι)

end NormedField

end TauCeti.SchemePointTopology
