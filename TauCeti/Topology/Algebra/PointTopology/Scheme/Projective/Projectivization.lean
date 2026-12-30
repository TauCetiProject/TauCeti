/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Immersion
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Projective.Space
import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Transport
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Topology.Algebra.Field
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.ProjectiveMap
import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Smooth

/-!
# The points of projective space and the projectivization

Let `K` be a complete nontrivially normed field, such as `ℂ`. Projective space over `K` is
represented in two ways: as the scheme `ℙⁿ_K = Proj (Sym_K K^{n+1})`, whose `K`-points are an
analytic manifold because the scheme is smooth
(`TauCeti.SchemePointTopology.instChartedSpacePoints`), and as the space `ℙ K (Fin (n + 1) → K)` of
lines in `K^{n+1}`, with its standard affine charts (`Projectivization.instChartedSpace`).
Homogeneous coordinates identify them: the line spanned by `v` corresponds to the point
`TauCeti.SchemePointTopology.projPoint v`. This file proves that this bijection is an analytic
diffeomorphism, over `ℂ` a biholomorphism. Its inverse, followed by the inverse of
`TauCeti.ComplexProjectiveSpace.diffeomorphProjectivization`, is a biholomorphism of `ℙⁿ_ℂ(ℂ)`
with `ℂℙⁿ` as a quotient of the sphere. Over any topological field the bijection is a
homeomorphism.

The map from lines to points is analytic because homogeneous polynomials are analytic functions of
the coordinate vector. Its inverse is analytic because, on the points of the standard chart
`D₊(X_k)`, it is given by the regular functions `X_j / X_k`.

Consequently a morphism `g : X ⟶ ℙⁿ_K` of smooth schemes gives an analytic map
`X(K) → ℙ K (Fin (n + 1) → K)`. If `g` is a closed immersion this is a closed embedding with
injective differential. In characteristic zero its image is then a closed analytic submanifold of
projective space, a complex submanifold over `ℂ`.

## Main definitions

* `TauCeti.SchemePointTopology.projectivizationEquivPoints`: the bijection of
  `ℙ K (ι → K)` with the `K`-points of `Proj (Sym_K (ι → K))`, over any field.
* `TauCeti.SchemePointTopology.projectivizationHomeomorphPoints`: it is a homeomorphism over a
  topological field.
* `TauCeti.SchemePointTopology.projectivizationDiffeomorphPoints`: for `ι = Fin (n + 1)` it is an
  analytic diffeomorphism.
* `TauCeti.SchemePointTopology.toProjectivization`: the map `X(K) → ℙ K (ι → K)` of a
  morphism `X ⟶ Proj (Sym_K (ι → K))`.

## Main results

* `TauCeti.SchemePointTopology.projectivizationEquivPoints_symm_chartPoint`: on the standard chart
  `D₊(X_k)` the line of a point is spanned by the values of the functions `X_j / X_k`.
* `TauCeti.SchemePointTopology.injective_mfderiv_toProjectivization`,
  `TauCeti.SchemePointTopology.isClosedEmbedding_toProjectivization`,
  `TauCeti.SchemePointTopology.isSmoothEmbedding_toProjectivization`: the map to projective space of
  a formally unramified morphism has injective differential, that of a closed immersion is a closed
  embedding, and that of an immersion is, in characteristic zero, an analytic embedding.
* `TauCeti.SchemePointTopology.isMAnalyticSubmanifold_range_toProjectivization`: in
  characteristic zero the points of a smooth subscheme of projective space are an analytic
  submanifold.

## References

* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956), §2.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII, §§1–3.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Manifold Topology

open TauCeti.SymmetricAlgebra

open scoped ContDiff LinearAlgebra.Projectivization TauCeti.PointTopology
  TauCeti.SchemePointTopology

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
    have : IndiscreteTopology (ℙ K (ι → K)) := .of_forall_inseparable fun x y ↦ by
      induction x with | h v hv
      induction y with | h w hw
      exact (Inseparable.all (⟨v, hv⟩ : {v : ι → K // v ≠ 0}) ⟨w, hw⟩).map
        Projectivization.continuous_mk'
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

section Diffeomorph

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {n : ℕ}

/-- The map from lines in `K^{n+1}` to `K`-points of `ℙⁿ_K` is analytic. -/
theorem contMDiff_projectivizationEquivPoints :
    ContMDiff 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) ω (projectivizationEquivPoints K (Fin (n + 1))) := by
  intro x
  obtain ⟨F, hF, hFx⟩ := Projectivization.exists_contMDiffAt_eventually_eq_mk
    (contMDiffAt_id (I := 𝓘(K, Fin n → K)) (n := ω) (x := x))
  rw [contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm]
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt] at hF
  refine isAnalyticFamilyAt_of_eventually_eq_projPoint hF.analyticAt ?_
  have hc := continuousAt_extChartAt_symm (I := 𝓘(K, Fin n → K)) x
  rw [ContinuousAt, extChartAt_to_inv] at hc
  filter_upwards [hc.eventually hFx] with z ⟨hz, h⟩
  exact ⟨hz, (congrArg _ h).trans (projectivizationEquivPoints_mk _ hz)⟩

/-- The map from `K`-points of `ℙⁿ_K` to lines in `K^{n+1}` is analytic. -/
theorem contMDiff_projectivizationEquivPoints_symm :
    ContMDiff 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) ω
      (projectivizationEquivPoints K (Fin (n + 1))).symm := by
  intro x
  obtain ⟨v, hv, k, hk, rfl⟩ := exists_projPoint_eq x
  let A := Away (homogeneousSubmodule K (Fin (n + 1) → K)) (projCoord K k)
  let i := Proj.awayι (homogeneousSubmodule K (Fin (n + 1) → K)) (projCoord K k) (projCoord_mem k)
    one_pos
  have hi : i ≫ projToSpec K (Fin (n + 1) → K) = Spec.algebraMap K A :=
    awayι_projCoord_projToSpec k
  have : SmoothOfRelativeDimension n (Spec.algebraMap K A) := by
    have h : SmoothOfRelativeDimension (0 + n) (i ≫ projToSpec K (Fin (n + 1) → K)) :=
      inferInstance
    rwa [zero_add, hi] at h
  -- the chart `D₊(X_k)` is a local diffeomorphism on points
  have hloc := isLocalDiffeomorph_map_of_etale (K := K) (n := n) i hi
  rw [projPoint_eq_chartPoint (hk.trans_ne one_ne_zero),
    chartPoint_eq_map_comp_homEquivAlgHom_symm, Function.comp_apply,
    ← (hloc _).contMDiffAt_comp_iff le_rfl]
  -- and there the inverse is given by the homogeneous coordinates `X_j / X_k`
  refine Projectivization.contMDiffAt_of_eventually_eq_mk (contMDiffAt_pi_module_iff.2 fun j ↦
    (contMDiff_homEquivAlgHom_apply (Away.mk _ (projCoord_mem k) 1 (projCoord K j)
      (by simpa using projCoord_mem j))).contMDiffAt) (.of_forall fun y ↦ ?_)
  obtain ⟨b, rfl⟩ := Spec.homEquivAlgHom.symm.surjective y
  have h := projectivizationEquivPoints_symm_chartPoint k b
  rw [chartPoint_eq_map_comp_homEquivAlgHom_symm] at h
  simpa only [Equiv.apply_symm_apply, Function.comp_apply] using h

variable (K n) in
/-- **The points of projective space are the projectivization.** Over a complete nontrivially normed
field `K`, homogeneous coordinates are an analytic diffeomorphism of the manifold
`ℙ K (Fin (n + 1) → K)` of lines in `K^{n+1}` with the manifold of `K`-points of the scheme
`ℙⁿ_K = Proj (Sym_K K^{n+1})`. For `K = ℂ` it is a biholomorphism. -/
noncomputable def projectivizationDiffeomorphPoints :
    ℙ K (Fin (n + 1) → K) ≃ₘ^ω⟮𝓘(K, Fin n → K), 𝓘(K, Fin n → K)⟯
      Points (R := K) (projToSpec K (Fin (n + 1) → K)) where
  toEquiv := projectivizationEquivPoints K (Fin (n + 1))
  contMDiff_toFun := contMDiff_projectivizationEquivPoints
  contMDiff_invFun := contMDiff_projectivizationEquivPoints_symm

/-- The diffeomorphism `projectivizationDiffeomorphPoints` is the bijection
`projectivizationEquivPoints`. -/
@[simp]
theorem coe_projectivizationDiffeomorphPoints :
    ⇑(projectivizationDiffeomorphPoints K n) = projectivizationEquivPoints K (Fin (n + 1)) :=
  (rfl)

/-- The inverse of `projectivizationDiffeomorphPoints` is the inverse of the bijection
`projectivizationEquivPoints`. -/
@[simp]
theorem coe_projectivizationDiffeomorphPoints_symm :
    ⇑(projectivizationDiffeomorphPoints K n).symm =
      (projectivizationEquivPoints K (Fin (n + 1))).symm :=
  (rfl)

end Diffeomorph

/-! ### Morphisms to projective space -/

section ToProjectivization

section Field

variable {K ι : Type u} [Field K] [Fintype ι] {X : Scheme.{u}} {f : X ⟶ Spec (.of K)}

/-- The map from the `K`-points of `X` to the lines in `K^ι` given by a morphism
`g : X ⟶ Proj (Sym_K (ι → K))` over `Spec K`: it sends `x` to the line of homogeneous coordinates
of the point `g x`. -/
noncomputable def toProjectivization
    (g : X ⟶ Proj (homogeneousSubmodule K (ι → K))) (hg : g ≫ projToSpec K _ = f)
    (x : Points (R := K) f) : ℙ K (ι → K) :=
  (projectivizationEquivPoints K ι).symm (map g hg x)

variable (g : X ⟶ Proj (homogeneousSubmodule K (ι → K)))
  (hg : g ≫ projToSpec K _ = f)

/-- The map to the space of lines is the map to the points of projective space followed by the
inverse of `projectivizationEquivPoints`. -/
theorem toProjectivization_def :
    toProjectivization g hg = (projectivizationEquivPoints K ι).symm ∘ map g hg :=
  (rfl)

/-- The `K`-point of the line `toProjectivization g hg x` is `g x`. -/
@[simp]
theorem projectivizationEquivPoints_toProjectivization (x : Points (R := K) f) :
    projectivizationEquivPoints K ι (toProjectivization g hg x) = map g hg x :=
  Equiv.apply_symm_apply _ _

/-- The line of `x` is spanned by `v` exactly when `v` is a vector of homogeneous coordinates of
`g x`. -/
theorem toProjectivization_eq_mk_iff {x : Points (R := K) f} {v : ι → K} (hv : v ≠ 0) :
    toProjectivization g hg x = .mk K v hv ↔ map g hg x = projPoint v hv := by
  rw [← projectivizationEquivPoints_mk, ← projectivizationEquivPoints_toProjectivization g hg,
    EmbeddingLike.apply_eq_iff_eq]

/-- **A closed subscheme of projective space has closed image** in the space of lines, and its
points carry the subspace topology. -/
theorem isClosedEmbedding_toProjectivization [TopologicalSpace K] [IsTopologicalDivisionRing K]
    [T1Space K] [IsClosedImmersion g] : IsClosedEmbedding (toProjectivization g hg) :=
  (projectivizationHomeomorphPoints K ι).symm.isClosedEmbedding.comp
    (isClosedEmbedding_of_isClosedImmersion g hg)

end Field

section Complete

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {m n : ℕ} {X : Scheme.{0}}
  {f : X ⟶ Spec (.of K)} (g : X ⟶ Proj (homogeneousSubmodule K (Fin (n + 1) → K)))
  (hg : g ≫ projToSpec K _ = f) [SmoothOfRelativeDimension m f]

/-- The map to the space of lines given by a morphism from a smooth scheme to projective space is
analytic. -/
theorem contMDiff_toProjectivization :
    ContMDiff 𝓘(K, Fin m → K) 𝓘(K, Fin n → K) ω (toProjectivization g hg) :=
  contMDiff_projectivizationEquivPoints_symm.comp (contMDiff_map g hg)

/-- A formally unramified morphism from a smooth scheme to projective space, for instance an
immersion, gives a map to the space of lines with injective derivative at every point. -/
theorem injective_mfderiv_toProjectivization [FormallyUnramified g] (x : Points (R := K) f) :
    Function.Injective (mfderiv 𝓘(K, Fin m → K) 𝓘(K, Fin n → K) (toProjectivization g hg) x) := by
  rw [toProjectivization_def, ← coe_projectivizationDiffeomorphPoints_symm]
  exact ((projectivizationDiffeomorphPoints K n).symm.mfderiv_diffeomorph_comp_injective_iff
    (by simp)).2 (injective_mfderiv_map g hg x)

end Complete

section CharZero

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] {m n : ℕ}
  {X : Scheme.{0}} {f : X ⟶ Spec (.of K)}
  [SmoothOfRelativeDimension m f] (g : X ⟶ Proj (homogeneousSubmodule K (Fin (n + 1) → K)))
  (hg : g ≫ projToSpec K _ = f) [IsImmersion g]

/-- **Smooth subschemes of projective space are analytically embedded.** In characteristic zero, an
immersion of a smooth scheme into `ℙⁿ_K` gives an analytic embedding of its manifold of points in
the space of lines in `K^{n+1}`. -/
theorem isSmoothEmbedding_toProjectivization :
    Manifold.IsSmoothEmbedding 𝓘(K, Fin m → K) 𝓘(K, Fin n → K) ω (toProjectivization g hg) :=
  isSmoothEmbedding_diffeomorph_comp (isSmoothEmbedding_map_of_isImmersion g hg)
    (projectivizationDiffeomorphPoints K n).symm

/-- **The points of a smooth projective scheme are a submanifold of projective space.** In
characteristic zero, the image of `X(K)`, if nonempty, under an immersion `X ⟶ ℙⁿ_K` is an analytic
submanifold of the space of lines in `K^{n+1}`, of the dimension of `X`. For a closed immersion it
is closed, by `isClosedEmbedding_toProjectivization`. -/
theorem isMAnalyticSubmanifold_range_toProjectivization [Nonempty (Points (R := K) f)] :
    IsMAnalyticSubmanifold 𝓘(K, Fin n → K) (.refl K _) m (Set.range (toProjectivization g hg)) :=
  (isSmoothEmbedding_toProjectivization g hg).isMAnalyticSubmanifold_range (.refl K _) _

end CharZero

end ToProjectivization

end TauCeti.SchemePointTopology
