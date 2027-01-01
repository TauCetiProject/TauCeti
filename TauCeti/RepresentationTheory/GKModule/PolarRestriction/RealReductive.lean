/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
public import TauCeti.Geometry.Lie.RealReductive.Basic
public import TauCeti.RepresentationTheory.GKModule.PolarRestriction
import TauCeti.Geometry.Lie.RealReductive.MaximalAbelian
import TauCeti.Geometry.Lie.RealReductive.Quotient
import TauCeti.Geometry.Lie.RealReductive.TraceForm
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.RepresentationTheory.GKModule.PolarRestriction.BaseChange
import TauCeti.RepresentationTheory.GKModule.PolarRestriction.TraceForm

/-!
# The polar restriction of a real reductive group

Let `G` be a real reductive group with Cartan involution `θ`, with `𝔤₀ = 𝔨 ⊕ 𝔭` the Cartan
decomposition of its Lie algebra and `𝔞` a maximal abelian subspace of `𝔭`. This file shows that
the projection `π` of `𝔤₀` onto `𝔭` and the orthogonal projection `r` of `𝔤₀` onto `𝔞` form a polar
restriction (`TauCeti.GKModule.IsPolarRestriction`) for the adjoint action of the fixed subgroup `K`
of `θ`, and deduces the same for the complexified pair `(ℂ ⊗ 𝔤₀, K)`. Neither `G` nor `K` need be
connected.

The proof applies `TauCeti.GKModule.isPolarRestriction_of_trace` to the trace form
`B(X, Y) = tr (dπ X * dπ Y)` of the matrix model of `G`. The form is nondegenerate, `𝔭` is the
orthogonal complement of `𝔨`, and `Ad(K) 𝔞 = 𝔭` by `TauCeti.Lie.CartanInvolution.exists_Ad_mem`.

## Main statements

* `TauCeti.Lie.CartanInvolution.exists_isPolarRestriction_adjointRepresentation`: the polar
  restriction for the action on `𝔤₀`.
* `TauCeti.Lie.CartanInvolution.exists_isPolarRestriction_complexAd`: the polar restriction for the
  complexified pair.

## References

* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), §2.4 and §3.4.
-/

public section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.L2Operator TensorProduct

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ContMDiffMul.boundarylessManifold
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Lie.CartanInvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (D : CartanInvolution I G) {K : Type*} [Group K]

/-- The projection of `𝔤` onto `𝔭`. -/
private noncomputable def projP :
    LeftInvariantDerivation I G →ₗ[ℝ] LeftInvariantDerivation I G :=
  (2⁻¹ : ℝ) • (LinearMap.id - D.differential.toLinearEquiv.toLinearMap)

private theorem projP_apply (X : LeftInvariantDerivation I G) :
    D.projP X = (2⁻¹ : ℝ) • (X - D.differential X) := rfl

/-- `X - π X` is fixed by the Cartan involution. -/
private theorem sub_projP_mem (X : LeftInvariantDerivation I G) :
    X - D.projP X ∈ D.differential.toLieHom.fixedSubalgebra := by
  rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom, projP_apply, map_sub, map_smul, map_sub,
    differential_differential]
  module

/-- An element orthogonal to `𝔨` lies in `𝔭`. -/
private theorem mem_cartanP_of_forall_form_eq_zero {Y : LeftInvariantDerivation I G}
    (hY : ∀ X ∈ D.differential.toLieHom.fixedSubalgebra, D.reductiveCartanDatum.form Y X = 0) :
    Y ∈ D.differential.cartanP := by
  have hP : D.projP Y ∈ D.differential.cartanP := by
    rw [LieEquiv.mem_cartanP, projP_apply, map_smul, map_sub, differential_differential]
    module
  have hZ := D.sub_projP_mem Y
  have h0 : Y - D.projP Y = 0 := by
    by_contra h
    rw [← D.toCartanInvolution_reductiveCartanDatum] at hP hZ
    have h1 := D.reductiveCartanDatum.form_apply_self_neg_of_mem_fixedSubalgebra hZ
      (by simpa using h)
    have h2 := D.reductiveCartanDatum.form_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP hZ hP
    have h3 := hY _ (D.sub_projP_mem Y)
    rw [D.reductiveCartanDatum.isSymm_form.eq] at h2
    simp only [toCartanInvolution_reductiveCartanDatum] at h1 h2
    have h4 : D.reductiveCartanDatum.form Y (Y - D.projP Y) =
        D.reductiveCartanDatum.form (Y - D.projP Y) (Y - D.projP Y) +
          D.reductiveCartanDatum.form (D.projP Y) (Y - D.projP Y) := by
      rw [← LinearMap.add_apply, ← map_add, sub_add_cancel]
    linarith
  rwa [sub_eq_zero.1 h0]

/-- The orthogonal projection onto a subspace of `𝔭`, for the trace form. -/
private theorem exists_restriction {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)}
    (h𝔞 : 𝔞 ≤ D.differential.cartanP) : ∃ r : LeftInvariantDerivation I G →ₗ[ℝ] 𝔞,
      ∀ X ∈ 𝔞, ∀ Y, D.reductiveCartanDatum.form X (r Y) = D.reductiveCartanDatum.form X Y := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hB : (D.reductiveCartanDatum.form.restrict 𝔞).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_of_anisotropic _
      (D.reductiveCartanDatum.posDef_form_restrict
        (by rwa [toCartanInvolution_reductiveCartanDatum])).anisotropic
  refine ⟨((D.reductiveCartanDatum.form.restrict 𝔞).toDual hB).symm.toLinearMap ∘ₗ
    𝔞.dualRestrict ∘ₗ D.reductiveCartanDatum.form, fun X hX Y ↦ ?_⟩
  rw [D.reductiveCartanDatum.isSymm_form.eq X, D.reductiveCartanDatum.isSymm_form.eq X]
  exact LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) _ (⟨X, hX⟩ : 𝔞)

/-- **The polar restriction of a real reductive group.** Let `𝔞` be a maximal abelian subspace of
`𝔭`, and let `j : K → G` be a homomorphism whose image contains the identity component of the fixed
subgroup of the Cartan involution. The action of `K` on `𝔤₀` through `Ad` has a polar restriction
`r : 𝔤₀ → 𝔞`, `π : 𝔤₀ → 𝔤₀` such that `X - π X` lies in `𝔨` for every `X`. The proof takes the
orthogonal projection onto `𝔞` for `r` and the projection onto `𝔭` for `π`. -/
theorem exists_isPolarRestriction_adjointRepresentation [IsTopologicalGroup G] (j : K →* G)
    (hj : D.fixedSubgroup.ambientConnectedComponentOfOne ≤ j.range)
    {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)} (h𝔞 : D.differential.IsMaximalAbelianInP 𝔞) :
    let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint
    ∃ (r : GroupLieAlgebra I G →ₗ[ℝ] 𝔞.map e.toLinearEquiv.toLinearMap)
      (π : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G),
      GKModule.IsPolarRestriction ((adjointRepresentation ℝ I G).comp j) r π ∧
        ∀ X, X - π X ∈
          D.differential.toLieHom.fixedSubalgebra.toSubmodule.map e.toLinearEquiv.toLinearMap := by
  intro e
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let B := D.reductiveCartanDatum.form
  let φ := (D.model.lieHom I).comp e.symm.toLieHom
  let B' : LinearMap.BilinForm ℝ (GroupLieAlgebra I G) :=
    LinearMap.BilinForm.congr e.toLinearEquiv B
  -- By definition `B'` is `B` transported along `e`.
  have hB'e (X Y) : B' X Y = B (e.symm X) (e.symm Y) := rfl
  have hAde (g X) : e.symm (((adjointRepresentation ℝ I G).comp j) g X) =
      Ad (I := I) (j g) (e.symm X) := by
    rw [LieEquiv.symm_apply_eq, leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
      e.apply_symm_apply, tangentAd_apply, MonoidHom.comp_apply, adjointRepresentation_apply]
  obtain ⟨r, hr⟩ := D.exists_restriction h𝔞.le_cartanP
  refine ⟨(e.toLinearEquiv.submoduleMap 𝔞).toLinearMap ∘ₗ r ∘ₗ e.symm.toLinearEquiv.toLinearMap,
    e.toLinearEquiv.toLinearMap ∘ₗ D.projP ∘ₗ e.symm.toLinearEquiv.toLinearMap,
    GKModule.isPolarRestriction_of_trace (φ := φ) (B := B') ?_ (fun X Y ↦ ?_) (fun g ↦ ?_) ?_ ?_ ?_,
    fun X ↦ ⟨_, D.sub_projP_mem (e.symm X), ?_⟩⟩
  · exact D.reductiveCartanDatum.nondegenerate_form.congr e.toLinearEquiv
  · exact D.form_reductiveCartanDatum_apply _ _
  · refine ⟨D.model.toGL (j g), fun X ↦ ?_⟩
    simp only [φ, LieHom.comp_apply, LieEquiv.coe_toLieHom, hAde,
      FiniteCartanMatrixModel.lieHom_eq_unitsLieMap]
    exact D.model.toGL.unitsLieMap_Ad (j g) (e.symm X)
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    exact (e.map_lie X Y).symm.trans ((congrArg e (h𝔞.lie_eq_zero hX hY)).trans (map_zero e))
  · rintro _ ⟨X, hX, rfl⟩ Y
    simpa [hB'e, B] using hr X hX (e.symm Y)
  · -- An element orthogonal to `𝔨` lies in `𝔭`, so a translate of it lies in `𝔞`.
    intro Y hY
    have hYp : e.symm Y ∈ D.differential.cartanP := by
      refine D.mem_cartanP_of_forall_form_eq_zero fun X hX ↦ ?_
      rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom] at hX
      simpa [hB'e, B] using hY (e X) (by simp [projP_apply, hX])
    obtain ⟨k, hk, hkY⟩ := exists_Ad_mem h𝔞 hYp
    obtain ⟨g, rfl⟩ := hj hk
    exact ⟨g, _, hkY, by rw [← hAde]; exact e.apply_symm_apply _⟩
  · simp

/-- **The complexified pair of a real reductive group has a polar restriction.** Let `K` be the
fixed subgroup of a Cartan involution of `G`, a Lie group in the subspace topology. The action of
`K` on `ℂ ⊗ 𝔤₀` has a polar restriction `r`, `π` such that `x - π x` lies in the complexified Lie
algebra of `K` for every `x`. The proof extends scalars in
`TauCeti.Lie.CartanInvolution.exists_isPolarRestriction_adjointRepresentation`. -/
theorem exists_isPolarRestriction_complexAd {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [ChartedSpace H' D.fixedSubgroup] [LieGroup J ∞ D.fixedSubgroup] :
    ∃ (𝔞 : Submodule ℝ (GroupLieAlgebra I G))
      (r : ℂ ⊗[ℝ] GroupLieAlgebra I G →ₗ[ℂ] ℂ ⊗[ℝ] 𝔞)
      (π : ℂ ⊗[ℝ] GroupLieAlgebra I G →ₗ[ℂ] ℂ ⊗[ℝ] GroupLieAlgebra I G),
      GKModule.IsPolarRestriction ((complexAd I G).comp D.fixedSubgroup.subtype) r π ∧
        ∀ x, x - π x ∈ Submodule.span ℂ (Set.range
          ((LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
            (D.fixedSubgroup.subtype.groupLieAlgebraMap J I).toLinearMap)) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨𝔞, h𝔞⟩ := LieEquiv.exists_isMaximalAbelianInP D.differential
  obtain ⟨r, π, hr, hπ⟩ := D.exists_isPolarRestriction_adjointRepresentation D.fixedSubgroup.subtype
    (by simpa using D.fixedSubgroup.ambientConnectedComponentOfOne_le) h𝔞
  have h : (complexAd I G).comp D.fixedSubgroup.subtype = Representation.baseChange ℂ
      ((adjointRepresentation ℝ I G).comp D.fixedSubgroup.subtype) :=
    MonoidHom.ext fun k ↦ TensorProduct.AlgebraTensorModule.ext fun c X ↦ by
      rw [MonoidHom.comp_apply, complexAd_tmul, Representation.baseChange_apply,
        LinearMap.baseChange_tmul, tangentAd_apply, MonoidHom.comp_apply,
        adjointRepresentation_apply]
  refine ⟨_, r.baseChange ℂ, π.baseChange ℂ, h ▸ hr.baseChange ℂ, fun x ↦ ?_⟩
  induction x with
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hx hy
  | tmul c X =>
    -- `X - π X` is the image of an element of the Lie algebra of `K`.
    obtain ⟨Y, hY, hXY⟩ := hπ X
    rw [SetLike.mem_coe, LieSubalgebra.mem_toSubmodule,
      ← D.isSymmetricPair.lieSubalgebraOfSubgroup_eq, ← range_lieMap_subgroupSubtype (I := J),
      LieHom.mem_range] at hY
    obtain ⟨Z, rfl⟩ := hY
    let ψ := ContinuousMonoidHom.toContMDiffMonoidMorphism J I
      (ContinuousMonoidHom.subgroupSubtype D.fixedSubgroup)
    have hψ : D.fixedSubgroup.subtype = ψ.toMonoidHom := MonoidHom.ext fun g ↦ by simp [ψ]
    have hZ := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap ψ Z
    have hc : c ⊗ₜ[ℝ] X - c ⊗ₜ[ℝ] π X = c • (1 : ℂ) ⊗ₜ[ℝ] (X - π X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_sub]
    rw [LinearMap.baseChange_tmul, hc]
    refine Submodule.smul_mem _ c (Submodule.subset_span
      ⟨leftInvariantDerivationLieEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint Z, ?_⟩)
    rw [← hXY, LinearMap.comp_apply, LieHom.coe_toLinearMap, LieAlgebra.includeRight_apply,
      ContinuousMonoidHom.lieMap_def, hψ]
    exact congrArg ((1 : ℂ) ⊗ₜ[ℝ] ·) ((MonoidHom.groupLieAlgebraMap_apply ..).trans hZ.symm)

end TauCeti.Lie.CartanInvolution
