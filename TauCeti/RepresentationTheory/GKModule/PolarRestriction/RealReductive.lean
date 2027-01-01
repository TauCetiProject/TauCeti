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
import TauCeti.Geometry.Lie.RealReductive.InvariantForm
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
the adjoint action of the fixed subgroup `K` of `θ` has a polar restriction
(`TauCeti.GKModule.IsPolarRestriction`) `r : 𝔤₀ → 𝔞`, `π : 𝔤₀ → 𝔤₀` with `X - π X` in `𝔨` for every
`X`, and deduces the corresponding statement for the complexified pair `(ℂ ⊗ 𝔤₀, K)`. Neither `G`
nor `K` need be connected, and `K` may be replaced by any subgroup containing its identity
component.

In the proof `r` is the orthogonal projection onto `𝔞` and `π` the projection onto `𝔭` along `𝔨`.
The criterion `TauCeti.GKModule.isPolarRestriction_of_trace` applies to the trace form
`B(X, Y) = tr (dρ X * dρ Y)` of the matrix model `ρ` of `G`. The form is nondegenerate, `𝔭` is the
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

/-- **The polar restriction of a real reductive group.** Let `𝔞` be a maximal abelian subspace of
`𝔭`, and let `j : K → G` be a homomorphism whose image contains the identity component of the fixed
subgroup of the Cartan involution. The action of `K` on `𝔤₀` through `Ad` has a polar restriction
`r : 𝔤₀ → 𝔞`, `π : 𝔤₀ → 𝔤₀` such that `X - π X` lies in `𝔨` for every `X`. -/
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
  let B := D.reductiveCartanDatum.form
  let φ := (D.model.lieHom I).comp e.symm.toLieHom
  let B' : LinearMap.BilinForm ℝ (GroupLieAlgebra I G) :=
    LinearMap.BilinForm.congr e.toLinearEquiv B
  have hB'e (X Y) : B' X Y = B (e.symm X) (e.symm Y) := LinearMap.BilinForm.congr_apply ..
  have hAde (g X) : e.symm (((adjointRepresentation ℝ I G).comp j) g X) =
      Ad (I := I) (j g) (e.symm X) := by
    rw [LieEquiv.symm_apply_eq, leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
      e.apply_symm_apply, tangentAd_apply, MonoidHom.comp_apply, adjointRepresentation_apply]
  -- `r` is the orthogonal projection onto `𝔞`, and `π` the projection onto `𝔭`.
  obtain ⟨r, hr⟩ := D.reductiveCartanDatum.exists_forall_form_apply_eq (𝔞 := 𝔞)
    (by simpa using h𝔞.le_cartanP)
  have hkp := (D.differential.isCompl_fixedSubalgebra_cartanP two_ne_zero.isUnit
    D.involutive_differential).symm
  refine ⟨(e.toLinearEquiv.submoduleMap 𝔞).toLinearMap ∘ₗ r ∘ₗ e.symm.toLinearEquiv.toLinearMap,
    e.toLinearEquiv.toLinearMap ∘ₗ Submodule.projection _ _ hkp ∘ₗ e.symm.toLinearEquiv.toLinearMap,
    GKModule.isPolarRestriction_of_trace (φ := φ) (B := B') ?_ (fun X Y ↦ ?_) (fun g ↦ ?_) ?_ ?_ ?_,
    fun X ↦ ⟨_, Submodule.sub_projection_mem hkp (e.symm X), ?_⟩⟩
  · exact D.reductiveCartanDatum.nondegenerate_form.congr e.toLinearEquiv
  · rw [hB'e, D.form_reductiveCartanDatum_apply]
    simp only [φ, LieHom.comp_apply, LieEquiv.coe_toLieHom]
  · refine ⟨D.model.toGL (j g), fun X ↦ ?_⟩
    simp only [φ, LieHom.comp_apply, LieEquiv.coe_toLieHom, hAde,
      FiniteCartanMatrixModel.lieHom_eq_unitsLieMap]
    exact D.model.toGL.unitsLieMap_Ad (j g) (e.symm X)
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    simp only [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv, ← LieEquiv.map_lie,
      h𝔞.lie_eq_zero hX hY, map_zero]
  · rintro _ ⟨X, hX, rfl⟩ Y
    simpa [hB'e, B] using hr X hX (e.symm Y)
  · -- An element orthogonal to `𝔨` lies in `𝔭`, so a translate of it lies in `𝔞`.
    intro Y hY
    have hYp : e.symm Y ∈ D.differential.cartanP := by
      have horth := D.reductiveCartanDatum.orthogonal_fixedSubalgebra_eq_cartanP
      rw [toCartanInvolution_reductiveCartanDatum] at horth
      refine horth ▸ B.mem_orthogonal_iff.2 fun X hX ↦ ?_
      rw [LieSubalgebra.mem_toSubmodule, LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom] at hX
      rw [D.reductiveCartanDatum.isSymm_form.eq]
      simpa [hB'e, B] using hY (e X) (by simp [hX])
    obtain ⟨k, hk, hkY⟩ := exists_Ad_mem h𝔞 hYp
    obtain ⟨g, rfl⟩ := hj hk
    refine ⟨g, _, hkY, ?_⟩
    rw [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv, ← hAde, e.apply_symm_apply]
  · simp

/-- **The complexified pair of a real reductive group has a polar restriction.** Let `L` be a
subgroup of `G` containing the identity component of the fixed subgroup of a Cartan involution, and
a Lie group in the subspace topology. The action of `L` on `ℂ ⊗ 𝔤₀` has a polar restriction `r`, `π`
such that `x - π x` lies in the complexified Lie algebra of `L` for every `x`. -/
theorem exists_isPolarRestriction_complexAd [IsTopologicalGroup G] {E' H' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {L : Subgroup G} [ChartedSpace H' L] [LieGroup J ∞ L]
    (hL : D.fixedSubgroup.ambientConnectedComponentOfOne ≤ L) :
    ∃ (𝔞 : Submodule ℝ (GroupLieAlgebra I G))
      (r : ℂ ⊗[ℝ] GroupLieAlgebra I G →ₗ[ℂ] ℂ ⊗[ℝ] 𝔞)
      (π : ℂ ⊗[ℝ] GroupLieAlgebra I G →ₗ[ℂ] ℂ ⊗[ℝ] GroupLieAlgebra I G),
      GKModule.IsPolarRestriction ((complexAd I G).comp L.subtype) r π ∧
        ∀ x, x - π x ∈ Submodule.span ℂ (Set.range
          ((LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
            (L.subtype.groupLieAlgebraMap J I).toLinearMap)) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨𝔞, h𝔞⟩ := LieEquiv.exists_isMaximalAbelianInP D.differential
  obtain ⟨r, π, hr, hπ⟩ := D.exists_isPolarRestriction_adjointRepresentation L.subtype
    (by simpa using hL) h𝔞
  have h := hr.baseChange ℂ
  rw [Representation.baseChange_comp, ← complexAd_eq_baseChange] at h
  refine ⟨_, r.baseChange ℂ, π.baseChange ℂ, h, fun x ↦ ?_⟩
  induction x with
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hx hy
  | tmul c X =>
    -- `X - π X` is the image of an element of the Lie algebra of `L`.
    obtain ⟨Y, hY, hXY⟩ := hπ X
    have hYL : Y ∈ lieSubalgebraOfSubgroup (I := I) L := mem_lieSubalgebraOfSubgroup_of_forall
      fun t ↦ hL (D.lieExp_mem_ambientConnectedComponentOfOne (SMulMemClass.smul_mem t hY))
    rw [← range_lieMap_subgroupSubtype (I := J), LieHom.mem_range] at hYL
    obtain ⟨Z, rfl⟩ := hYL
    let ψ := ContinuousMonoidHom.toContMDiffMonoidMorphism J I
      (ContinuousMonoidHom.subgroupSubtype L)
    have hψ : L.subtype = ψ.toMonoidHom := MonoidHom.ext fun g ↦ by simp [ψ]
    -- The differential of `L → G` at the identity, on the tangent vector corresponding to `Z`.
    have hZ : L.subtype.groupLieAlgebraMap J I
        (leftInvariantDerivationLieEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint Z) =
          X - π X := by
      rw [← hXY, hψ, ContinuousMonoidHom.lieMap_def, LinearEquiv.coe_toLinearMap,
        LieEquiv.coe_toLinearEquiv, ← LieEquiv.symm_apply_eq]
      exact leftInvariantDerivationLieEquivGroupLieAlgebra_symm_groupLieAlgebraMap ψ Z
    have hc : c ⊗ₜ[ℝ] X - c ⊗ₜ[ℝ] π X = c • (1 : ℂ) ⊗ₜ[ℝ] (X - π X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_sub]
    rw [LinearMap.baseChange_tmul, hc]
    refine Submodule.smul_mem _ c (Submodule.subset_span
      ⟨leftInvariantDerivationLieEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint Z, ?_⟩)
    rw [← hZ]
    simp

end TauCeti.Lie.CartanInvolution
