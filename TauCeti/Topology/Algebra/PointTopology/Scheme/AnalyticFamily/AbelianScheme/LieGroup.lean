/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Tangent.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Tangent.Space
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization.LieGroup
import TauCeti.Topology.Algebra.PointTopology.Scheme.AbelianScheme

/-!
# The complex Lie group of a complex abelian scheme

Let `A` be an abelian scheme over `Spec ℂ` of relative dimension `g`, with its uniformisation
`ℂᵍ → A(ℂ)` and period lattice `Λ`. The complex points `A(ℂ)`, with the atlas of étale charts, are a
complex Lie group (`TauCeti.SchemePointTopology.instLieGroupPoints`), and the isomorphism
`ℂᵍ / Λ ≃ A(ℂ)` is biholomorphic.

There are two tangent spaces of `A` at zero: that of the complex manifold `A(ℂ)`, and that of
algebraic geometry, `T₀A` (`AbelianVariety.TangentSpace`). They are identified by differentiating
regular functions: a tangent vector `w` of the manifold corresponds to the functional
`[s] ↦ ds(w)` on the cotangent space of `A` at zero. The identification takes the exponential map
of the Lie group `A(ℂ)` to `TauCeti.AlgebraicGeometry.AbelianScheme.tangentExp`.

Holomorphic homomorphisms `A(ℂ) → B(ℂ)` correspond to the `ℂ`-linear maps `T₀A → T₀B` that take
periods to periods, by differentiation at zero. For the homomorphism of a morphism `f : A ⟶ B` the
linear map is the algebraic tangent map of `f`. That every holomorphic homomorphism comes from such
an `f` is not proved here.

## Main definitions

The names are in the namespace `TauCeti.AlgebraicGeometry.AbelianScheme`.

* `periodLatticeQuotientDiffeomorph`: the biholomorphic isomorphism `ℂᵍ / Λ ≃ A(ℂ)`, and
  `periodLatticeOrbitRelQuotientDiffeomorph`: the same for the orbit space of translation by `Λ`.
* `manifoldTangentSpaceEquiv`: the isomorphism of the tangent space of the manifold with `T₀A`.
* `analyticHomEquiv`: holomorphic homomorphisms `A(ℂ) → B(ℂ)` are the linear maps `T₀A → T₀B`
  preserving the period lattices.

## Main results

* `tangentSpaceEquivDual_manifoldTangentSpaceEquiv_germ`: the isomorphism of tangent spaces on
  regular functions.
* `tangentExp_manifoldTangentSpaceEquiv`: the two exponential maps agree.
* `analyticHomEquiv_manifoldTangentSpaceEquiv`: the linear map of a holomorphic homomorphism is its
  derivative at zero.
* `coe_analyticHomEquiv_mapContMDiffMonoidMorphism`: the linear map of a homomorphism of abelian
  schemes is its algebraic tangent map.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), Theorem 1.8 and § 1.2,
  pp. 2–4, <https://math.stanford.edu/~conrad/vigregroup/vigre04/abvaran.pdf>.
-/

public section

open CategoryTheory AlgebraicGeometry

open scoped ContDiff Manifold TauCeti.PointTopology

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable (A : AbelianScheme (Spec (.of ℂ)))

/-! ### The complex points as a complex torus -/

/-- The kernel of the uniformisation is discrete. -/
instance discreteTopology_ker_uniformization : DiscreteTopology A.uniformization.ker :=
  A.isUniformization_uniformization.discreteTopology_ker

/-- **The complex points of an abelian scheme are a complex torus, as a complex Lie group**: the
isomorphism `ℂᵍ / Λ ≃ A(ℂ)` induced by the uniformisation is biholomorphic, for `Λ` the period
lattice. The quotient has the complex structure for which `ℂᵍ → ℂᵍ / Λ` is a local
biholomorphism. -/
noncomputable def periodLatticeQuotientDiffeomorph :
    ((Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) ⧸ A.uniformization.ker)
      ≃ₘ^ω⟮𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ),
        𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)⟯
      Points (R := ℂ) A.toOver.hom :=
  A.isUniformization_uniformization.quotientKerDiffeomorph _

/-- The biholomorphism `ℂᵍ / Λ ≃ A(ℂ)` is the isomorphism of topological groups
`periodLatticeQuotientEquiv`; in particular it is a homomorphism. -/
theorem periodLatticeQuotientDiffeomorph_apply
    (x : (Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) ⧸ A.uniformization.ker) :
    A.periodLatticeQuotientDiffeomorph x = (A.periodLatticeQuotientEquiv x).toMul := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [periodLatticeQuotientEquiv_mk]
  exact A.isUniformization_uniformization.quotientKerDiffeomorph_mk v

/-- The biholomorphism `ℂᵍ / Λ ≃ A(ℂ)` is induced by the uniformisation. -/
@[simp]
theorem periodLatticeQuotientDiffeomorph_mk
    (v : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) :
    A.periodLatticeQuotientDiffeomorph (QuotientAddGroup.mk v) = (A.uniformization v).toMul := by
  rw [periodLatticeQuotientDiffeomorph_apply, periodLatticeQuotientEquiv_mk]

/-- The inverse of the biholomorphism `ℂᵍ / Λ ≃ A(ℂ)` sends the image of `v` under the
uniformisation to the class of `v`. -/
@[simp]
theorem periodLatticeQuotientDiffeomorph_symm_apply
    (v : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) :
    A.periodLatticeQuotientDiffeomorph.symm (A.uniformization v).toMul = QuotientAddGroup.mk v := by
  rw [← periodLatticeQuotientDiffeomorph_mk, Diffeomorph.symm_apply_apply]

/-- **The complex points of an abelian scheme as the orbit space** of translation on `ℂᵍ` by the
period lattice: the biholomorphism that sends the orbit of `v` to its image under the
uniformisation. -/
noncomputable def periodLatticeOrbitRelQuotientDiffeomorph :
    AddAction.orbitRel.Quotient A.periodLattice
        (Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
      ≃ₘ^ω⟮𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ),
        𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)⟯
      Points (R := ℂ) A.toOver.hom :=
  A.isUniformization_uniformization.orbitRelQuotientDiffeomorph _

/-- The biholomorphism from the orbit space is induced by the uniformisation. -/
@[simp]
theorem periodLatticeOrbitRelQuotientDiffeomorph_mk
    (v : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) :
    A.periodLatticeOrbitRelQuotientDiffeomorph
      (Quotient.mk (AddAction.orbitRel A.periodLattice _) v) = (A.uniformization v).toMul :=
  A.isUniformization_uniformization.orbitRelQuotientDiffeomorph_mk v

/-- The inverse of the biholomorphism from the orbit space sends the image of `v` under the
uniformisation to the orbit of `v`. -/
@[simp]
theorem periodLatticeOrbitRelQuotientDiffeomorph_symm_apply
    (v : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) :
    A.periodLatticeOrbitRelQuotientDiffeomorph.symm (A.uniformization v).toMul =
      Quotient.mk (AddAction.orbitRel A.periodLattice _) v := by
  rw [← periodLatticeOrbitRelQuotientDiffeomorph_mk, Diffeomorph.symm_apply_apply]

/-! ### The two tangent spaces -/

section TangentSpaces

attribute [local instance] lieGroup_real_points LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The tangent space of the complex manifold `A(ℂ)` at zero is the tangent space of the scheme
`A`.** The functional of a tangent vector `w` sends the class of a regular function `s` vanishing at
zero to the derivative of `s` along `w` (`tangentSpaceEquivDual_manifoldTangentSpaceEquiv_germ`). -/
noncomputable def manifoldTangentSpaceEquiv :
    TangentSpace 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
        (1 : Points (R := ℂ) A.toOver.hom) ≃ₗ[ℂ] A.toAbelianVariety.TangentSpace :=
  A.tangentEquiv.symm.toLinearEquiv ≪≫ₗ
    toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization

variable {A}

/-- **The exponential map of `A` is that of the complex Lie group `A(ℂ)`**, under the identification
of the two tangent spaces at zero. -/
@[simp]
theorem tangentExp_manifoldTangentSpaceEquiv
    (w : TangentSpace 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
      (1 : Points (R := ℂ) A.toOver.hom)) :
    A.tangentExp (A.manifoldTangentSpaceEquiv w) =
      .ofMul (mulInvariantExp
        (I := 𝓘(ℝ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)) w) := by
  obtain ⟨v, rfl⟩ := A.tangentEquiv.surjective w
  rw [← uniformization_eq_mulInvariantExp, ofMul_toMul, manifoldTangentSpaceEquiv,
    LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.symm_apply_apply, tangentExp_toAbelianVarietyTangentSpaceEquiv]

/-- **Every uniformisation induces the same identification of the two tangent spaces**: the two
tangent vectors at zero of a vector of the uniformising space correspond. -/
@[simp]
theorem manifoldTangentSpaceEquiv_tangentEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {e : V →+ Additive (Points (R := ℂ) A.toOver.hom)} (h : IsUniformization e) (v : V) :
    A.manifoldTangentSpaceEquiv (h.tangentEquiv _ v) = toAbelianVarietyTangentSpaceEquiv h v := by
  refine LinearMap.congr_fun (linearMap_ext_tangentExp
    (F := A.manifoldTangentSpaceEquiv.toLinearMap ∘ₗ (h.tangentEquiv _).toLinearEquiv.toLinearMap)
    (G := (toAbelianVarietyTangentSpaceEquiv h).toLinearMap) fun v ↦ ?_) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, tangentExp_manifoldTangentSpaceEquiv,
    tangentExp_toAbelianVarietyTangentSpaceEquiv, ← h.toMul_eq_mulInvariantExp, ofMul_toMul]

/-- **The identification of the two tangent spaces on regular functions.** If `s` is a regular
function on a neighbourhood of the zero point of `A` that vanishes there, the functional of the
algebraic tangent vector corresponding to `w` takes the class of the germ of `s` to the derivative
of the function `s` on the manifold `A(ℂ)` along `w`. -/
theorem tangentSpaceEquivDual_manifoldTangentSpaceEquiv_germ
    (w : TangentSpace 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
      (1 : Points (R := ℂ) A.toOver.hom))
    {U : A.toAbelianVariety.toScheme.Opens} (hU : A.toAbelianVariety.zeroPoint ∈ U)
    (s : Γ(A.toAbelianVariety.toScheme, U))
    (hs : A.toAbelianVariety.toScheme.presheaf.germ U A.toAbelianVariety.zeroPoint hU s ∈
      IsLocalRing.maximalIdeal _) :
    A.toAbelianVariety.tangentSpaceEquivDual (A.manifoldTangentSpaceEquiv w)
        (Ideal.toCotangent _
          ⟨A.toAbelianVariety.toScheme.presheaf.germ U A.toAbelianVariety.zeroPoint hU s, hs⟩) =
      mvfderiv 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
        (fun x : Points (R := ℂ) A.toOver.hom ↦ x.val.sectionValue s) 1 w := by
  have h := A.isUniformization_uniformization
  obtain ⟨v, rfl⟩ := A.tangentEquiv.surjective w
  rw [tangentEquiv_def, manifoldTangentSpaceEquiv_tangentEquiv,
    tangentSpaceEquivDual_toAbelianVarietyTangentSpaceEquiv_germ, h.tangentEquiv_apply]
  -- `s` is a function on `A.toAbelianVariety.toScheme`, which is `A.toOver.left` once the adapter
  -- `toAbelianVariety` is unfolded; here it is regarded as a function on the latter.
  have hsd : MDifferentiableAt 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) 𝓘(ℂ)
      (fun x : Points (R := ℂ) A.toOver.hom ↦ x.val.sectionValue s) 1 :=
    (contMDiffAt_sectionValue (f := A.toOver.hom) (X := A.toOver.left) (U := U) s
      (A.one_val_closedPoint ▸ hU)).mdifferentiableAt (by simp)
  have hc := mvfderiv_comp_apply_of_eq 0 hsd ((h.contMDiff 0).mdifferentiableAt (by simp))
    (by rw [map_zero, toMul_zero]) v
  rw [mvfderiv_eq_fderiv] at hc
  exact hc

end TangentSpaces

/-! ### Holomorphic homomorphisms -/

/-- The holomorphic homomorphisms `A(ℂ) → B(ℂ)` between the complex Lie groups of two complex
abelian schemes. -/
abbrev AnalyticHom (A B : AbelianScheme (Spec (.of ℂ))) : Type :=
  ContMDiffMonoidMorphism 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
    𝓘(ℂ, Fin (B.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) ω
    (Points (R := ℂ) A.toOver.hom) (Points (R := ℂ) B.toOver.hom)

variable {A} {B C : AbelianScheme (Spec (.of ℂ))}

/-- **Holomorphic homomorphisms are the linear maps preserving the period lattices.** For complex
abelian schemes `A` and `B`, the holomorphic homomorphisms `γ : A(ℂ) → B(ℂ)` correspond to the
`ℂ`-linear maps `F : T₀A → T₀B` of algebraic tangent spaces that take periods to periods, by
`exp (F v) = γ (exp v)` (`tangentExp_analyticHomEquiv`). -/
noncomputable def analyticHomEquiv :
    AnalyticHom A B ≃
      {F : A.toAbelianVariety.TangentSpace →ₗ[ℂ] B.toAbelianVariety.TangentSpace //
        ∀ v ∈ A.tangentPeriodLattice, F v ∈ B.tangentPeriodLattice} :=
  (A.isUniformization_uniformization.analyticHomEquiv _ _
      B.isUniformization_uniformization).trans <|
    ((toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization).arrowCongr
      (toAbelianVarietyTangentSpaceEquiv B.isUniformization_uniformization)).toEquiv.subtypeEquiv
      fun F ↦ by
        rw [(toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization).surjective.forall]
        simp only [LinearEquiv.coe_toEquiv, LinearEquiv.arrowCongr_apply,
          LinearEquiv.symm_apply_apply,
          toAbelianVarietyTangentSpaceEquiv_mem_tangentPeriodLattice_iff]

/-- The linear map `F` of a holomorphic homomorphism `γ` satisfies `exp (F v) = γ (exp v)`. -/
@[simp]
theorem tangentExp_analyticHomEquiv (γ : AnalyticHom A B) (v : A.toAbelianVariety.TangentSpace) :
    B.tangentExp ((analyticHomEquiv γ).val v) = .ofMul (γ (A.tangentExp v).toMul) := by
  obtain ⟨v, rfl⟩ :=
    (toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization).surjective v
  simp [analyticHomEquiv]

/-- The linear map of a holomorphic homomorphism `γ` is the only one with
`exp (F v) = γ (exp v)`. -/
theorem eq_analyticHomEquiv (γ : AnalyticHom A B)
    {F : A.toAbelianVariety.TangentSpace →ₗ[ℂ] B.toAbelianVariety.TangentSpace}
    (hF : ∀ v, B.tangentExp (F v) = .ofMul (γ (A.tangentExp v).toMul)) :
    F = (analyticHomEquiv γ).val :=
  linearMap_ext_tangentExp fun v ↦ by rw [hF, tangentExp_analyticHomEquiv]

/-- The holomorphic homomorphism of a linear map `F` that preserves the period lattices sends
`exp v` to `exp (F v)`. -/
@[simp]
theorem analyticHomEquiv_symm_apply_tangentExp
    (F : {F : A.toAbelianVariety.TangentSpace →ₗ[ℂ] B.toAbelianVariety.TangentSpace //
      ∀ v ∈ A.tangentPeriodLattice, F v ∈ B.tangentPeriodLattice})
    (v : A.toAbelianVariety.TangentSpace) :
    analyticHomEquiv.symm F (A.tangentExp v).toMul = (B.tangentExp (F.val v)).toMul := by
  have h := tangentExp_analyticHomEquiv (analyticHomEquiv.symm F) v
  rw [Equiv.apply_symm_apply] at h
  rw [h, toMul_ofMul]

/-- The linear map of the identity is the identity. -/
@[simp]
theorem coe_analyticHomEquiv_id :
    (analyticHomEquiv (.id : AnalyticHom A A)).val = LinearMap.id :=
  (eq_analyticHomEquiv _ fun v ↦ by simp).symm

/-- The linear map of a composite is the composite of the linear maps. -/
theorem coe_analyticHomEquiv_comp (δ : AnalyticHom B C) (γ : AnalyticHom A B) :
    (analyticHomEquiv (δ.comp γ)).val = (analyticHomEquiv δ).val ∘ₗ (analyticHomEquiv γ).val :=
  (eq_analyticHomEquiv _ fun v ↦ by simp).symm

/-- **The linear map of an algebraic homomorphism is its tangent map**, in the sense of algebraic
geometry. -/
@[simp]
theorem coe_analyticHomEquiv_mapContMDiffMonoidMorphism (f : A ⟶ B) :
    (analyticHomEquiv (mapContMDiffMonoidMorphism _ _ (toOverHom f))).val =
      AbelianVariety.tangentSpaceMap (toAbelianVarietyHom f) :=
  (eq_analyticHomEquiv _ fun v ↦ by
    rw [tangentExp_tangentSpaceMap, mapContMDiffMonoidMorphism_apply]).symm

/-- **The linear map of a holomorphic homomorphism `γ` is the derivative of `γ` at zero**, under the
identifications of the tangent spaces of the manifolds with those of algebraic geometry. -/
theorem analyticHomEquiv_manifoldTangentSpaceEquiv (γ : AnalyticHom A B)
    (w : TangentSpace 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
      (1 : Points (R := ℂ) A.toOver.hom)) :
    (analyticHomEquiv γ).val (A.manifoldTangentSpaceEquiv w) =
      B.manifoldTangentSpaceEquiv
        (mfderiv 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
          𝓘(ℂ, Fin (B.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) γ 1 w) := by
  have hA := A.isUniformization_uniformization
  have hB := B.isUniformization_uniformization
  obtain ⟨v, rfl⟩ := (hA.tangentEquiv _).surjective w
  rw [← hA.tangentEquiv_analyticLift hB, manifoldTangentSpaceEquiv_tangentEquiv,
    manifoldTangentSpaceEquiv_tangentEquiv]
  simp [analyticHomEquiv]

end TauCeti.AlgebraicGeometry.AbelianScheme
