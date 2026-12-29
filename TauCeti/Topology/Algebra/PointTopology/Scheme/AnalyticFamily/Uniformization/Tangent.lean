/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Holomorphic
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
public import TauCeti.Geometry.Manifold.Algebra.Monoid
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Group
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Separation
public import TauCeti.Topology.Algebra.PointTopology.Scheme.TopologicalGroup
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Immersion

/-!
# The uniformising space is the tangent space at the origin

Let `A` be a group scheme smooth of relative dimension `n` over `Spec ℂ`, so that `A(ℂ)` is a
complex Lie group modelled on `ℂⁿ`, and let `e : V → A(ℂ)` be a uniformisation of its complex
points (`TauCeti.SchemePointTopology.IsUniformization`). This file shows that `e` is the exponential
map of `A(ℂ)`, read through a canonical isomorphism of `V` with the tangent space of `A(ℂ)` at `1`:
the derivative of `e` at `0` is an isomorphism `V ≃ T₁ A(ℂ)`
(`TauCeti.SchemePointTopology.IsUniformization.tangentEquiv`) and `e v = exp (de₀ v)`
(`TauCeti.SchemePointTopology.IsUniformization.toMul_eq_mulInvariantExp`). In particular `V` has
dimension `n`, the lattice `ker e` corresponds to the kernel of `exp`, and `exp` is itself a
uniformisation. Every holomorphic homomorphism `γ : A(ℂ) → B(ℂ)` of uniformised groups of
points lifts to a unique `ℂ`-linear map of the uniformising spaces, which corresponds to the
derivative of `γ` at `1`; `γ` need not come from a homomorphism of group schemes.

The exponential is that of the underlying real Lie group; it is holomorphic, because `A(ℂ)` is
commutative (`TauCeti.contMDiff_mulInvariantExp_complex`).

The proof uses the universal property of a uniformisation: `exp` is a homomorphism `ℂⁿ → A(ℂ)`
holomorphic at `0`, so `exp = e ∘ F` for a linear map `F`. The derivative of `exp` at `0` is the
identity, so `de₀ ∘ F = 1`; as `e` is an immersion, `de₀` is injective, hence inverse to `F`.

## Main definitions

* `TauCeti.SchemePointTopology.IsUniformization.tangentEquiv`: the isomorphism `V ≃ T₁ A(ℂ)`.
* `TauCeti.SchemePointTopology.IsUniformization.analyticLift`: the linear lift of a holomorphic
  homomorphism `A(ℂ) → B(ℂ)`.

## Main results

* `TauCeti.SchemePointTopology.IsUniformization.contMDiff`: a uniformisation is holomorphic.
* `TauCeti.SchemePointTopology.IsUniformization.toMul_eq_mulInvariantExp`: a uniformisation is the
  exponential map.
* `TauCeti.SchemePointTopology.IsUniformization.isUniformization_mulInvariantExpAddMonoidHom`: the
  exponential map of a uniformised group is a uniformisation.
* `TauCeti.SchemePointTopology.IsUniformization.tangentEquiv_analyticLift`,
  `TauCeti.SchemePointTopology.IsUniformization.tangentEquiv_linearLift`: linear lifts are
  derivatives.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), Theorem 1.8 and § 1.2,
  pp. 2–4, <https://math.stanford.edu/~conrad/vigregroup/vigre04/abvaran.pdf>.
* D. Mumford, *Abelian Varieties*, §§1–2, for the uniformisation of a complex abelian variety by
  the exponential map of its tangent space at `0`.
-/

public section

open CategoryTheory AlgebraicGeometry Module MonObj

open scoped ContDiff Manifold TauCeti.PointTopology

namespace TauCeti.SchemePointTopology

attribute [local instance] lieGroup_real_points LieGroup.minSmoothness_of_isRCLikeNormedField

namespace IsUniformization

variable {A : Over (Spec (.of ℂ))} [GrpObj A] {n : ℕ} [SmoothOfRelativeDimension n A.hom]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {e : V →+ Additive (Points (R := ℂ) A.hom)}

/-- **A uniformisation of the complex points is holomorphic** as a map to the complex manifold
`A(ℂ)`. -/
theorem contMDiff (h : IsUniformization e) :
    ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, Fin n → ℂ) ω fun v ↦ (e v).toMul := fun v ↦
  contMDiffAt_iff_isAnalyticFamilyAt.2 (h.isAnalyticFamilyAt_toMul v)

/-- The derivative of a uniformisation of the complex points is injective at every point. -/
theorem injective_mfderiv (h : IsUniformization e) (v : V) :
    Function.Injective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, Fin n → ℂ) (fun v ↦ (e v).toMul) v) :=
  have hv := h.isAnalyticImmersionAt_toMul v
  (isAnalyticImmersionAt_iff_injective_mfderiv hv.isAnalyticFamilyAt).1 hv

/-- The exponential of `A(ℂ)` factors through a uniformisation by a linear map `F`, which is a
right inverse of the derivative of the uniformisation at `0`. -/
private theorem exists_linearMap_mulInvariantExp (h : IsUniformization e) :
    ∃ F : (Fin n → ℂ) →ₗ[ℂ] V,
      (∀ w : Fin n → ℂ, mulInvariantExp (I := 𝓘(ℝ, Fin n → ℂ)) (G := Points (R := ℂ) A.hom) w =
        (e (F w)).toMul) ∧
      ∀ w : Fin n → ℂ,
        mfderiv 𝓘(ℂ, V) 𝓘(ℂ, Fin n → ℂ) (fun v ↦ (e v).toMul) 0 (F w) = w := by
  have := h.isMulCommutative_points
  have : LieGroup 𝓘(ℂ, Fin n → ℂ) ∞ (Points (R := ℂ) A.hom) := LieGroup.of_le (n := ω) le_top
  obtain ⟨F, hF⟩ := h.exists_linearMap
    (mulInvariantExpAddMonoidHom 𝓘(ℝ, Fin n → ℂ) (Points (R := ℂ) A.hom)) <| by
      simp only [TauCeti.IsScalarTower.toAlgHom_self, mapAlgHom_id,
        mulInvariantExpAddMonoidHom_apply, toMul_ofMul]
      exact contMDiffAt_iff_isAnalyticFamilyAt.1 (contMDiff_mulInvariantExp_complex ω 0)
  have hF' (w : Fin n → ℂ) :
      mulInvariantExp (I := 𝓘(ℝ, Fin n → ℂ)) (G := Points (R := ℂ) A.hom) w = (e (F w)).toMul := by
    rw [← hF, mulInvariantExpAddMonoidHom_apply, toMul_ofMul]
  refine ⟨F, hF', fun w ↦ ?_⟩
  -- Differentiate `exp = e ∘ F` at `0`.
  have hFd : HasMFDerivAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, V) F 0 F.toContinuousLinearMap :=
    F.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  -- `F` is its own derivative; the tangent spaces of `ℂⁿ` and `V` are by definition `ℂⁿ` and `V`.
  have hFw : mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, V) F 0 w = F w := DFunLike.congr_fun hFd.mfderiv w
  have hexp := hasMFDerivAt_mulInvariantExp_zero_complex (E := Fin n → ℂ)
    (G := Points (R := ℂ) A.hom)
  have hc := mfderiv_comp_apply_of_eq 0 ((h.contMDiff (n := n) 0).mdifferentiableAt (by simp))
    hFd.mdifferentiableAt (map_zero F) w
  have hfun : (fun v ↦ (e v).toMul) ∘ F = fun w : Fin n → ℂ ↦
      mulInvariantExp (I := 𝓘(ℝ, Fin n → ℂ)) (G := Points (R := ℂ) A.hom) w :=
    funext fun w ↦ (hF' w).symm
  rw [hfun, hexp.mfderiv, hFw] at hc
  exact hc.symm.trans (ContinuousLinearMap.id_apply w)

/-- The derivative of a uniformisation of the complex points at `0` is bijective. -/
private theorem bijective_mfderiv_zero (h : IsUniformization e) :
    Function.Bijective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, Fin n → ℂ) (fun v ↦ (e v).toMul) 0) :=
  let ⟨F, _, hF⟩ := h.exists_linearMap_mulInvariantExp (n := n)
  ⟨h.injective_mfderiv 0, fun w ↦ ⟨F w, hF w⟩⟩

variable (n) in
/-- **The uniformising space is the tangent space at the origin**: the derivative at `0` of a
uniformisation `e : V → A(ℂ)` is an isomorphism of `V` with the tangent space at `1` of the complex
Lie group `A(ℂ)`. -/
noncomputable def tangentEquiv (h : IsUniformization e) :
    V ≃L[ℂ] TangentSpace 𝓘(ℂ, Fin n → ℂ) (1 : Points (R := ℂ) A.hom) :=
  let D : V →ₗ[ℂ] (Fin n → ℂ) :=
    (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, Fin n → ℂ) (fun v ↦ (e v).toMul) 0).toLinearMap
  have : FiniteDimensional ℂ V := .of_injective D h.bijective_mfderiv_zero.injective
  (LinearEquiv.ofBijective D h.bijective_mfderiv_zero).toContinuousLinearEquiv

/-- The isomorphism `V ≃ T₁ A(ℂ)` is the derivative of the uniformisation at `0`. The tangent
vectors of `A(ℂ)` at `(e 0).toMul` and at `1` are both the vectors of `ℂⁿ`. -/
theorem tangentEquiv_apply (h : IsUniformization e) (v : V) :
    h.tangentEquiv n v = mfderiv 𝓘(ℂ, V) 𝓘(ℂ, Fin n → ℂ) (fun v ↦ (e v).toMul) 0 v :=
  (rfl)

/-- A space that uniformises the complex points of a group scheme smooth of relative dimension `n`
is finite-dimensional. -/
theorem finiteDimensional (n : ℕ) [SmoothOfRelativeDimension n A.hom] (h : IsUniformization e) :
    FiniteDimensional ℂ V :=
  (h.tangentEquiv n).symm.toLinearEquiv.finiteDimensional

/-- A space that uniformises the complex points of a group scheme smooth of relative dimension `n`
has dimension `n`. -/
theorem finrank_eq_of_smoothOfRelativeDimension (h : IsUniformization e) : finrank ℂ V = n :=
  -- The tangent space at `1` is the model space `ℂⁿ`.
  let E : V ≃L[ℂ] (Fin n → ℂ) := h.tangentEquiv n
  E.toLinearEquiv.finrank_eq.trans (finrank_fin_fun ℂ)

/-- **A uniformisation is the exponential map**: for a uniformisation `e : V → A(ℂ)`, `e v` is the
exponential of the tangent vector at `1` that corresponds to `v`. -/
theorem toMul_eq_mulInvariantExp (h : IsUniformization e) (v : V) :
    (e v).toMul = mulInvariantExp (I := 𝓘(ℝ, Fin n → ℂ)) (h.tangentEquiv n v) := by
  obtain ⟨F, hexp, hF⟩ := h.exists_linearMap_mulInvariantExp (n := n)
  have hFv : F (h.tangentEquiv n v) = v :=
    h.injective_mfderiv (n := n) 0 ((hF _).trans (h.tangentEquiv_apply v))
  exact (congrArg (fun v ↦ (e v).toMul) hFv).symm.trans (hexp _).symm

/-- The kernel of a uniformisation corresponds to the kernel of the exponential map of
`A(ℂ)`. -/
theorem mem_ker_iff_mulInvariantExp_eq_one (h : IsUniformization e) {v : V} :
    v ∈ e.ker ↔ mulInvariantExp (I := 𝓘(ℝ, Fin n → ℂ)) (G := Points (R := ℂ) A.hom)
      (h.tangentEquiv n v) = 1 := by
  rw [AddMonoidHom.mem_ker, ← toMul_eq_mulInvariantExp, toMul_eq_one]

variable (n) in
/-- **The exponential map is a uniformisation**: if the complex points of `A` have a uniformisation,
the exponential map of the complex Lie group `A(ℂ)`, from its tangent space at `1`, is one. -/
theorem isUniformization_mulInvariantExpAddMonoidHom (h : IsUniformization e) :
    haveI := h.isMulCommutative_points
    IsUniformization (A := A)
      (mulInvariantExpAddMonoidHom 𝓘(ℝ, Fin n → ℂ) (Points (R := ℂ) A.hom)) := by
  have := h.isMulCommutative_points
  -- The tangent space `T₁ A(ℂ)` is by definition the model space `ℂⁿ`.
  let E : (Fin n → ℂ) ≃L[ℂ] V := (h.tangentEquiv n).symm
  have hE (w : Fin n → ℂ) : h.tangentEquiv n (E w) = w := (h.tangentEquiv n).apply_symm_apply w
  have he : mulInvariantExpAddMonoidHom 𝓘(ℝ, Fin n → ℂ) (Points (R := ℂ) A.hom) =
      e.comp E.toLinearEquiv.toAddMonoidHom := by
    ext w : 1
    apply Additive.toMul.injective
    rw [mulInvariantExpAddMonoidHom_apply, toMul_ofMul, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv, h.toMul_eq_mulInvariantExp (n := n), hE]
  rw [he]
  exact h.comp_continuousLinearEquiv E

section Map

variable {B : Over (Spec (.of ℂ))} [GrpObj B] {m : ℕ} [SmoothOfRelativeDimension m B.hom]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {e' : V' →+ Additive (Points (R := ℂ) B.hom)}

/-- A holomorphic homomorphism `γ : A(ℂ) → B(ℂ)` lifts to a `ℂ`-linear map between spaces that
uniformise `A(ℂ)` and `B(ℂ)`. -/
private theorem exists_linearMap_analyticHom (h : IsUniformization e) (h' : IsUniformization e')
    (γ : ContMDiffMonoidMorphism 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (Points (R := ℂ) A.hom)
      (Points (R := ℂ) B.hom)) :
    ∃ F : V →ₗ[ℂ] V', ∀ v, e' (F v) = .ofMul (γ (e v).toMul) := by
  obtain ⟨F, hF⟩ := h'.exists_linearMap (γ.toMonoidHom.toAdditive.comp e) <| by
    simp only [TauCeti.IsScalarTower.toAlgHom_self, mapAlgHom_id]
    exact contMDiffAt_iff_isAnalyticFamilyAt.1 ((γ.contMDiff_toFun.comp h.contMDiff) 0)
  exact ⟨F, fun v ↦ (hF v).symm⟩

/-- **The linear lift of a holomorphic homomorphism.** For uniformisations `e : V → A(ℂ)` and
`e' : V' → B(ℂ)` and a holomorphic homomorphism `γ : A(ℂ) → B(ℂ)`, not assumed to come from a
homomorphism of group schemes, the unique `ℂ`-linear map `F : V → V'` with `e' (F v) = γ (e v)`;
see `apply_analyticLift` and `eq_analyticLift`. -/
noncomputable def analyticLift (h : IsUniformization e) (h' : IsUniformization e')
    (γ : ContMDiffMonoidMorphism 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (Points (R := ℂ) A.hom)
      (Points (R := ℂ) B.hom)) : V →ₗ[ℂ] V' :=
  (h.exists_linearMap_analyticHom h' γ).choose

/-- The linear lift of `γ` covers `γ`. -/
@[simp]
theorem apply_analyticLift (h : IsUniformization e) (h' : IsUniformization e')
    (γ : ContMDiffMonoidMorphism 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (Points (R := ℂ) A.hom)
      (Points (R := ℂ) B.hom)) (v : V) :
    e' (h.analyticLift h' γ v) = .ofMul (γ (e v).toMul) :=
  (h.exists_linearMap_analyticHom h' γ).choose_spec v

/-- The linear lift of `γ` is the only `ℂ`-linear map that covers `γ`. -/
theorem eq_analyticLift (h : IsUniformization e) (h' : IsUniformization e')
    (γ : ContMDiffMonoidMorphism 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (Points (R := ℂ) A.hom)
      (Points (R := ℂ) B.hom)) {F : V →ₗ[ℂ] V'} (hF : ∀ v, e' (F v) = .ofMul (γ (e v).toMul)) :
    F = h.analyticLift h' γ :=
  h'.linearMap_ext fun v ↦ by rw [hF, apply_analyticLift]

/-- The linear lift of the identity, for one uniformisation, is the identity. -/
@[simp]
theorem analyticLift_id (h : IsUniformization e) :
    h.analyticLift h (.id : ContMDiffMonoidMorphism 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (Points (R := ℂ) A.hom) (Points (R := ℂ) A.hom)) = LinearMap.id :=
  (h.eq_analyticLift h _ fun v ↦ by simp).symm

/-- The linear lift of the trivial homomorphism is zero. -/
@[simp]
theorem analyticLift_one (h : IsUniformization e) (h' : IsUniformization e') :
    h.analyticLift h' (1 : ContMDiffMonoidMorphism 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω
      (Points (R := ℂ) A.hom) (Points (R := ℂ) B.hom)) = 0 :=
  (h.eq_analyticLift h' _ fun v ↦ by simp).symm

/-- The linear lift of a composite is the composite of the linear lifts. -/
theorem analyticLift_comp {C : Over (Spec (.of ℂ))} [GrpObj C] {r : ℕ}
    [SmoothOfRelativeDimension r C.hom] {V'' : Type*} [NormedAddCommGroup V'']
    [NormedSpace ℂ V''] {e'' : V'' →+ Additive (Points (R := ℂ) C.hom)}
    (h : IsUniformization e) (h' : IsUniformization e') (h'' : IsUniformization e'')
    (δ : ContMDiffMonoidMorphism 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin r → ℂ) ω (Points (R := ℂ) B.hom)
      (Points (R := ℂ) C.hom))
    (γ : ContMDiffMonoidMorphism 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (Points (R := ℂ) A.hom)
      (Points (R := ℂ) B.hom)) :
    h.analyticLift h'' (δ.comp γ) = h'.analyticLift h'' δ ∘ₗ h.analyticLift h' γ :=
  (h.eq_analyticLift h'' _ fun v ↦ by simp).symm

/-- The linear lift of a holomorphic homomorphism maps the kernel of the first uniformisation into
the kernel of the second. -/
theorem analyticLift_mem_ker (h : IsUniformization e) (h' : IsUniformization e')
    (γ : ContMDiffMonoidMorphism 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (Points (R := ℂ) A.hom)
      (Points (R := ℂ) B.hom)) {v : V} (hv : v ∈ e.ker) : h.analyticLift h' γ v ∈ e'.ker := by
  rw [AddMonoidHom.mem_ker] at hv ⊢
  rw [apply_analyticLift, hv, toMul_zero, map_one, ofMul_one]

variable (n m) in
/-- For the action on points of a homomorphism `g : A ⟶ B` of group schemes, the linear lift is
`IsUniformization.linearLift`. -/
@[simp]
theorem analyticLift_mapContMDiffMonoidMorphism (h : IsUniformization e)
    (h' : IsUniformization e') (g : A ⟶ B) [IsMonHom g] :
    h.analyticLift h' (mapContMDiffMonoidMorphism n m g) = h.linearLift h' g :=
  h.eq_linearLift h' g fun v ↦ by rw [apply_analyticLift, mapContMDiffMonoidMorphism_apply]

/-- **Linear lifts are derivatives.** For a holomorphic homomorphism `γ : A(ℂ) → B(ℂ)` of
uniformised groups of points, the linear lift of `γ` between the uniformising spaces corresponds to
the derivative of `γ` at `1` between the tangent spaces. -/
theorem tangentEquiv_analyticLift (h : IsUniformization e) (h' : IsUniformization e')
    (γ : ContMDiffMonoidMorphism 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (Points (R := ℂ) A.hom)
      (Points (R := ℂ) B.hom)) (v : V) :
    h'.tangentEquiv m (h.analyticLift h' γ v) =
      mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) γ 1 (h.tangentEquiv n v) := by
  have : FiniteDimensional ℂ V := h.finiteDimensional n
  have hF : HasMFDerivAt 𝓘(ℂ, V) 𝓘(ℂ, V') (h.analyticLift h' γ) 0
      (h.analyticLift h' γ).toContinuousLinearMap :=
    (h.analyticLift h' γ).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  -- `h.analyticLift h' γ` is its own derivative; the tangent spaces of `V` and `V'` are by
  -- definition `V` and `V'`.
  have hFv : mfderiv 𝓘(ℂ, V) 𝓘(ℂ, V') (h.analyticLift h' γ) 0 v = h.analyticLift h' γ v :=
    DFunLike.congr_fun hF.mfderiv v
  -- Both sides are the derivative at `0` of `e' ∘ analyticLift γ = γ ∘ e`.
  have hl := mfderiv_comp_apply_of_eq 0 ((h'.contMDiff (n := m) 0).mdifferentiableAt (by simp))
    hF.mdifferentiableAt (map_zero (h.analyticLift h' γ)) v
  have hr := mfderiv_comp_apply_of_eq 0 (y := (1 : Points (R := ℂ) A.hom))
    ((γ.contMDiff_toFun 1).mdifferentiableAt (by simp))
    ((h.contMDiff (n := n) 0).mdifferentiableAt (by simp)) (by simp) v
  have hfun : (fun v ↦ (e' v).toMul) ∘ h.analyticLift h' γ = γ ∘ fun v ↦ (e v).toMul :=
    funext fun v ↦ by simp
  rw [hFv, hfun] at hl
  rw [tangentEquiv_apply, tangentEquiv_apply]
  exact hl.symm.trans hr

/-- For a homomorphism `g : A ⟶ B` of uniformised group schemes, the linear lift of `g` between the
uniformising spaces corresponds to the derivative of `g` at `1` between the tangent spaces. -/
theorem tangentEquiv_linearLift (h : IsUniformization e) (h' : IsUniformization e') (g : A ⟶ B)
    [IsMonHom g] (v : V) :
    h'.tangentEquiv m (h.linearLift h' g v) =
      mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) (map (R := ℂ) g.left (Over.w g)) 1
        (h.tangentEquiv n v) := by
  rw [← analyticLift_mapContMDiffMonoidMorphism n m, tangentEquiv_analyticLift,
    funext (mapContMDiffMonoidMorphism_apply (n := n) (m := m) g)]

end Map

end IsUniformization

end TauCeti.SchemePointTopology
