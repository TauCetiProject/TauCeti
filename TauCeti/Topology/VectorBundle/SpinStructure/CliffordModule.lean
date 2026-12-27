/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Geometric
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.HalfSpin
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Neg
public import TauCeti.Topology.VectorBundle.Associated.Equiv
public import TauCeti.Topology.VectorBundle.Associated.Metric
public import TauCeti.Topology.VectorBundle.Associated.Pullback
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic

/-!
# Spinor bundles of Spin structures

Let `s` be a Spin structure of rank `n` on a real vector bundle `E → X` with fibre inner products
(`TauCeti.SpinStructure`), with principal `Spin(n)`-bundle `P`. This file constructs the bundles
of Clifford modules associated to `P`, with their Hermitian metrics and Clifford multiplication by
the vectors of `E`.

**The model.** Fix a Hermitian Clifford module of the negative form on `ℝⁿ`: a quadratic form `Q`
on `EuclideanSpace ℝ (Fin n)` with `Q v = -‖v‖²`, a finite-dimensional complex inner product space
`W`, and a real algebra map `ρ : Cℓ(ℝⁿ, Q) → End_ℂ(W)` by which every vector acts
skew-adjointly. The compact group `Spin(n)`, the Spin group of the positive form
`realCliffordForm n 0`, is compared with the Spin group of `Q` along the standard basis
(`OrthonormalBasis.realSpinGroupEquiv`); through this comparison it acts on `W` by `g ↦ ρ(g)`
(`TauCeti.SpinorModel`). The action is continuous and unitary, since Spin elements satisfy
`g* g = 1` for the Clifford conjugation, which `ρ` turns into the adjoint. In positive rank the
central element `-1` of `Spin(n)` acts by `-1` (`TauCeti.SpinorModel.negOne_smul`), so the action
does not factor through `SO(n)`. Clifford multiplication `c(v) = ρ(ι v)` is equivariant when
`Spin(n)` acts on vectors by its rotation `g ↦ (v ↦ g v g⁻¹)`
(`TauCeti.SpinorModel.smul_cliffordMul`).

**The spinor bundle.** The associated bundle `S = P ×_{Spin(n)} W`
(`TauCeti.SpinStructure.spinorBundle`) is a Hermitian vector bundle of complex rank `dim_ℂ W`.
A point `p` of `P` over `x` gives an orthonormal frame `ℝⁿ ≃ E x`
(`TauCeti.OrthonormalFrameLift.frameAt`), and Clifford multiplication
`c(v) : S_x → S_x` by `v ∈ E x` (`TauCeti.SpinStructure.cliffordMul`) is model Clifford
multiplication by the coordinates of `v` in that frame: `c(v) [p, ψ] = [p, c(p⁻¹ v) ψ]`
(`TauCeti.SpinStructure.cliffordMul_mk`). This does not depend on `p`, because the frame of
`p • g` is the frame of `p` precomposed with the rotation of `g`. It satisfies the Clifford relation
`c(v) c(w) + c(w) c(v) = -2 ⟪v, w⟫`, and each `c(v)` is skew-adjoint and scales norms by `‖v‖`.
For the irreducible module `W` of the complexified Clifford algebra this is the complex spinor
bundle of `s`; Lawson and Michelsohn associate such a spinor bundle to every Clifford module `W`.

**Naturality.** An equivalence `φ : s ≃ t` of Spin structures
(`TauCeti.OrthonormalFrameLift.Equiv`) keeps the frames of `E`, so the unitary isomorphism
`[p, ψ] ↦ [φ p, ψ]` of spinor bundles intertwines Clifford multiplication
(`TauCeti.OrthonormalFrameLift.Equiv.cliffordMul_associatedContinuousLinearEquiv`). The spinor
bundle of a pullback `f^* s` is identified with the pullback of the spinor bundle by the
isometries `[p, ψ] ↦ [p, ψ]`, which intertwine Clifford multiplication
(`TauCeti.SpinStructure.cliffordMul_pullbackLinearIsometryEquiv`), and the transport of `s` along
fibrewise isometries `Φ x : E x ≃ E' x` has the same spinor bundle, on which Clifford
multiplication by `Φ x v` is that of `s` by `v` (`TauCeti.SpinStructure.cliffordMul_map`).

## Main definitions

* `TauCeti.SpinorModel hQ ρ hρ`: the Hermitian Clifford module `W` with its action of `Spin(n)`.
* `TauCeti.SpinorModel.cliffordMul`: model Clifford multiplication `c(v) = ρ(ι v)`.
* `TauCeti.SpinStructure.spinorBundle`: the spinor bundle `P ×_{Spin(n)} W` of a Spin structure.
* `TauCeti.SpinStructure.cliffordMul`: Clifford multiplication `E x → End_ℂ(S_x)`.

## Main results

* `TauCeti.SpinorModel.inner_smul_smul`: `Spin(n)` acts unitarily on the model.
* `TauCeti.SpinorModel.negOne_smul`: the central element `-1` acts by `-1`.
* `TauCeti.SpinorModel.smul_cliffordMul`: `g • c(v) ψ = c(g v g⁻¹) (g • ψ)`.
* `TauCeti.SpinStructure.finrank_spinorBundle`: the spinor bundle has complex rank `dim_ℂ W`.
* `TauCeti.SpinStructure.mk_negOne_smul_spinorBundle`: `[p • (-1), ψ] = -[p, ψ]`.
* `TauCeti.SpinStructure.cliffordMul_mk`: Clifford multiplication in every frame.
* `TauCeti.SpinStructure.cliffordMul_cliffordMul_add_swap`: the Clifford
  relation `c(v) c(w) + c(w) c(v) = -2 ⟪v, w⟫`, and
  `TauCeti.SpinStructure.cliffordMul_cliffordMul`: `c(v) c(v) = -‖v‖²`.
* `TauCeti.SpinStructure.inner_cliffordMul_left`: `c(v)` is skew-adjoint.
* `TauCeti.SpinStructure.norm_cliffordMul`: `‖c(v) ψ‖ = ‖v‖ ‖ψ‖`.
* `TauCeti.OrthonormalFrameLift.Equiv.cliffordMul_associatedContinuousLinearEquiv`,
  `TauCeti.SpinStructure.cliffordMul_pullbackLinearIsometryEquiv`,
  `TauCeti.SpinStructure.cliffordMul_map`: Clifford multiplication is natural under equivalences
  of Spin structures, pullbacks and bundle isometries.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §3.
-/

public section

noncomputable section

open Bundle MulOpposite Module CliffordAlgebra TauCeti.CliffordAlgebra
open scoped InnerProductSpace

universe w

namespace TauCeti

/-! ### The model spinors -/

variable {n : ℕ} {Q : QuadraticForm ℝ (EuclideanSpace ℝ (Fin n))} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

/-- The **model spinors** of a Hermitian Clifford module: a finite-dimensional complex inner
product space `W` with a real algebra map `ρ : Cℓ(ℝⁿ, Q) → End_ℂ(W)` for the negative form
`Q v = -‖v‖²`, by which vectors act skew-adjointly, as a type on which the compact group
`Spin(n)` acts by `g ↦ ρ(g)`, through the comparison of `Spin(n)` with the Spin group of `Q` along
the standard basis (`OrthonormalBasis.realSpinGroupEquiv`). The skew-adjointness is recorded so
that the action is unitary. -/
@[expose] def SpinorModel (_hQ : ∀ v, Q v = -‖v‖ ^ 2) (_ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
    (_hρ : ∀ v, LinearMap.adjoint (_ρ (ι Q v)) = -_ρ (ι Q v)) : Type _ :=
  W

namespace SpinorModel

instance instNormedAddCommGroup : NormedAddCommGroup (SpinorModel hQ ρ hρ) :=
  inferInstanceAs (NormedAddCommGroup W)

instance instInnerProductSpace : InnerProductSpace ℂ (SpinorModel hQ ρ hρ) :=
  inferInstanceAs (InnerProductSpace ℂ W)

instance instFiniteDimensional : FiniteDimensional ℂ (SpinorModel hQ ρ hρ) :=
  inferInstanceAs (FiniteDimensional ℂ W)

/-- `Spin(n)` acts on the model spinors by `g ↦ ρ(g)`, through the comparison of `Spin(n)` with
the Spin group of `Q` along the standard basis. -/
instance instDistribMulAction :
    DistribMulAction (realCliffordSpinGroupZero n) (SpinorModel hQ ρ hρ) :=
  DistribMulAction.compHom W (ρ.toMonoidHom.comp ((spinGroup Q).subtype.comp
    ((EuclideanSpace.basisFun (Fin n) ℝ).realSpinGroupEquiv hQ).toMonoidHom))

variable {hQ ρ hρ}

/-- The model spinors as vectors of the Clifford module `W`. -/
def toModule : SpinorModel hQ ρ hρ ≃ₗᵢ[ℂ] W :=
  LinearIsometryEquiv.refl ℂ W

/-- `g ∈ Spin(n)` acts on the model spinors by `ρ(g)`, for `g` read in the Spin group of `Q` along
the standard basis. -/
@[simp]
theorem toModule_smul (g : realCliffordSpinGroupZero n) (ψ : SpinorModel hQ ρ hρ) :
    toModule (g • ψ) =
      ρ ((EuclideanSpace.basisFun (Fin n) ℝ).realSpinGroupEquiv hQ g) (toModule ψ) :=
  (rfl)

instance instSMulCommClass : SMulCommClass (realCliffordSpinGroupZero n) ℂ (SpinorModel hQ ρ hρ)
    where
  smul_comm g c ψ := toModule.injective (by
    rw [toModule_smul, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, toModule_smul,
      map_smul])

/-- The action of `Spin(n)` commutes with real scalars, so the spinor bundles are real vector
bundles. -/
instance instSMulCommClassReal :
    SMulCommClass (realCliffordSpinGroupZero n) ℝ (SpinorModel hQ ρ hρ) where
  smul_comm g c ψ := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]

instance instContinuousSMul : ContinuousSMul (realCliffordSpinGroupZero n) (SpinorModel hQ ρ hρ)
    where
  continuous_smul := by
    -- `ρ` is a linear map out of the finite-dimensional Clifford algebra, hence continuous into
    -- the continuous endomorphisms of `W`, and evaluation is jointly continuous.
    have hρ' : Continuous fun a : CliffordAlgebra Q ↦ LinearMap.toContinuousLinearMap (ρ a) :=
      IsModuleTopology.continuous_of_linearMap
        ((LinearMap.toContinuousLinearMap.toLinearMap.restrictScalars ℝ) ∘ₗ ρ.toLinearMap)
    have hσ : Continuous fun g : realCliffordSpinGroupZero n ↦
        ((EuclideanSpace.basisFun (Fin n) ℝ).realSpinGroupEquiv hQ g : CliffordAlgebra Q) :=
      continuous_subtypeVal.comp
        ((EuclideanSpace.basisFun (Fin n) ℝ).continuous_realSpinGroupEquiv hQ)
    exact ((hρ'.comp hσ).comp continuous_fst).clm_apply continuous_snd

/-- **`Spin(n)` acts unitarily on the model spinors**: `⟪g • ψ, g • φ⟫ = ⟪ψ, φ⟫`. -/
theorem inner_smul_smul (g : realCliffordSpinGroupZero n) (ψ φ : SpinorModel hQ ρ hρ) :
    ⟪g • ψ, g • φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  inner_map_apply_map_apply_of_mem_spinGroup hρ
    ((EuclideanSpace.basisFun (Fin n) ℝ).realSpinGroupEquiv hQ g).property
      (toModule ψ) (toModule φ)

instance instIsIsometricSMul : IsIsometricSMul (realCliffordSpinGroupZero n) (SpinorModel hQ ρ hρ)
    where
  isometry_smul g := AddMonoidHomClass.isometry_of_norm (DistribSMul.toAddMonoidHom _ g)
    fun ψ ↦ by
      rw [DistribSMul.toAddMonoidHom_apply, @norm_eq_sqrt_re_inner ℂ,
        @norm_eq_sqrt_re_inner ℂ, inner_smul_smul]

/-- **The central element `-1` of `Spin(n)` acts by `-1`** on the model spinors, in positive rank:
the action of `Spin(n)` does not factor through `SO(n)`. -/
@[simp]
theorem negOne_smul [NeZero n] (ψ : SpinorModel hQ ρ hρ) :
    spinGroup.negOne (realCliffordForm n 0) (nondegenerate_realCliffordForm n 0).ne_zero • ψ =
      -ψ := by
  apply toModule.injective
  rw [toModule_smul, OrthonormalBasis.realSpinGroupEquiv_negOne _ hQ _
    ((EuclideanSpace.basisFun (Fin n) ℝ).ne_zero_of_neg_norm_sq hQ), spinGroup.coe_negOne,
    map_neg, map_one, LinearMap.neg_apply, one_apply_eq_self, map_neg]

/-- **Model Clifford multiplication** `c(v) = ρ(ι v)` on the model spinors, by
`v ∈ EuclideanSpace ℝ (Fin n)`. -/
def cliffordMul : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] SpinorModel hQ ρ hρ →ₗ[ℂ] SpinorModel hQ ρ hρ :=
  ((LinearEquiv.conj (toModule (hQ := hQ) (ρ := ρ) (hρ := hρ)).symm.toLinearEquiv).toLinearMap
    |>.restrictScalars ℝ) ∘ₗ ρ.toLinearMap ∘ₗ ι Q

/-- Model Clifford multiplication is the Clifford action `ρ(ι v)` on the vectors of `W`. -/
@[simp]
theorem toModule_cliffordMul (v : EuclideanSpace ℝ (Fin n)) (ψ : SpinorModel hQ ρ hρ) :
    toModule (cliffordMul v ψ) = ρ (ι Q v) (toModule ψ) :=
  (rfl)

/-- **Clifford equivariance of the model spinors**: Clifford multiplication intertwines the action
of `Spin(n)` when it acts on vectors by its rotation `v ↦ g v g⁻¹`:
`g • c(v) ψ = c(g v g⁻¹) (g • ψ)`. -/
theorem smul_cliffordMul (g : realCliffordSpinGroupZero n) (v : Fin n → ℝ)
    (ψ : SpinorModel hQ ρ hρ) :
    g • cliffordMul (WithLp.toLp 2 v) ψ =
      cliffordMul (WithLp.toLp 2 (spinVectorAction (realCliffordForm n 0) g v)) (g • ψ) := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb : ∀ x : Fin (n + 0) → ℝ, b.negRealCliffordFormIsometryEquiv hQ x = WithLp.toLp 2 x :=
    fun x ↦ by
      rw [OrthonormalBasis.negRealCliffordFormIsometryEquiv_apply_eq_repr_symm,
        LinearIsometryEquiv.symm_apply_eq]
      ext i
      simp [b]
  have hv := b.spinVectorAction_realSpinGroupEquiv hQ g v
  rw [hb, hb] at hv
  apply toModule.injective
  rw [toModule_smul, toModule_cliffordMul, toModule_cliffordMul, toModule_smul, ← hv,
    ← mul_apply_eq_comp, ← map_mul, ← ι_spinVectorAction_apply_mul, map_mul, mul_apply_eq_comp]

/-- **The polarized Clifford relation** on the model spinors:
`c(v) c(w) + c(w) c(v) = -2 ⟪v, w⟫`. -/
theorem cliffordMul_cliffordMul_add_swap (v w : EuclideanSpace ℝ (Fin n))
    (ψ : SpinorModel hQ ρ hρ) :
    cliffordMul v (cliffordMul w ψ) + cliffordMul w (cliffordMul v ψ) =
      ((-2 * ⟪v, w⟫_ℝ : ℝ) : ℂ) • ψ := by
  apply toModule.injective
  simpa using LinearMap.congr_fun
    ((AlgHom.isGeometricClifford_iff_adjoint.2 ⟨hQ, hρ⟩).map_ι_mul_map_ι_add_swap v w)
    (toModule ψ)

/-- **The Clifford relation** on the model spinors: `c(v) c(v) = -‖v‖²`. -/
theorem cliffordMul_cliffordMul (v : EuclideanSpace ℝ (Fin n)) (ψ : SpinorModel hQ ρ hρ) :
    cliffordMul v (cliffordMul v ψ) = ((-‖v‖ ^ 2 : ℝ) : ℂ) • ψ := by
  apply toModule.injective
  rw [toModule_cliffordMul, toModule_cliffordMul, map_ι_apply_map_ι_apply, hQ,
    LinearIsometryEquiv.map_smul]

/-- **Model Clifford multiplication is skew-adjoint**: `⟪c(v) ψ, φ⟫ = -⟪ψ, c(v) φ⟫`. -/
theorem inner_cliffordMul_left (v : EuclideanSpace ℝ (Fin n)) (ψ φ : SpinorModel hQ ρ hρ) :
    ⟪cliffordMul v ψ, φ⟫_ℂ = -⟪ψ, cliffordMul v φ⟫_ℂ := by
  rw [← LinearIsometryEquiv.inner_map_map toModule, ← LinearIsometryEquiv.inner_map_map toModule ψ,
    toModule_cliffordMul, toModule_cliffordMul, ← LinearMap.adjoint_inner_right, hρ,
    LinearMap.neg_apply, inner_neg_right]

/-- Model Clifford multiplication scales norms by `‖v‖`: `‖c(v) ψ‖ = ‖v‖ ‖ψ‖`. -/
theorem norm_cliffordMul (v : EuclideanSpace ℝ (Fin n)) (ψ : SpinorModel hQ ρ hρ) :
    ‖cliffordMul v ψ‖ = ‖v‖ * ‖ψ‖ := by
  rw [← LinearIsometryEquiv.norm_map toModule, ← LinearIsometryEquiv.norm_map toModule ψ,
    toModule_cliffordMul, norm_map_ι_apply hQ hρ]

end SpinorModel

/-! ### The spinor bundle -/

namespace SpinStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

/-- The **spinor bundle** `S = P ×_{Spin(n)} W` of a Spin structure of rank `n`: the Hermitian
vector bundle associated to its principal `Spin(n)`-bundle by the action of `Spin(n)` on a model
Hermitian Clifford module `W` of the negative form on `ℝⁿ` (`TauCeti.SpinorModel`). For the
irreducible module of the complexified Clifford algebra this is the complex spinor bundle. -/
abbrev spinorBundle (s : SpinStructure F E n) : X → Type _ :=
  AssociatedBundle (realCliffordSpinGroupZero n) s.P (SpinorModel hQ ρ hρ)

variable {hQ ρ hρ}

/-- Each fibre of the spinor bundle has the complex dimension of the model Clifford module. -/
theorem finrank_spinorBundle (s : SpinStructure F E n) (x : X) :
    finrank ℂ (s.spinorBundle hQ ρ hρ x) = finrank ℂ W := by
  rw [AssociatedBundle.finrank_eq ℂ (realCliffordSpinGroupZero n),
    SpinorModel.toModule.toLinearEquiv.finrank_eq]

/-- **The central element `-1` of `Spin(n)` acts by `-1` on the spinors**: `[p • (-1), ψ]` is
`-[p, ψ]`, in positive rank. -/
theorem mk_negOne_smul_spinorBundle [NeZero n] (s : SpinStructure F E n) {x : X} (p : s.P x)
    (ψ : SpinorModel hQ ρ hρ) :
    AssociatedBundle.mk _ (op (spinGroup.negOne (realCliffordForm n 0)
        (nondegenerate_realCliffordForm n 0).ne_zero) • p) ψ =
      -(AssociatedBundle.mk _ p ψ : s.spinorBundle hQ ρ hρ x) := by
  rw [AssociatedBundle.mk_smul, SpinorModel.negOne_smul, AssociatedBundle.mk_neg]

/-! ### Clifford multiplication -/

/-- Changing the point `p` of the principal bundle by `g ∈ Spin(n)` rotates the coordinates of a
vector by `g`: the coordinates of `v` in the frame `p` are the rotated coordinates of `v` in the
frame `p • g`. -/
private theorem toLp_spinVectorAction_frameAt_smul_symm (s : SpinStructure F E n) {x : X}
    (p : s.P x) (g : realCliffordSpinGroupZero n) (v : E x) :
    WithLp.toLp 2 (spinVectorAction (realCliffordForm n 0) g ((s.frameAt (op g • p)).symm v).ofLp) =
      (s.frameAt p).symm v := by
  have h := s.frameAt_smul p g ((s.frameAt (op g • p)).symm v).ofLp
  rw [WithLp.toLp_ofLp, LinearIsometryEquiv.apply_symm_apply] at h
  conv_rhs => rw [h]
  rw [LinearIsometryEquiv.symm_apply_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
    coe_spinToSpecialOrthogonal_apply]

/-- **Clifford multiplication** `c(v) : S_x → S_x` on the spinor bundle of a Spin structure, for
`v ∈ E x`: in a frame `p` it is model Clifford multiplication by the coordinates of `v` in the
orthonormal frame of `E x` at `p` (`TauCeti.SpinStructure.cliffordMul_mk`), which does not depend
on `p`. It is defined in a chosen frame. -/
def cliffordMul (s : SpinStructure F E n) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (x : X) :
    E x →ₗ[ℝ] s.spinorBundle hQ ρ hρ x →ₗ[ℂ] s.spinorBundle hQ ρ hρ x :=
  let p : s.P x := Classical.arbitrary _
  ((LinearEquiv.arrowCongr
      (AssociatedBundle.mkLinearIsometryEquiv ℂ (realCliffordSpinGroupZero n) p).toLinearEquiv
      (AssociatedBundle.mkLinearIsometryEquiv ℂ (realCliffordSpinGroupZero n) p).toLinearEquiv
      ).toLinearMap.restrictScalars ℝ) ∘ₗ SpinorModel.cliffordMul ∘ₗ
    (s.frameAt p).symm.toLinearEquiv.toLinearMap

/-- **Clifford multiplication in a frame**: `c(v) [p, ψ] = [p, c(p⁻¹ v) ψ]` for every point `p` of
the principal bundle over `x`, where `p⁻¹ v` are the coordinates of `v` in the orthonormal frame of
`E x` at `p`. -/
@[simp]
theorem cliffordMul_mk (s : SpinStructure F E n) {x : X} (p : s.P x) (v : E x)
    (ψ : SpinorModel hQ ρ hρ) :
    s.cliffordMul hQ ρ hρ x v (AssociatedBundle.mk _ p ψ) =
      AssociatedBundle.mk _ p (SpinorModel.cliffordMul ((s.frameAt p).symm v) ψ) := by
  simp only [cliffordMul, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_toLinearMap, LinearEquiv.arrowCongr_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, AssociatedBundle.mkLinearIsometryEquiv_apply]
  -- Compare the chosen frame `p₀` with `p = p₀ • g`.
  generalize (Classical.arbitrary (s.P x)) = p₀
  set g := PrincipalBundle.division (realCliffordSpinGroupZero n) p₀ p
  have hp : op g • p₀ = p := PrincipalBundle.smul_division p₀ p
  conv_rhs => rw [← hp, AssociatedBundle.mk_smul,
    ← WithLp.toLp_ofLp 2 ((s.frameAt (op g • p₀)).symm v), SpinorModel.smul_cliffordMul,
    toLp_spinVectorAction_frameAt_smul_symm]
  exact congrArg _ (congrArg _ (AssociatedBundle.mkLinearIsometryEquiv_symm_apply_mk p₀ p ψ))

/-- **The polarized Clifford relation** on the spinor bundle:
`c(v) c(w) + c(w) c(v) = -2 ⟪v, w⟫`. -/
theorem cliffordMul_cliffordMul_add_swap (s : SpinStructure F E n) {x : X}
    (v w : E x) (ψ : s.spinorBundle hQ ρ hρ x) :
    s.cliffordMul hQ ρ hρ x v (s.cliffordMul hQ ρ hρ x w ψ) +
        s.cliffordMul hQ ρ hρ x w (s.cliffordMul hQ ρ hρ x v ψ) =
      ((-2 * ⟪v, w⟫_ℝ : ℝ) : ℂ) • ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [cliffordMul_mk, cliffordMul_mk, cliffordMul_mk, cliffordMul_mk, ← AssociatedBundle.mk_add,
    SpinorModel.cliffordMul_cliffordMul_add_swap,
    LinearIsometryEquiv.inner_map_map, AssociatedBundle.mk_smul_scalar]

/-- **The Clifford relation** `c(v) c(v) = -‖v‖²` on the spinor bundle. -/
theorem cliffordMul_cliffordMul (s : SpinStructure F E n) {x : X} (v : E x)
    (ψ : s.spinorBundle hQ ρ hρ x) :
    s.cliffordMul hQ ρ hρ x v (s.cliffordMul hQ ρ hρ x v ψ) = ((-‖v‖ ^ 2 : ℝ) : ℂ) • ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [cliffordMul_mk, cliffordMul_mk, SpinorModel.cliffordMul_cliffordMul,
    LinearIsometryEquiv.norm_map, AssociatedBundle.mk_smul_scalar]

/-- **Clifford multiplication is skew-adjoint**: `⟪c(v) ψ, φ⟫ = -⟪ψ, c(v) φ⟫`. -/
theorem inner_cliffordMul_left (s : SpinStructure F E n) {x : X} (v : E x)
    (ψ φ : s.spinorBundle hQ ρ hρ x) :
    ⟪s.cliffordMul hQ ρ hρ x v ψ, φ⟫_ℂ = -⟪ψ, s.cliffordMul hQ ρ hρ x v φ⟫_ℂ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  obtain ⟨φ, rfl⟩ := (AssociatedBundle.mk_bijective (G := realCliffordSpinGroupZero n)
    (F := SpinorModel hQ ρ hρ) p).2 φ
  rw [cliffordMul_mk, cliffordMul_mk, AssociatedBundle.inner_mk, AssociatedBundle.inner_mk,
    SpinorModel.inner_cliffordMul_left]

/-- Clifford multiplication scales norms by `‖v‖`: `‖c(v) ψ‖ = ‖v‖ ‖ψ‖`. -/
theorem norm_cliffordMul (s : SpinStructure F E n) {x : X} (v : E x)
    (ψ : s.spinorBundle hQ ρ hρ x) :
    ‖s.cliffordMul hQ ρ hρ x v ψ‖ = ‖v‖ * ‖ψ‖ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [cliffordMul_mk, AssociatedBundle.norm_mk, AssociatedBundle.norm_mk,
    SpinorModel.norm_cliffordMul, LinearIsometryEquiv.norm_map]

/-! ### Naturality -/

/-- **Equivalences of Spin structures intertwine Clifford multiplication.** The unitary
isomorphism `[p, ψ] ↦ [φ p, ψ]` of spinor bundles induced by an equivalence `φ : s ≃ t`
(`TauCeti.PrincipalBundle.Equiv.associatedContinuousLinearEquiv`) satisfies
`c(v) (φ ψ) = φ (c(v) ψ)` for every `v ∈ E x`. -/
@[simp]
theorem cliffordMul_associatedContinuousLinearEquiv {s t : SpinStructure F E n} (φ : s.Equiv t)
    {x : X} (v : E x) (ψ : s.spinorBundle hQ ρ hρ x) :
    t.cliffordMul hQ ρ hρ x v (φ.associatedContinuousLinearEquiv ℂ (SpinorModel hQ ρ hρ) x ψ) =
      φ.associatedContinuousLinearEquiv ℂ (SpinorModel hQ ρ hρ) x
        (s.cliffordMul hQ ρ hρ x v ψ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk, cliffordMul_mk, cliffordMul_mk,
    PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    OrthonormalFrameLift.Equiv.frameAt_toEquiv]

section Pullback

variable {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]

/-- **Clifford multiplication is natural under pullback.** The isometric comparison
`[p, ψ] ↦ [p, ψ]` from the spinors of the pullback `f^* s` at `y` to those of `s` at `f y`
(`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv`) intertwines Clifford multiplication by
`v ∈ (f *ᵖ E) y = E (f y)`. -/
@[simp]
theorem cliffordMul_pullbackLinearIsometryEquiv (s : SpinStructure F E n) (f : K) {y : Y}
    (v : E (f y)) (ψ : spinorBundle hQ ρ hρ (s.pullback f) y) :
    s.cliffordMul hQ ρ hρ (f y) v (AssociatedBundle.pullbackLinearIsometryEquiv ℂ f y ψ) =
      AssociatedBundle.pullbackLinearIsometryEquiv ℂ f y
        (cliffordMul (s.pullback f) hQ ρ hρ y v ψ) := by
  obtain ⟨p⟩ := s.nonempty_P (f y)
  obtain ⟨ψ, rfl⟩ := (AssociatedBundle.mk_bijective (G := realCliffordSpinGroupZero n)
    (P := (s.pullback f).P) (F := SpinorModel hQ ρ hρ) p).2 ψ
  -- The principal bundle of `s.pullback f` is `f *ᵖ s.P` only after unfolding `pullback`, so the
  -- frame formulas and the comparison of classes are applied by unification rather than by `rw`.
  refine (congrArg _ (AssociatedBundle.pullbackLinearIsometryEquiv_mk f y p ψ)).trans ?_
  refine (cliffordMul_mk s p v ψ).trans ?_
  refine Eq.trans ?_ (congrArg _ (cliffordMul_mk (s.pullback f) (x := y) p v ψ)).symm
  rw [OrthonormalFrameLift.frameAt_pullback]
  exact (AssociatedBundle.pullbackLinearIsometryEquiv_mk f y p _).symm

end Pullback

section Map

variable {F' : Type*} {E' : X → Type w} [TopologicalSpace (TotalSpace F' E')]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  {Φ : ∀ x, E x ≃ₗᵢ[ℝ] E' x}
  {hΦ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, Φ v.proj v.snd⟩ : TotalSpace F' E')}

/-- **Clifford multiplication is natural under isometries.** The transport `s.map Φ hΦ` of `s`
along fibrewise isometries `Φ x : E x ≃ E' x` has the spinor bundle of `s`, and on it Clifford
multiplication by `Φ x v` is Clifford multiplication of `s` by `v`. -/
@[simp]
theorem cliffordMul_map (s : SpinStructure F E n) {x : X} (v : E x)
    (ψ : s.spinorBundle hQ ρ hρ x) :
    cliffordMul (s.map Φ hΦ) hQ ρ hρ x (Φ x v) ψ = s.cliffordMul hQ ρ hρ x v ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  -- The principal bundle of `s.map Φ hΦ` is `s.P` only after unfolding `map`, so its frame
  -- formula is applied by unification rather than by `rw`.
  refine (cliffordMul_mk (s.map Φ hΦ) (x := x) p (Φ x v) ψ).trans ?_
  rw [OrthonormalFrameLift.frameAt_map, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply, cliffordMul_mk]
  -- The two sides are the same class, read in `(s.map Φ hΦ).P` and in `s.P`.
  rfl

end Map

end SpinStructure

end TauCeti
