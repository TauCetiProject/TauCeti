/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Geometric
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.HalfSpin
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Neg
public import TauCeti.Topology.VectorBundle.Associated.Equiv
public import TauCeti.Topology.VectorBundle.Associated.Metric
public import TauCeti.Topology.VectorBundle.Associated.Pullback
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.VectorBilinearMap
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic
import TauCeti.Analysis.InnerProductSpace.IsometricSMul
import TauCeti.Analysis.Normed.Module.FiniteDimension.ContinuousSMul

/-!
# Spinor bundles of Spin structures

Let `s` be a Spin structure of rank `n` on a real vector bundle `E → X` with fibre inner products
(`TauCeti.SpinStructure`), with principal `Spin(n)`-bundle `P`. This file constructs the bundles
of Clifford modules associated to `P`, with their Hermitian metrics and Clifford multiplication by
the vectors of `E`.

**The model.** Fix a Hermitian Clifford module of the negative form on a real inner product space
`V` with an orthonormal basis `b` indexed by `Fin n`: a quadratic form `Q` on `V` with
`Q v = -‖v‖²`, a finite-dimensional complex inner product space `W`, and a real algebra map
`ρ : Cℓ(V, Q) → End_ℂ(W)` by which every vector acts skew-adjointly. The compact group `Spin(n)`,
the Spin group of the positive form `realCliffordForm n 0`, is compared with the Spin group of `Q`
along `b` (`OrthonormalBasis.realSpinGroupEquiv`); through this comparison it acts on `W` by
`g ↦ ρ(g)` (`TauCeti.SpinorModel`). The action is continuous and unitary, since Spin elements
satisfy `g* g = 1` for the Clifford conjugation, which `ρ` turns into the adjoint. In positive
rank the central element `-1` of `Spin(n)` acts by `-1` (`TauCeti.SpinorModel.negOne_smul`), so for
`W ≠ 0` the action does not factor through `SO(n)`. Clifford multiplication
`c(v) = ρ(ι v)` by `v ∈ V` is equivariant when `Spin(n)` acts on `V` by the rotation `v ↦ g v g⁻¹`
of its image in the Spin group of `Q` (`TauCeti.SpinorModel.smul_cliffordMul`).

**The spinor bundle.** The associated bundle `S = P ×_{Spin(n)} W`
(`TauCeti.SpinStructure.spinorBundle`) is a Hermitian vector bundle of complex rank `dim_ℂ W`.
A point `p` of `P` over `x` gives an orthonormal frame `ℝⁿ ≃ E x`
(`TauCeti.OrthonormalFrameLift.frameAt`), hence through `b` a linear isometry `κ_p : E x ≃ V`
(`TauCeti.OrthonormalFrameLift.vectorFrame`), and Clifford multiplication
`c(v) : S_x → S_x` by `v ∈ E x` (`TauCeti.SpinStructure.cliffordMul`) is model Clifford
multiplication by `κ_p v`: `c(v) [p, ψ] = [p, c(κ_p v) ψ]`
(`TauCeti.SpinStructure.cliffordMul_mk`). This does not depend on `p`, because model Clifford
multiplication is equivariant and `κ_p` is `κ_{p • g}` followed by the rotation of `g`
(`TauCeti.OrthonormalFrameLift.vectorFrame_smul`); it is the case of Clifford modules of the
multiplication by vectors `TauCeti.OrthonormalFrameLift.vectorBilinearMap`, which also gives its
naturality. It satisfies the Clifford relation `c(v) c(w) + c(w) c(v) = -2 ⟪v, w⟫`, and each `c(v)`
is skew-adjoint and scales norms by `‖v‖`.

For an irreducible module `W` of the complexified Clifford algebra this is the complex spinor
bundle of `s`. For even `n` such a `W` is unique up to isomorphism; for odd `n` there are two, which
agree as representations of `Spin(n)` but have Clifford multiplications of opposite sign. Lawson
and Michelsohn associate such a spinor bundle to every Clifford module `W`.

**Naturality.** An equivalence `φ : s ≃ t` of Spin structures
(`TauCeti.OrthonormalFrameLift.Equiv`) keeps the frames of `E`, so the unitary isomorphism
`[p, ψ] ↦ [φ p, ψ]` of spinor bundles intertwines Clifford multiplication
(`TauCeti.SpinStructure.cliffordMul_associatedContinuousLinearEquiv`). The spinor
bundle of a pullback `f^* s` is identified with the pullback of the spinor bundle by the
isometries `[p, ψ] ↦ [p, ψ]`, which intertwine Clifford multiplication
(`TauCeti.SpinStructure.cliffordMul_pullbackLinearIsometryEquiv`), and the transport of `s` along
fibrewise isometries `Φ x : E x ≃ E' x` has the same spinor bundle, on which Clifford
multiplication by `Φ x v` is that of `s` by `v` (`TauCeti.SpinStructure.cliffordMul_map`).

The model, the spinor bundle, Clifford multiplication, its frame formula and the naturality
lemmas are adapted from the rank-four `Spinᶜ` half-spinor bundles in
`TauCeti.Topology.VectorBundle.SpinStructure.Spinor` (`Orientation.HalfSpinModel`,
`TauCeti.SpinCStructure.halfSpinorBundle` and its Clifford multiplication).

## Main definitions

* `TauCeti.SpinorModel hQ b ρ hρ`: the Hermitian Clifford module `W` with its action of `Spin(n)`.
* `TauCeti.SpinorModel.cliffordMul`: model Clifford multiplication `c(v) = ρ(ι v)`.
* `TauCeti.SpinStructure.spinorBundle`: the spinor bundle `P ×_{Spin(n)} W` of a Spin structure.
* `TauCeti.SpinStructure.cliffordMul`: Clifford multiplication `E x → End_ℂ(S_x)`.

## Main results

* `TauCeti.SpinorModel.inner_smul_smul`: `Spin(n)` acts unitarily on the model.
* `TauCeti.SpinorModel.negOne_smul`: the central element `-1` acts by `-1`, and
  `TauCeti.SpinorModel.realCliffordSpinDoubleCoverZero_inl_smul`: a central sign `ε ∈ ℤ/2` acts by
  the scalar `±1` of the sign character.
* `TauCeti.SpinorModel.smul_cliffordMul`: `g • c(v) ψ = c(g v g⁻¹) (g • ψ)`.
* `TauCeti.SpinStructure.finrank_spinorBundle`: the spinor bundle has complex rank `dim_ℂ W`.
* `TauCeti.SpinStructure.mk_negOne_smul_spinorBundle`: `[p • (-1), ψ] = -[p, ψ]`.
* `TauCeti.SpinStructure.cliffordMul_mk`: Clifford multiplication in every frame.
* `TauCeti.SpinStructure.cliffordMul_cliffordMul_add_swap`: the Clifford
  relation `c(v) c(w) + c(w) c(v) = -2 ⟪v, w⟫`, and
  `TauCeti.SpinStructure.cliffordMul_cliffordMul`: `c(v) c(v) = -‖v‖²`.
* `TauCeti.SpinStructure.inner_cliffordMul_left`: `c(v)` is skew-adjoint.
* `TauCeti.SpinStructure.norm_cliffordMul`: `‖c(v) ψ‖ = ‖v‖ ‖ψ‖`.
* `TauCeti.SpinStructure.cliffordMul_associatedContinuousLinearEquiv`,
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

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  {Q : QuadraticForm ℝ V} (hQ : ∀ v, Q v = -‖v‖ ^ 2) (b : OrthonormalBasis (Fin n) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

/-- The **model spinors** of a Hermitian Clifford module: a finite-dimensional complex inner
product space `W` with a real algebra map `ρ : Cℓ(V, Q) → End_ℂ(W)` for the negative form
`Q v = -‖v‖²`, by which vectors act skew-adjointly, as a type on which the compact group
`Spin(n)` acts by `g ↦ ρ(g)`, through the comparison of `Spin(n)` with the Spin group of `Q` along
the orthonormal basis `b` of `V` (`OrthonormalBasis.realSpinGroupEquiv`). The skew-adjointness is
recorded so that the action is unitary. -/
@[expose] def SpinorModel (_hQ : ∀ v, Q v = -‖v‖ ^ 2) (_b : OrthonormalBasis (Fin n) ℝ V)
    (_ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
    (_hρ : ∀ v, LinearMap.adjoint (_ρ (ι Q v)) = -_ρ (ι Q v)) : Type _ :=
  W

namespace SpinorModel

instance instNormedAddCommGroup : NormedAddCommGroup (SpinorModel hQ b ρ hρ) :=
  inferInstanceAs (NormedAddCommGroup W)

instance instInnerProductSpace : InnerProductSpace ℂ (SpinorModel hQ b ρ hρ) :=
  inferInstanceAs (InnerProductSpace ℂ W)

instance instFiniteDimensional : FiniteDimensional ℂ (SpinorModel hQ b ρ hρ) :=
  inferInstanceAs (FiniteDimensional ℂ W)

/-- `Spin(n)` acts on the model spinors by `g ↦ ρ(g)`, through the comparison of `Spin(n)` with
the Spin group of `Q` along `b`. -/
instance instDistribMulAction :
    DistribMulAction (realCliffordSpinGroupZero n) (SpinorModel hQ b ρ hρ) :=
  DistribMulAction.compHom W (ρ.toMonoidHom.comp ((spinGroup Q).subtype.comp
    (b.realSpinGroupEquiv hQ).toMonoidHom))

variable {hQ b ρ hρ}

/-- The model spinors as vectors of the Clifford module `W`. -/
def toModule : SpinorModel hQ b ρ hρ ≃ₗᵢ[ℂ] W :=
  LinearIsometryEquiv.refl ℂ W

/-- `g ∈ Spin(n)` acts on the model spinors by `ρ(g)`, for `g` read in the Spin group of `Q` along
`b`. -/
@[simp]
theorem toModule_smul (g : realCliffordSpinGroupZero n) (ψ : SpinorModel hQ b ρ hρ) :
    toModule (g • ψ) =
      ρ (b.realSpinGroupEquiv hQ g) (toModule ψ) :=
  (rfl)

instance instSMulCommClass : SMulCommClass (realCliffordSpinGroupZero n) ℂ (SpinorModel hQ b ρ hρ)
    where
  smul_comm g c ψ := toModule.injective (by
    rw [toModule_smul, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, toModule_smul,
      map_smul])

/-- The action of `Spin(n)` commutes with real scalars, so the spinor bundles are real vector
bundles. -/
instance instSMulCommClassReal :
    SMulCommClass (realCliffordSpinGroupZero n) ℝ (SpinorModel hQ b ρ hρ) where
  smul_comm g c ψ := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]

instance instContinuousSMul :
    ContinuousSMul (realCliffordSpinGroupZero n) (SpinorModel hQ b ρ hρ) :=
  continuousSMul_of_continuous_smul_apply ℂ fun ψ ↦
    (continuous_algHom_apply ρ (toModule ψ)).comp
      (continuous_subtypeVal.comp (b.continuous_realSpinGroupEquiv hQ))

/-- **`Spin(n)` acts unitarily on the model spinors**: `⟪g • ψ, g • φ⟫ = ⟪ψ, φ⟫`. -/
theorem inner_smul_smul (g : realCliffordSpinGroupZero n) (ψ φ : SpinorModel hQ b ρ hρ) :
    ⟪g • ψ, g • φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  inner_map_apply_map_apply_of_mem_spinGroup hρ
    (b.realSpinGroupEquiv hQ g).property
      (toModule ψ) (toModule φ)

instance instIsIsometricSMul :
    IsIsometricSMul (realCliffordSpinGroupZero n) (SpinorModel hQ b ρ hρ) :=
  isIsometricSMul_iff_inner_smul_smul.2 inner_smul_smul

/-- **The central element `-1` of `Spin(n)` acts by `-1`** on the model spinors, in positive rank.
So for `W ≠ 0` the action of `Spin(n)` does not factor through `SO(n)`. -/
@[simp]
theorem negOne_smul [NeZero n] (ψ : SpinorModel hQ b ρ hρ) :
    spinGroup.negOne (realCliffordForm n 0) (nondegenerate_realCliffordForm n 0).ne_zero • ψ =
      -ψ := by
  apply toModule.injective
  rw [toModule_smul, OrthonormalBasis.realSpinGroupEquiv_negOne _ hQ _
    (b.ne_zero_of_neg_norm_sq hQ), spinGroup.coe_negOne,
    map_neg, map_one, LinearMap.neg_apply, one_apply_eq_self, map_neg]

/-- **A central sign acts on the spinors by its sign**: a sign `ε` of `ℤ/2`, as a central element
of `Spin(n)` (`CliffordAlgebra.realCliffordSpinDoubleCoverZero`), acts on the model spinors as the
scalar `±1` it gives under the sign character `ℤ/2 → U(1)` (`ZMod.toCircleContinuousMonoidHom 2`).
-/
@[simp]
theorem realCliffordSpinDoubleCoverZero_inl_smul [NeZero n] (ε : Multiplicative (ZMod 2))
    (ψ : SpinorModel hQ b ρ hρ) :
    (realCliffordSpinDoubleCoverZero n).inl ε • ψ =
      (ZMod.toCircleContinuousMonoidHom 2 ε : ℂ) • ψ := by
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective ε
  rcases (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) k with rfl | rfl
  · rw [ofAdd_zero, map_one, map_one, one_smul, Circle.coe_one, one_smul]
  · rw [realCliffordSpinDoubleCoverZero_inl_ofAdd_one, negOne_smul,
      ZMod.toCircleContinuousMonoidHom_ofAdd, ZMod.toCircle_one_zmod_two, Circle.coe_neg,
      Circle.coe_one, neg_one_smul]

/-- **Model Clifford multiplication** `c(v) = ρ(ι v)` on the model spinors, by `v ∈ V`. -/
def cliffordMul : V →ₗ[ℝ] SpinorModel hQ b ρ hρ →ₗ[ℂ] SpinorModel hQ b ρ hρ :=
  ((LinearEquiv.conj (toModule (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ)).symm.toLinearEquiv
    ).toLinearMap
    |>.restrictScalars ℝ) ∘ₗ ρ.toLinearMap ∘ₗ ι Q

/-- Model Clifford multiplication is the Clifford action `ρ(ι v)` on the vectors of `W`. -/
@[simp]
theorem toModule_cliffordMul (v : V) (ψ : SpinorModel hQ b ρ hρ) :
    toModule (cliffordMul v ψ) = ρ (ι Q v) (toModule ψ) :=
  (rfl)

/-- **Clifford equivariance of the model spinors**: Clifford multiplication intertwines the action
of `Spin(n)` when it acts on `V` by the rotation `v ↦ g v g⁻¹` of its image in the Spin group of
`Q`: `g • c(v) ψ = c(g v g⁻¹) (g • ψ)`. -/
theorem smul_cliffordMul (g : realCliffordSpinGroupZero n) (v : V) (ψ : SpinorModel hQ b ρ hρ) :
    g • cliffordMul v ψ =
      cliffordMul (spinVectorAction Q (b.realSpinGroupEquiv hQ g) v) (g • ψ) := by
  apply toModule.injective
  rw [toModule_smul, toModule_cliffordMul, toModule_cliffordMul, toModule_smul,
    ← mul_apply_eq_comp, ← map_mul, ← ι_spinVectorAction_apply_mul, map_mul, mul_apply_eq_comp]

/-- Clifford equivariance of the model spinors, with the rotation of `v ∈ V` by `g` read in the
coordinates of `b`: the equivariance which descends Clifford multiplication to the spinor bundle
(`TauCeti.OrthonormalFrameLift.vectorBilinearMap_mk`). -/
theorem smul_cliffordMul_eq_repr_symm (g : realCliffordSpinGroupZero n) (v : V)
    (ψ : SpinorModel hQ b ρ hρ) :
    g • cliffordMul v ψ =
      cliffordMul (b.repr.symm (WithLp.toLp 2
        (((QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype.comp
          (spinToSpecialOrthogonal (realCliffordForm n 0))) g (b.repr v).ofLp))) (g • ψ) := by
  have h := b.spinVectorAction_realSpinGroupEquiv hQ g (b.repr v).ofLp
  rw [b.negRealCliffordFormIsometryEquiv_apply_eq_repr_symm,
    b.negRealCliffordFormIsometryEquiv_apply_eq_repr_symm, WithLp.toLp_ofLp,
    LinearIsometryEquiv.symm_apply_apply] at h
  rw [smul_cliffordMul, h, MonoidHom.comp_apply, Subgroup.coe_subtype,
    coe_spinToSpecialOrthogonal_apply]

/-- **The polarized Clifford relation** on the model spinors:
`c(v) c(w) + c(w) c(v) = -2 ⟪v, w⟫`. -/
theorem cliffordMul_cliffordMul_add_swap (v w : V)
    (ψ : SpinorModel hQ b ρ hρ) :
    cliffordMul v (cliffordMul w ψ) + cliffordMul w (cliffordMul v ψ) =
      ((-2 * ⟪v, w⟫_ℝ : ℝ) : ℂ) • ψ := by
  apply toModule.injective
  simpa using LinearMap.congr_fun
    ((AlgHom.isGeometricClifford_iff_adjoint.2 ⟨hQ, hρ⟩).map_ι_mul_map_ι_add_swap v w)
    (toModule ψ)

/-- **The Clifford relation** on the model spinors: `c(v) c(v) = -‖v‖²`. -/
@[simp]
theorem cliffordMul_cliffordMul (v : V) (ψ : SpinorModel hQ b ρ hρ) :
    cliffordMul v (cliffordMul v ψ) = ((-‖v‖ ^ 2 : ℝ) : ℂ) • ψ := by
  apply toModule.injective
  rw [toModule_cliffordMul, toModule_cliffordMul, map_ι_apply_map_ι_apply, hQ,
    LinearIsometryEquiv.map_smul]

/-- **Model Clifford multiplication is skew-adjoint**: `⟪c(v) ψ, φ⟫ = -⟪ψ, c(v) φ⟫`. -/
theorem inner_cliffordMul_left (v : V) (ψ φ : SpinorModel hQ b ρ hρ) :
    ⟪cliffordMul v ψ, φ⟫_ℂ = -⟪ψ, cliffordMul v φ⟫_ℂ :=
  (AlgHom.isGeometricClifford_iff_adjoint.2 ⟨hQ, hρ⟩).inner_map_ι_apply_left v
    (toModule ψ) (toModule φ)

/-- Model Clifford multiplication scales norms by `‖v‖`: `‖c(v) ψ‖ = ‖v‖ ‖ψ‖`. -/
theorem norm_cliffordMul (v : V) (ψ : SpinorModel hQ b ρ hρ) :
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
Hermitian Clifford module `W` of the negative form on a real inner product space `V` with
orthonormal basis `b` (`TauCeti.SpinorModel`). For an irreducible module of the complexified
Clifford algebra this is the complex spinor bundle. Such a module is unique up to isomorphism for
even `n`; for odd `n` there are two, which agree as representations of `Spin(n)` but have Clifford
multiplications of opposite sign. -/
abbrev spinorBundle (s : SpinStructure F E n) : X → Type _ :=
  AssociatedBundle (realCliffordSpinGroupZero n) s.P (SpinorModel hQ b ρ hρ)

variable {hQ b ρ hρ}

/-- Each fibre of the spinor bundle has the complex dimension of the model Clifford module. -/
theorem finrank_spinorBundle (s : SpinStructure F E n) (x : X) :
    finrank ℂ (s.spinorBundle hQ b ρ hρ x) = finrank ℂ W := by
  rw [AssociatedBundle.finrank_eq ℂ (realCliffordSpinGroupZero n),
    SpinorModel.toModule.toLinearEquiv.finrank_eq]

/-- **The central element `-1` of `Spin(n)` acts by `-1` on the spinors**: `[p • (-1), ψ]` is
`-[p, ψ]`, in positive rank. -/
theorem mk_negOne_smul_spinorBundle [NeZero n] (s : SpinStructure F E n) {x : X} (p : s.P x)
    (ψ : SpinorModel hQ b ρ hρ) :
    AssociatedBundle.mk _ (op (spinGroup.negOne (realCliffordForm n 0)
        (nondegenerate_realCliffordForm n 0).ne_zero) • p) ψ =
      -(AssociatedBundle.mk _ p ψ : s.spinorBundle hQ b ρ hρ x) := by
  rw [AssociatedBundle.mk_smul, SpinorModel.negOne_smul, AssociatedBundle.mk_neg]

/-! ### Clifford multiplication -/

/-- **Clifford multiplication** `c(v) : S_x → S_x` on the spinor bundle of a Spin structure, for
`v ∈ E x`: in a frame `p` it is model Clifford multiplication by `κ_p v`, for the vector frame `κ_p`
of `p` (`TauCeti.SpinStructure.cliffordMul_mk`), which does not depend on `p`. It is the
multiplication by vectors `TauCeti.OrthonormalFrameLift.vectorBilinearMap` induced by model Clifford
multiplication. -/
def cliffordMul (s : SpinStructure F E n) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (b : OrthonormalBasis (Fin n) ℝ V) (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (x : X) :
    E x →ₗ[ℝ] s.spinorBundle hQ b ρ hρ x →ₗ[ℂ] s.spinorBundle hQ b ρ hρ x :=
  s.vectorBilinearMap b SpinorModel.cliffordMul x

/-- **Clifford multiplication in a frame**: `c(v) [p, ψ] = [p, c(κ_p v) ψ]` for every point `p`
of the principal bundle over `x`, where `κ_p : E x ≃ V` is the vector frame of `p`
(`TauCeti.OrthonormalFrameLift.vectorFrame`). -/
@[simp]
theorem cliffordMul_mk (s : SpinStructure F E n) {x : X} (p : s.P x) (v : E x)
    (ψ : SpinorModel hQ b ρ hρ) :
    s.cliffordMul hQ b ρ hρ x v (AssociatedBundle.mk _ p ψ) =
      AssociatedBundle.mk _ p (SpinorModel.cliffordMul (s.vectorFrame b p v) ψ) :=
  s.vectorBilinearMap_mk SpinorModel.smul_cliffordMul_eq_repr_symm p v ψ

/-- **The polarized Clifford relation** on the spinor bundle:
`c(v) c(w) + c(w) c(v) = -2 ⟪v, w⟫`. -/
theorem cliffordMul_cliffordMul_add_swap (s : SpinStructure F E n) {x : X}
    (v w : E x) (ψ : s.spinorBundle hQ b ρ hρ x) :
    s.cliffordMul hQ b ρ hρ x v (s.cliffordMul hQ b ρ hρ x w ψ) +
        s.cliffordMul hQ b ρ hρ x w (s.cliffordMul hQ b ρ hρ x v ψ) =
      ((-2 * ⟪v, w⟫_ℝ : ℝ) : ℂ) • ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [cliffordMul_mk, cliffordMul_mk, cliffordMul_mk, cliffordMul_mk, ← AssociatedBundle.mk_add,
    SpinorModel.cliffordMul_cliffordMul_add_swap, LinearIsometryEquiv.inner_map_map,
    AssociatedBundle.mk_smul_scalar]

/-- **The Clifford relation** `c(v) c(v) = -‖v‖²` on the spinor bundle. -/
@[simp]
theorem cliffordMul_cliffordMul (s : SpinStructure F E n) {x : X} (v : E x)
    (ψ : s.spinorBundle hQ b ρ hρ x) :
    s.cliffordMul hQ b ρ hρ x v (s.cliffordMul hQ b ρ hρ x v ψ) = ((-‖v‖ ^ 2 : ℝ) : ℂ) • ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [cliffordMul_mk, cliffordMul_mk, SpinorModel.cliffordMul_cliffordMul,
    LinearIsometryEquiv.norm_map, AssociatedBundle.mk_smul_scalar]

/-- **Clifford multiplication is skew-adjoint**: `⟪c(v) ψ, φ⟫ = -⟪ψ, c(v) φ⟫`. -/
theorem inner_cliffordMul_left (s : SpinStructure F E n) {x : X} (v : E x)
    (ψ φ : s.spinorBundle hQ b ρ hρ x) :
    ⟪s.cliffordMul hQ b ρ hρ x v ψ, φ⟫_ℂ = -⟪ψ, s.cliffordMul hQ b ρ hρ x v φ⟫_ℂ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  obtain ⟨φ, rfl⟩ := (AssociatedBundle.mk_bijective (G := realCliffordSpinGroupZero n)
    (F := SpinorModel hQ b ρ hρ) p).2 φ
  rw [cliffordMul_mk, cliffordMul_mk, AssociatedBundle.inner_mk, AssociatedBundle.inner_mk,
    SpinorModel.inner_cliffordMul_left]

/-- Clifford multiplication scales norms by `‖v‖`: `‖c(v) ψ‖ = ‖v‖ ‖ψ‖`. -/
theorem norm_cliffordMul (s : SpinStructure F E n) {x : X} (v : E x)
    (ψ : s.spinorBundle hQ b ρ hρ x) :
    ‖s.cliffordMul hQ b ρ hρ x v ψ‖ = ‖v‖ * ‖ψ‖ := by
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
    {x : X} (v : E x) (ψ : s.spinorBundle hQ b ρ hρ x) :
    t.cliffordMul hQ b ρ hρ x v (φ.associatedContinuousLinearEquiv ℂ (SpinorModel hQ b ρ hρ) x ψ) =
      φ.associatedContinuousLinearEquiv ℂ (SpinorModel hQ b ρ hρ) x
        (s.cliffordMul hQ b ρ hρ x v ψ) :=
  φ.vectorBilinearMap_associatedContinuousLinearEquiv SpinorModel.smul_cliffordMul_eq_repr_symm v ψ

section Pullback

variable {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]

/-- **Clifford multiplication is natural under pullback.** The isometric comparison
`[p, ψ] ↦ [p, ψ]` from the spinors of the pullback `f^* s` at `y` to those of `s` at `f y`
(`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv`) intertwines Clifford multiplication by
`v ∈ (f *ᵖ E) y = E (f y)`. -/
@[simp]
theorem cliffordMul_pullbackLinearIsometryEquiv (s : SpinStructure F E n) (f : K) {y : Y}
    (v : E (f y)) (ψ : spinorBundle hQ b ρ hρ (s.pullback f) y) :
    s.cliffordMul hQ b ρ hρ (f y) v (AssociatedBundle.pullbackLinearIsometryEquiv ℂ f y ψ) =
      AssociatedBundle.pullbackLinearIsometryEquiv ℂ f y
        (cliffordMul (s.pullback f) hQ b ρ hρ y v ψ) :=
  s.vectorBilinearMap_pullbackLinearIsometryEquiv f SpinorModel.smul_cliffordMul_eq_repr_symm v ψ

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
    (ψ : s.spinorBundle hQ b ρ hρ x) :
    cliffordMul (s.map Φ hΦ) hQ b ρ hρ x (Φ x v) ψ = s.cliffordMul hQ b ρ hρ x v ψ :=
  s.vectorBilinearMap_map SpinorModel.smul_cliffordMul_eq_repr_symm v ψ

end Map

end SpinStructure

end TauCeti
