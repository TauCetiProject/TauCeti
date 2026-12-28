/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Unitary.Complexification
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Form
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Enveloping
public import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Representation

/-!
# The `𝔤𝔩_n`-module of smooth vectors of a representation of `U(J)`

Let `J` be a Hermitian involution, `U(J) = Matrix.unitaryGroupOf J` with a Lie group structure for
its subspace topology (for instance the closed-subgroup structure
`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed` of `Matrix.isClosed_unitaryGroupOf`), and `π` a
representation of `U(J)` by bounded operators on a complex normed space `V`. Its smooth vectors
`ContRepresentation.lieSmoothVectors I π` carry the derived action of the Lie algebra of `U(J)`,
which is `𝔲(J)` (`TauCeti.Lie.unitaryLieAlgebraOfEquiv`), and its complex-linear extension
`ContRepresentation.lieSmoothVectorsBaseChangeDerivedAction I π` to `ℂ ⊗[ℝ] Lie(U(J))`. Read
through `𝔤𝔩_n(ℂ) ≃ ℂ ⊗[ℝ] 𝔲(J)` (`Matrix.isBaseChange_unitaryLieAlgebraOf`), it makes the smooth
vectors a `𝔤𝔩_n`-module, a Lie homomorphism
`Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ (lieSmoothVectors I π)`, which is the complex-linear extension
`LieHom.unitaryComplexify` of the derived action of `𝔲(J)` along `𝔤𝔩_n(ℂ) = 𝔲(J) ⊕ i • 𝔲(J)`.
This module is the derivative of `π` along the inclusion of the smooth vectors in `V`, in the
sense of `TauCeti.DiscreteSeries.IsDerivedAction`, and continuous intertwiners commute with it.

Neither completeness of `V` nor unitarity or strong continuity of `π` is used. When `π` is
strongly continuous and `V` is a complex Banach space, the smooth vectors are dense
(`ContRepresentation.dense_lieSmoothVectors`).

For a strongly continuous unitary representation `π` on a complex inner product space,
`TauCeti.DiscreteSeries.isUnitaryRep_of_isUnitary` and
`ContRepresentation.isDerivedAction_unitaryDerivedAction` together say that `π` is a unitary
representation of exponent `0` whose invariant form is the inner product, with this module as its
derivative along the inclusion of the smooth vectors; by
`ContRepresentation.isDerivedAction_subtype_comp_iff` this module is the only such derivative.

## Main definitions

* `ContRepresentation.unitaryDerivedAction I π hJ hJJ`: the `𝔤𝔩_n`-module of smooth vectors.

## Main results

* `ContRepresentation.unitaryDerivedAction_coe`: on `𝔲(J)` it is the derived action.
* `ContRepresentation.unitaryDerivedAction_eq_unitaryComplexify`: it is the complex-linear
  extension of the derived action of `𝔲(J)`.
* `ContRepresentation.isDerivedAction_unitaryDerivedAction`: it is the derivative of `π` along
  the inclusion of the smooth vectors.
* `ContRepresentation.isDerivedAction_subtype_comp_iff`: a linear map `κ` into the smooth vectors
  carries a derivative of `π` along `κ` to this module, and conversely; in particular this module
  is the only derivative of `π` along the inclusion of the smooth vectors.
* `ContIntertwiningMap.mapLieSmoothVectors_unitaryDerivedAction`: a continuous intertwiner
  commutes with it.

## References

* Smooth vectors, the derived action of left-invariant derivations and its complex-linear
  extension are those of `TauCeti.RepresentationTheory.Continuous.LieSmoothVector` and
  `TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Enveloping`; `𝔤𝔩_n`-modules and
  derivatives along a linear map are those of
  `TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Representation`.
-/

public section

noncomputable section

open Matrix TauCeti TauCeti.Lie TauCeti.DiscreteSeries
open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ContRepresentation

variable {n : Type*} [Fintype n] [DecidableEq n] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {J : Matrix n n ℂ} [ChartedSpace H (unitaryGroupOf J)]
  [LieGroup I ∞ (unitaryGroupOf J)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (π : ContRepresentation ℂ (unitaryGroupOf J) V) (hJ : Jᴴ = J) (hJJ : J * J = 1)

/-- **The `𝔤𝔩_n`-module of smooth vectors** of a representation `π` of `U(J)`, for a Hermitian
involution `J`: the complex-linear extension `lieSmoothVectorsBaseChangeDerivedAction I π` of the
derived action to `ℂ ⊗[ℝ] Lie(U(J))`, read through `𝔤𝔩_n(ℂ) ≃ ℂ ⊗[ℝ] 𝔲(J)`
(`Matrix.isBaseChange_unitaryLieAlgebraOf`) and the extension of scalars of the identification
`TauCeti.Lie.unitaryLieAlgebraOfEquiv` of `𝔲(J)` with the Lie algebra of `U(J)`. It is the
complex-linear extension `LieHom.unitaryComplexify` of the derived action of `𝔲(J)`
(`ContRepresentation.unitaryDerivedAction_eq_unitaryComplexify`). -/
def unitaryDerivedAction : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ (lieSmoothVectors I π) :=
  (lieSmoothVectorsBaseChangeDerivedAction I π).comp
    ((isBaseChange_unitaryLieAlgebraOf hJ hJJ).lieEquiv.symm.trans
      ((unitaryLieAlgebraOfEquiv I J).baseChange ℂ)).toLieHom

/-- On `Y ∈ 𝔲(J)` the `𝔤𝔩_n`-module of smooth vectors is the derived action of the derivation of
`U(J)` corresponding to `Y`. -/
@[simp]
theorem unitaryDerivedAction_coe (Y : unitaryLieAlgebraOf J) :
    π.unitaryDerivedAction I hJ hJJ Y =
      lieSmoothVectorsDerivative I π (unitaryLieAlgebraOfEquiv I J Y) := by
  -- `Y` goes to `1 ⊗ Y`, then to `1 ⊗ D_Y` for the derivation `D_Y` of `Y`, then to `dπ(D_Y)`.
  have h := (isBaseChange_unitaryLieAlgebraOf hJ hJJ).lieEquiv_symm_apply Y
  rw [LieSubalgebra.coe_incl] at h
  simp [unitaryDerivedAction, h]

/-- The `𝔤𝔩_n`-module of smooth vectors at `X = Y₁ + i • Y₂`, with
`Y₁ = unitaryLiePart hJ hJJ X` and `Y₂ = unitaryLiePart hJ hJJ (-i • X)` in `𝔲(J)`, is
`dπ(Y₁) + i • dπ(Y₂)`, for the derived action `dπ` of the corresponding derivations of `U(J)`. -/
theorem unitaryDerivedAction_apply (X : Matrix n n ℂ) :
    π.unitaryDerivedAction I hJ hJJ X =
      lieSmoothVectorsDerivative I π (unitaryLieAlgebraOfEquiv I J (unitaryLiePart hJ hJJ X)) +
        Complex.I • lieSmoothVectorsDerivative I π
          (unitaryLieAlgebraOfEquiv I J (unitaryLiePart hJ hJJ (-Complex.I • X))) := by
  conv_lhs => rw [eq_unitaryLiePart_add_I_smul hJ hJJ X]
  rw [map_add, map_smul, unitaryDerivedAction_coe, unitaryDerivedAction_coe]

/-- **The `𝔤𝔩_n`-module of smooth vectors is the complex-linear extension of the derived action of
`𝔲(J)`**: it is `LieHom.unitaryComplexify` of the derived action of the left-invariant derivations
of `U(J)`, read on `𝔲(J)` through `TauCeti.Lie.unitaryLieAlgebraOfEquiv`. -/
theorem unitaryDerivedAction_eq_unitaryComplexify :
    π.unitaryDerivedAction I hJ hJJ =
      ((lieSmoothVectorsDerivedAction I π).comp
        (unitaryLieAlgebraOfEquiv I J).toLieHom).unitaryComplexify hJ hJJ :=
  LieHom.ext fun X ↦ LinearMap.congr_fun (LieHom.unitaryComplexify_unique _ hJ hJJ
    (π.unitaryDerivedAction I hJ hJJ : Matrix n n ℂ →ₗ[ℂ] Module.End ℂ (lieSmoothVectors I π))
    fun Y ↦ by simp) X

/-- **The smooth vectors of `π` form a `𝔤𝔩_n`-module along whose inclusion `π` has this module as
derivative**: for `Y ∈ 𝔲(J)` and a smooth vector `v`, the curve `t ↦ π (exp tY) v` has derivative
`π.unitaryDerivedAction I hJ hJJ Y v` at `0`. -/
theorem isDerivedAction_unitaryDerivedAction :
    IsDerivedAction π.toMonoidHom (lieSmoothVectors I π).subtype
      (π.unitaryDerivedAction I hJ hJJ) := by
  refine isDerivedAction_iff.2 fun Y v ↦ ?_
  have h := ((mem_lieSmoothVectors I π).1 v.property).hasDerivAt_lieDerivative
    (unitaryLieAlgebraOfEquiv I J Y)
  simp only [← map_smul, lieExp_unitaryLieAlgebraOfEquiv] at h
  simpa [ContRepresentation.toMonoidHom_apply] using h

variable {I π} in
/-- **Derivatives along maps into the smooth vectors.** For a `𝔤𝔩_n`-module `ρ` on `M` and a
linear map `κ` from `M` to the smooth vectors of `π`, `ρ` is the derivative of `π` along `κ`
followed by the inclusion if and only if `κ (ρ Z v) = π.unitaryDerivedAction I hJ hJJ Z (κ v)` for
all complex matrices `Z` and all `v`. For `κ` the identity: the `𝔤𝔩_n`-module of smooth vectors
is the only derivative of `π` along their inclusion. -/
theorem isDerivedAction_subtype_comp_iff {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} {κ : M →ₗ[ℂ] lieSmoothVectors I π} :
    IsDerivedAction π.toMonoidHom ((lieSmoothVectors I π).subtype ∘ₗ κ) ρ ↔
      ∀ (Z : Matrix n n ℂ) (v : M), κ (ρ Z v) = π.unitaryDerivedAction I hJ hJJ Z (κ v) := by
  have hd := π.isDerivedAction_unitaryDerivedAction I hJ hJJ
  -- Forward: `IsDerivedAction.unique` at `κ v`, whose image in `V` is that of `v` along the
  -- composite, gives the equality of the underlying vectors in `V`.
  refine ⟨fun h Z v ↦ Subtype.ext (h.unique hJ hJJ hd rfl Z), fun h ↦ ?_⟩
  -- Backward: for `Y ∈ 𝔲(J)` the derivative at the smooth vector `κ v` is
  -- `π.unitaryDerivedAction I hJ hJJ Y (κ v)`, which is `κ (ρ Y v)` by `h`.
  refine isDerivedAction_iff.2 fun Y v ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h]
  exact isDerivedAction_iff.1 hd Y (κ v)

/-- The `𝔤𝔩_n`-module of smooth vectors of the trivial representation is zero. -/
@[simp]
theorem unitaryDerivedAction_trivial :
    (trivial ℂ (unitaryGroupOf J) V).unitaryDerivedAction I hJ hJJ = 0 := by
  ext X v
  simp [unitaryDerivedAction]

variable {I π} in
/-- A continuous intertwiner commutes with the `𝔤𝔩_n`-modules of smooth vectors. -/
theorem _root_.ContIntertwiningMap.mapLieSmoothVectors_unitaryDerivedAction {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] {ρ : ContRepresentation ℂ (unitaryGroupOf J) W}
    (f : ContIntertwiningMap π ρ) (X : Matrix n n ℂ) (v : lieSmoothVectors I π) :
    f.mapLieSmoothVectors (π.unitaryDerivedAction I hJ hJJ X v) =
      ρ.unitaryDerivedAction I hJ hJJ X (f.mapLieSmoothVectors v) := by
  simp only [unitaryDerivedAction, LieHom.comp_apply,
    ContIntertwiningMap.mapLieSmoothVectors_lieSmoothVectorsBaseChangeDerivedAction]

end ContRepresentation
