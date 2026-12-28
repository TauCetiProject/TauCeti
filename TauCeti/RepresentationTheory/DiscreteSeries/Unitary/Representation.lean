/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Exponential.Unitary.GroupOf
public import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.InnerProductSpace.PairingSpace
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix

/-!
# Unitary representations of `U(J)`, derived actions and coefficient maps

Let `J` be a complex matrix, `U(J) = Matrix.unitaryGroupOf J` its unitary group and
`𝔲(J) = Matrix.unitaryLieAlgebraOf J` its Lie algebra, with exponential `TauCeti.expU`. A
representation of `U(J)` is a monoid homomorphism `π : U(J) →* X →L[ℂ] X` to the bounded operators
on a complex normed space `X`, which need not be complete; a `𝔤𝔩_n`-module is a Lie homomorphism
`ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M`, with the commutator bracket on both sides.

* `TauCeti.DiscreteSeries.IsUnitaryRep A π B`: `π` is strongly continuous, the bounded
  sesquilinear form `B` is hermitian, positive definite and `π`-invariant, and
  `‖π g‖ ≤ C‖g‖ ^ A` for the operator norm `‖g‖` of the matrix `g`.
* `TauCeti.DiscreteSeries.IsDerivedAction π ι ρ`: `ρ` is the derivative of `π` along a linear map
  `ι : M → X`, that is `d/dt π(exp tY) (ι v) = ι (ρ Y v)` at `t = 0` for `Y ∈ 𝔲(J)`.
* `TauCeti.DiscreteSeries.IsCoeffMap ρ c`: maps `c g : M → X` form a coefficient map for `ρ`,
  that is `d/dt c(g exp tY) v = c(g exp tY) (ρ Y v)` for all `g`, `Y`, `v` and `t`.

The operator `π(f) = ∫ f(g) π(g) dμ(g)` is the pointwise integral
`ContinuousLinearMap.pointwiseIntegral μ (fun g ↦ f g • π g)`.

These notions relate unitary representations of `U(J)` to functions on `U(J)`. The coefficient
maps `g ↦ φ ∘ π g ∘ ι` of a vector that is of highest weight for the maximal compact subgroup are
holomorphic of a fixed weight, and the operators `π(f)` for test functions `f` on `U(J)` are used
to show that a representation vanishes when its coefficients are orthogonal to these functions.

## Main results

* `TauCeti.DiscreteSeries.isDerivedAction_iff`, `TauCeti.DiscreteSeries.isCoeffMap_iff`: the
  defining differential equations of derived actions and coefficient maps.
* `TauCeti.DiscreteSeries.IsCoeffMap.add`, `IsCoeffMap.sub`, `IsCoeffMap.const_smul`,
  `IsCoeffMap.continuousLinearMap_comp`: linear combinations of coefficient maps for one module,
  and compositions with a bounded linear map on the left, are coefficient maps.
* `TauCeti.DiscreteSeries.IsCoeffMap.comp`, `IsCoeffMap.of_comp`: precomposition with a linear map
  that intertwines two modules on `𝔲(J)`, and descent along a surjective one.
* `TauCeti.DiscreteSeries.IsUnitaryRep.apply_apply_eq_inv`: the adjoint of `π g` for `B` is
  `π g⁻¹`.
* `TauCeti.DiscreteSeries.IsDerivedAction.isCoeffMap`: if `ρ` is the derivative of `π` along `ι`,
  then `g ↦ φ ∘ π g ∘ ι` is a coefficient map for every bounded linear map `φ`.
* `TauCeti.DiscreteSeries.IsDerivedAction.continuousLinearMap_comp`: if `ρ` is the derivative of
  `π` along `ι`, it is the derivative along `T ∘ ι` of a representation that a bounded linear map
  `T` intertwines with `π`.
* `TauCeti.DiscreteSeries.IsDerivedAction.unique`: for a hermitian involution `J`, two derivatives
  of `π` along `ι` and `ι'` agree at vectors with the same image, `ι (ρ Z v) = ι' (σ Z w)` when
  `ι v = ι' w`.
* `TauCeti.DiscreteSeries.IsUnitaryRep.form_self_pos`,
  `TauCeti.DiscreteSeries.IsUnitaryRep.form_self_nonneg`: `0 < B x x` for `x ≠ 0` and
  `0 ≤ B x x`, in the order of `ℂ`.
* `TauCeti.DiscreteSeries.IsDerivedAction.form_apply_eq_neg`: the elements of `𝔲(J)` act by
  operators that are skew for `B`.
* `TauCeti.DiscreteSeries.IsDerivedAction.form_apply_eq`: for a hermitian involution `J`, the
  adjoint of `ρ Z` for `B` is `ρ (J * Zᴴ * J)`.
* `TauCeti.DiscreteSeries.IsDerivedAction.ker_le_comap`: for a hermitian involution `J`, the
  kernel of `ι` is stable under `ρ`, so that `ρ` descends to the range of `ι` as `LieHom.onRange`.
* `TauCeti.DiscreteSeries.IsUnitaryRep.ker_eq_bot_of_inner_eq`: a linear map `j : X → H` that
  carries `B` to an inner product is injective.
* `TauCeti.DiscreteSeries.IsUnitaryRep.exists_innerProductSpace`: `B` is the inner product of an
  inner product space linearly isomorphic to `X`, on which every `π g` is an isometry.
* `TauCeti.DiscreteSeries.isUnitaryRep_of_isUnitary`: a strongly continuous unitary representation
  on an inner product space is a unitary representation of exponent `0` for the inner product.
* `TauCeti.DiscreteSeries.isCoeffMap_mulVecLin`: the defining representation `g ↦ (v ↦ g *ᵥ v)` is a
  coefficient map for the `𝔤𝔩_n`-module `n → ℂ` with `Y` acting by `v ↦ Y *ᵥ v`.
* `TauCeti.DiscreteSeries.integrable_smul_apply_of_norm_le`: for a strongly continuous
  representation with `‖π g‖ ≤ C ‖g‖ ^ A`, the integrands `g ↦ f(g) • π g x` of `π(f) x` are
  integrable as soon as `f(g) ‖g‖ ^ A` is.
  `TauCeti.DiscreteSeries.IsUnitaryRep.integrable_smul_apply` is the case of a unitary
  representation of exponent `A`.
* `TauCeti.DiscreteSeries.map_pointwiseIntegral_of_norm_le`: under the same hypotheses, a bounded
  linear map `T` takes `π(f) x` to `∫ f(g) • T (π g x) dμ`;
  `TauCeti.DiscreteSeries.IsUnitaryRep.map_pointwiseIntegral` is the unitary case.
* `TauCeti.DiscreteSeries.IsUnitaryRep.pointwiseIntegral_apply_eq_self`: on a Banach space,
  `π(f) x = x` if the diagonal coefficient `φ g = B x (π g x)` satisfies
  `∫ f(y) φ(g y) dμ(y) = φ(g)` for all `g`;
  `IsUnitaryRep.pointwiseIntegral_apply_eq_self_of_coeff_eq_mul` is the case of a coefficient
  `B x x * ψ` with `ψ` satisfying the same identity.

## Provenance

Adapted from `New.IsUnitaryRep`, `New.IsDerivedAction` and `New.GlModule.IsCoeffMap` in
`src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean`,
`New.IsDerivedAction.isCoeffMap`, `New.IsUnitaryRep.form_apply_eq_form_inv_apply`,
`New.IsDerivedAction.form_E_eq_sign_mul` and `New.IsUnitaryRep.exists_innerProductSpace` in
`src/Lib/DiscreteSeries/Rigidity/HighestVectorsAndFiltration.lean`, and `New.integrable_smul_rep`,
`New.map_integratedRep` and the proof of `New.integratedRep_fix_of_isKHighest` in
`src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean`, of the
community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC,
descended from https://github.com/lsernau/grh-lean). The group is `Matrix.unitaryGroupOf J` for an
arbitrary matrix `J` rather than the sign-matrix group of the source, the `𝔤𝔩_n`-module is a bare
Lie homomorphism rather than the source's bundled `GlModule`, and `π(f)` is the general
`ContinuousLinearMap.pointwiseIntegral` for an arbitrary measure on an arbitrary measurable space,
rather than the source's `New.integratedRep` for the Haar measure. The source's
`New.IsDerivedAction.form_E_eq_sign_mul`, stated for the matrix units and a sign matrix, is
`TauCeti.DiscreteSeries.IsDerivedAction.form_apply_eq` for every complex matrix and every hermitian
involution `J`. The stability of the kernel of `j ∘ ι` is a step of the proof of
`New.exists_isUnitaryCasimirGe_generatedModule` in `KernelFixes.lean`.
-/

public section

open Matrix MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.DiscreteSeries

section Defs

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M] [Module ℂ M]

variable (A : ℕ) (π : Matrix.unitaryGroupOf J →* X →L[ℂ] X) (B : X →L⋆[ℂ] X →L[ℂ] ℂ) in
/-- A **unitary representation of exponent `A`** of `U(J)` on a normed space `X`: `π` is strongly
continuous, the bounded sesquilinear form `B` is hermitian, positive definite and `π`-invariant,
and `‖π g‖ ≤ C ‖g‖ ^ A` for some constant `C`, with `‖g‖` the operator norm of the matrix `g`. The
space `X` need not be complete for `B`, and `π g` need not be an isometry of the norm of `X`. -/
structure IsUnitaryRep : Prop where
  /-- `π` is strongly continuous: each orbit map `g ↦ π g x` is continuous. -/
  continuous (x : X) : Continuous fun g ↦ π g x
  /-- The form `B` is invariant under `π`. -/
  invariant (g : Matrix.unitaryGroupOf J) (x y : X) : B (π g x) (π g y) = B x y
  /-- The form `B` is hermitian. -/
  conj_symm (x y : X) : starRingEnd ℂ (B x y) = B y x
  /-- The form `B` is positive definite. -/
  pos (x : X) (hx : x ≠ 0) : 0 < (B x x).re
  /-- Polynomial growth: `‖π g‖ ≤ C ‖g‖ ^ A` for a constant `C`. -/
  growth : ∃ C : ℝ, ∀ g : Matrix.unitaryGroupOf J,
    ‖π g‖ ≤ C * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A

variable (π : Matrix.unitaryGroupOf J →* X →L[ℂ] X) (ι : M →ₗ[ℂ] X)
  (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) in
/-- The `𝔤𝔩_n`-module `ρ` on `M` is the **derivative of `π` along `ι : M → X`**: for every `Y` in
the Lie algebra `𝔲(J)` and `v ∈ M`, the curve `t ↦ π (exp tY) (ι v)` has derivative `ι (ρ Y v)` at
`t = 0`. -/
def IsDerivedAction : Prop :=
  ∀ (Y : Matrix.unitaryLieAlgebraOf J) (v : M),
    HasDerivAt (fun t : ℝ ↦ π (expU (t • Y)) (ι v)) (ι (ρ Y v)) 0

variable (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) (c : Matrix.unitaryGroupOf J → M →ₗ[ℂ] X) in
/-- Linear maps `c g : M → X`, for `g ∈ U(J)`, form a **coefficient map** for the `𝔤𝔩_n`-module
`ρ`: for all `g ∈ U(J)`, `Y ∈ 𝔲(J)`, `v ∈ M` and `t : ℝ`, the curve `s ↦ c (g exp sY) v` has
derivative `c (g exp tY) (ρ Y v)` at `t`. -/
def IsCoeffMap : Prop :=
  ∀ (g : Matrix.unitaryGroupOf J) (Y : Matrix.unitaryLieAlgebraOf J) (v : M) (t : ℝ),
    HasDerivAt (fun s : ℝ ↦ c (g * expU (s • Y)) v) (c (g * expU (t • Y)) (ρ Y v)) t

section Unfold

variable {π : Matrix.unitaryGroupOf J →* X →L[ℂ] X} {ι : M →ₗ[ℂ] X}
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} {c : Matrix.unitaryGroupOf J → M →ₗ[ℂ] X}

/-- Unfolding `IsDerivedAction`: `t ↦ π (exp tY) (ι v)` has derivative `ι (ρ Y v)` at `0` for
all `Y ∈ 𝔲(J)` and `v ∈ M`. -/
theorem isDerivedAction_iff : IsDerivedAction π ι ρ ↔
    ∀ (Y : Matrix.unitaryLieAlgebraOf J) (v : M),
      HasDerivAt (fun t : ℝ ↦ π (expU (t • Y)) (ι v)) (ι (ρ Y v)) 0 :=
  Iff.rfl

/-- Unfolding `IsCoeffMap`: `s ↦ c (g exp sY) v` has derivative `c (g exp tY) (ρ Y v)` at `t`
for all `g ∈ U(J)`, `Y ∈ 𝔲(J)`, `v ∈ M` and `t : ℝ`. -/
theorem isCoeffMap_iff : IsCoeffMap ρ c ↔
    ∀ (g : Matrix.unitaryGroupOf J) (Y : Matrix.unitaryLieAlgebraOf J) (v : M) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ c (g * expU (s • Y)) v) (c (g * expU (t • Y)) (ρ Y v)) t :=
  Iff.rfl

end Unfold

end Defs

section CoeffMap

/-! ### Closure properties of coefficient maps -/

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {X X' M W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup X']
  [NormedSpace ℂ X'] [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} {σ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ W}
  {c c₁ c₂ : Matrix.unitaryGroupOf J → M →ₗ[ℂ] X}

namespace IsCoeffMap

/-- The sum of two coefficient maps for the same module is a coefficient map. -/
theorem add (h₁ : IsCoeffMap ρ c₁) (h₂ : IsCoeffMap ρ c₂) : IsCoeffMap ρ (c₁ + c₂) :=
  isCoeffMap_iff.2 fun g Y v t ↦ by
    simp only [Pi.add_apply, LinearMap.add_apply]
    exact (isCoeffMap_iff.1 h₁ g Y v t).add (isCoeffMap_iff.1 h₂ g Y v t)

/-- The difference of two coefficient maps for the same module is a coefficient map. -/
theorem sub (h₁ : IsCoeffMap ρ c₁) (h₂ : IsCoeffMap ρ c₂) : IsCoeffMap ρ (c₁ - c₂) :=
  isCoeffMap_iff.2 fun g Y v t ↦ by
    simp only [Pi.sub_apply, LinearMap.sub_apply]
    exact (isCoeffMap_iff.1 h₁ g Y v t).sub (isCoeffMap_iff.1 h₂ g Y v t)

/-- A scalar multiple of a coefficient map is a coefficient map. -/
theorem const_smul (hc : IsCoeffMap ρ c) (a : ℂ) : IsCoeffMap ρ (a • c) :=
  isCoeffMap_iff.2 fun g Y v t ↦ by
    simp only [Pi.smul_apply, LinearMap.smul_apply]
    exact (isCoeffMap_iff.1 hc g Y v t).const_smul a

/-- Composing a coefficient map on the left with a bounded linear map `φ : X → X'` gives a
coefficient map. -/
theorem continuousLinearMap_comp (hc : IsCoeffMap ρ c) (φ : X →L[ℂ] X') :
    IsCoeffMap ρ fun g ↦ φ.toLinearMap ∘ₗ c g :=
  isCoeffMap_iff.2 fun g Y v t ↦ by
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_restrictScalars', Function.comp_def] using
      (φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (isCoeffMap_iff.1 hc g Y v t)

/-- Precomposing a coefficient map for `σ` with a linear map `f : M → W` that intertwines `ρ`
with `σ` on `𝔲(J)` gives a coefficient map for `ρ`. -/
theorem comp {c : Matrix.unitaryGroupOf J → W →ₗ[ℂ] X} (hc : IsCoeffMap σ c) (f : M →ₗ[ℂ] W)
    (hf : ∀ (Y : Matrix.unitaryLieAlgebraOf J) (v : M), σ Y (f v) = f (ρ Y v)) :
    IsCoeffMap ρ fun g ↦ c g ∘ₗ f :=
  isCoeffMap_iff.2 fun g Y v t ↦ by
    simpa [hf] using isCoeffMap_iff.1 hc g Y (f v) t

/-- Descent along a surjective intertwining map: if `f : M → W` is surjective and intertwines `ρ`
with `σ` on `𝔲(J)`, and `g ↦ c g ∘ f` is a coefficient map for `ρ`, then `c` is a coefficient map
for `σ`. -/
theorem of_comp {c : Matrix.unitaryGroupOf J → W →ₗ[ℂ] X} {f : M →ₗ[ℂ] W}
    (hfs : Function.Surjective f)
    (hf : ∀ (Y : Matrix.unitaryLieAlgebraOf J) (v : M), σ Y (f v) = f (ρ Y v))
    (hc : IsCoeffMap ρ fun g ↦ c g ∘ₗ f) : IsCoeffMap σ c :=
  isCoeffMap_iff.2 fun g Y w t ↦ by
    obtain ⟨v, rfl⟩ := hfs w
    simpa [hf] using isCoeffMap_iff.1 hc g Y v t

end IsCoeffMap

end CoeffMap

section Basic

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {X M H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {A : ℕ} {π : Matrix.unitaryGroupOf J →* X →L[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ}
  {ι : M →ₗ[ℂ] X} {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M}

/-- The adjoint of `π g` for the invariant form `B` is `π g⁻¹`. -/
theorem IsUnitaryRep.apply_apply_eq_inv (hπ : IsUnitaryRep A π B)
    (g : Matrix.unitaryGroupOf J) (x y : X) : B x (π g y) = B (π g⁻¹ x) y := by
  rw [← hπ.invariant g (π g⁻¹ x) y, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
    map_one, one_apply_eq_self]

/-- If `ρ` is the derivative of `π` along `ι`, then `g ↦ φ ∘ π g ∘ ι` is a coefficient map for
`ρ`, for every bounded linear map `φ : X → H`. -/
theorem IsDerivedAction.isCoeffMap (hd : IsDerivedAction π ι ρ) (φ : X →L[ℂ] H) :
    IsCoeffMap ρ fun g ↦ (φ ∘L π g).toLinearMap ∘ₗ ι := by
  refine isCoeffMap_iff.2 fun g Y v t ↦ ?_
  -- Move the base point of the derivative at `0` to `t` with the one-parameter group law.
  have h_shift : HasDerivAt (fun s : ℝ ↦ π (expU ((s - t) • Y)) (ι v)) (ι (ρ Y v)) t := by
    have h := isDerivedAction_iff.1 hd Y v
    rw [← sub_self t] at h
    exact h.comp_sub_const t t
  have h_fun (s : ℝ) : (φ ∘L π (g * expU (s • Y))) (ι v) =
      (φ ∘L π (g * expU (t • Y))) (π (expU ((s - t) • Y)) (ι v)) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← mul_apply_eq_comp, ← map_mul, mul_assoc, ← TauCeti.expU_add_smul,
      add_sub_cancel]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  exact (((φ ∘L π (g * expU (t • Y))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    h_shift).congr_of_eventuallyEq (.of_forall h_fun)

/-- If `ρ` is the derivative of `π` along `ι`, it is the derivative along `T ∘ ι` of a
representation `π'` on `H` that a bounded linear map `T : X → H` intertwines with `π`,
`π' g (T x) = T (π g x)`. -/
theorem IsDerivedAction.continuousLinearMap_comp (hd : IsDerivedAction π ι ρ)
    {π' : Matrix.unitaryGroupOf J →* H →L[ℂ] H} (T : X →L[ℂ] H)
    (hT : ∀ g x, π' g (T x) = T (π g x)) : IsDerivedAction π' (T.toLinearMap ∘ₗ ι) ρ :=
  isDerivedAction_iff.2 fun Y v ↦ by
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Function.comp_def,
      ContinuousLinearMap.coe_restrictScalars', hT] using
      (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (isDerivedAction_iff.1 hd Y v)

/-- **Derived actions agree after mapping vectors into the representation space.** Let `J` be a
hermitian involution, `ρ` the derivative of `π` along `ι : M → X` and `σ` the derivative of `π`
along `ι' : N → X`. If `ι v = ι' w`, then `ι (ρ Z v) = ι' (σ Z w)` for every complex matrix `Z`.
In particular two derivatives of `π` along the same `ι` agree after `ι`. -/
theorem IsDerivedAction.unique (hJ : Jᴴ = J) (hJJ : J * J = 1) {N : Type*} [AddCommGroup N]
    [Module ℂ N] {ι' : N →ₗ[ℂ] X} {σ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ N}
    (hd : IsDerivedAction π ι ρ) (hd' : IsDerivedAction π ι' σ) {v : M} {w : N}
    (h : ι v = ι' w) (Z : Matrix n n ℂ) : ι (ρ Z v) = ι' (σ Z w) := by
  -- On `Y ∈ 𝔲(J)` both sides are the derivative of `t ↦ π (exp tY) (ι v)` at `0`.
  have hY (Y : Matrix.unitaryLieAlgebraOf J) : ι (ρ Y v) = ι' (σ Y w) := by
    have h' := isDerivedAction_iff.1 hd' Y w
    rw [← h] at h'
    exact (isDerivedAction_iff.1 hd Y v).unique h'
  -- Write `Z = Y₁ + i • Y₂` with `Y₁, Y₂ ∈ 𝔲(J)` and use complex linearity.
  obtain ⟨Y₁, Y₂, rfl⟩ : ∃ Y₁ Y₂ : Matrix.unitaryLieAlgebraOf J,
      Z = (Y₁ : Matrix n n ℂ) + Complex.I • (Y₂ : Matrix n n ℂ) :=
    ⟨_, _, eq_unitaryLiePart_add_I_smul hJ hJJ Z⟩
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hY]

end Basic

section Adjoint

open scoped ComplexOrder InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M] [Module ℂ M]
  {A : ℕ} {π : Matrix.unitaryGroupOf J →* X →L[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ}
  {ι : M →ₗ[ℂ] X} {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M}

/-- The invariant form of a unitary representation is positive at every nonzero vector, as a
complex number: `0 < B x x` for the order of `ℂ`. -/
theorem IsUnitaryRep.form_self_pos (hπ : IsUnitaryRep A π B) {x : X} (hx : x ≠ 0) :
    0 < B x x :=
  Complex.lt_def.2 ⟨hπ.pos x hx, (Complex.conj_eq_iff_im.1 (hπ.conj_symm x x)).symm⟩

/-- The invariant form of a unitary representation is nonnegative on the diagonal, as a complex
number: `0 ≤ B x x` for the order of `ℂ`. -/
theorem IsUnitaryRep.form_self_nonneg (hπ : IsUnitaryRep A π B) (x : X) : 0 ≤ B x x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hπ.form_self_pos hx).le

/-- The elements of the real Lie algebra `𝔲(J)` act by skew operators for the invariant form: if
`ρ` is the derivative of `π` along `ι`, then `B (ι (ρ Y v)) (ι w) = -B (ι v) (ι (ρ Y w))` for
`Y ∈ 𝔲(J)`. -/
theorem IsDerivedAction.form_apply_eq_neg (hπ : IsUnitaryRep A π B) (hd : IsDerivedAction π ι ρ)
    (Y : Matrix.unitaryLieAlgebraOf J) (v w : M) :
    B (ι (ρ Y v)) (ι w) = -B (ι v) (ι (ρ Y w)) := by
  -- Differentiate `B (ι v) (π (exp (-tY)) (ι w)) = conj (B (ι w) (π (exp tY) (ι v)))` at `t = 0`.
  have h_inv (t : ℝ) : (expU (t • -Y))⁻¹ = expU (t • Y) := by
    rw [smul_neg, ← neg_smul, inv_eq_iff_mul_eq_one, ← expU_add_smul, neg_add_cancel, zero_smul,
      expU_zero]
  have h_fun : (fun t : ℝ ↦ B (ι v) (π (expU (t • -Y)) (ι w))) =
      fun t ↦ star (B (ι w) (π (expU (t • Y)) (ι v))) := by
    funext t
    rw [hπ.apply_apply_eq_inv, h_inv, Complex.star_def, hπ.conj_symm]
  have h_left : HasDerivAt (fun t : ℝ ↦ B (ι v) (π (expU (t • -Y)) (ι w)))
      (B (ι v) (ι (ρ ((-Y : Matrix.unitaryLieAlgebraOf J) : Matrix n n ℂ) w))) 0 :=
    ((B (ι v)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (isDerivedAction_iff.1 hd (-Y) w)
  have h_right : HasDerivAt (fun t : ℝ ↦ star (B (ι w) (π (expU (t • Y)) (ι v))))
      (star (B (ι w) (ι (ρ Y v)))) 0 :=
    (((B (ι w)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (isDerivedAction_iff.1 hd Y v)).star
  rw [h_fun] at h_left
  have h := h_right.unique h_left
  rw [Complex.star_def, hπ.conj_symm] at h
  rw [h]
  simp

/-- The adjoint of `ρ Z` for the invariant form is `ρ (J * Zᴴ * J)`: if `J` is a hermitian
involution and `ρ` is the derivative of `π` along `ι`, then
`B (ι (ρ Z v)) (ι w) = B (ι v) (ι (ρ (J * Zᴴ * J) w))` for every complex matrix `Z`. -/
theorem IsDerivedAction.form_apply_eq (hJ : Jᴴ = J) (hJJ : J * J = 1) (hπ : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) (Z : Matrix n n ℂ) (v w : M) :
    B (ι (ρ Z v)) (ι w) = B (ι v) (ι (ρ (J * Zᴴ * J) w)) := by
  -- Write `Z = Y₁ + i • Y₂` with `Y₁, Y₂ ∈ 𝔲(J)`; then `J * Zᴴ * J = -Y₁ + i • Y₂`.
  obtain ⟨Y₁, Y₂, rfl⟩ : ∃ Y₁ Y₂ : Matrix.unitaryLieAlgebraOf J,
      Z = (Y₁ : Matrix n n ℂ) + Complex.I • (Y₂ : Matrix n n ℂ) :=
    ⟨_, _, eq_unitaryLiePart_add_I_smul hJ hJJ Z⟩
  have hY (Y : Matrix.unitaryLieAlgebraOf J) : J * (Y : Matrix n n ℂ)ᴴ * J = -Y :=
    (Matrix.mem_unitaryLieAlgebraOf_iff' hJJ).1 Y.property
  have h_adj : J * ((Y₁ : Matrix n n ℂ) + Complex.I • (Y₂ : Matrix n n ℂ))ᴴ * J =
      -(Y₁ : Matrix n n ℂ) + Complex.I • (Y₂ : Matrix n n ℂ) := by
    simp [Matrix.mul_add, Matrix.add_mul, hY]
  rw [h_adj]
  simp only [map_add, map_smul, map_neg, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, map_smulₛₗ, add_apply, smul_apply, hd.form_apply_eq_neg hπ,
    Complex.conj_I, smul_eq_mul]
  ring

/-- Let `ρ` be the derivative along `ι` of a unitary representation `π` of `U(J)` with invariant
form `B`, for a hermitian involution `J`. Then the kernel of `ι` is stable under every `ρ Y`, so
that `ρ` descends to the range of `ι`. -/
theorem IsDerivedAction.ker_le_comap (hJ : Jᴴ = J) (hJJ : J * J = 1) (hπ : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) (Y : Matrix n n ℂ) :
    LinearMap.ker ι ≤ (LinearMap.ker ι).comap (ρ Y) := by
  -- If `ι w = 0`, then `B (ι (ρ Y w)) (ι (ρ Y w)) = B (ι w) (ι (ρ (J * Yᴴ * J) (ρ Y w))) = 0`,
  -- and `B` is positive definite.
  intro w hw
  rw [LinearMap.mem_ker] at hw
  rw [Submodule.mem_comap, LinearMap.mem_ker]
  by_contra h
  have hpos := hπ.pos _ h
  rw [hd.form_apply_eq hJ hJJ hπ, hw, map_zero] at hpos
  simp at hpos

/-- A linear map `j : X → H` that carries the invariant form `B` of a unitary representation to the
inner product of `H` is injective, since `B` is positive definite. -/
theorem IsUnitaryRep.ker_eq_bot_of_inner_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hπ : IsUnitaryRep A π B) (j : X →ₗ[ℂ] H)
    (hj : ∀ x y : X, ⟪j x, j y⟫_ℂ = B x y) : LinearMap.ker j = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun x hx ↦ ?_
  by_contra h
  have hpos := hπ.pos x h
  rw [← hj, hx, inner_zero_left, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

end Adjoint

section InnerProductSpace

universe u

open scoped InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {A : ℕ} {π : Matrix.unitaryGroupOf J →* X →L[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ}

/-- The invariant form `B` of a unitary representation `π` is the inner product of an inner product
space `H`, in the universe of `X` and linearly isomorphic to `X` by `j`, and every `π g` is an
isometry for its norm: `⟪j x, j y⟫ = B x y` and `‖j (π g x)‖ = ‖j x‖`. The space `H` need not be
complete, and `j` need not be continuous. -/
theorem IsUnitaryRep.exists_innerProductSpace (hπ : IsUnitaryRep A π B) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (j : X ≃ₗ[ℂ] H),
      (∀ x y : X, ⟪j x, j y⟫_ℂ = B x y) ∧
        ∀ (g : Matrix.unitaryGroupOf J) (x : X), ‖j (π g x)‖ = ‖j x‖ := by
  -- `B` is a positive definite hermitian form, so it is the inner product of its pairing space;
  -- take `j = LinearMap.PairingSpace.equiv B`
  let := B.isPosDef_toLinearMap₁₂ hπ.conj_symm hπ.pos
  refine ⟨LinearMap.PairingSpace (ContinuousLinearMap.toLinearMap₁₂ B), inferInstance,
    inferInstance, LinearMap.PairingSpace.equiv _, LinearMap.PairingSpace.inner_def _, fun g x ↦ ?_⟩
  -- `π g` preserves `B`, so it acts on the pairing space as a linear isometry
  rw [← ContinuousLinearMap.coe_coe,
    ← LinearMap.PairingSpace.linearIsometry_apply _ _ (hπ.invariant g), LinearIsometry.norm_map]

end InnerProductSpace

section ContRepresentation

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A strongly continuous unitary representation `π` of `U(J)` on an inner product space is a
unitary representation of exponent `0` whose invariant form is the inner product. -/
theorem isUnitaryRep_of_isUnitary {π : ContRepresentation ℂ (Matrix.unitaryGroupOf J) H}
    (hu : π.IsUnitary) (hc : ∀ x, Continuous fun g ↦ π g x) :
    IsUnitaryRep 0 π.toMonoidHom (innerSL ℂ) where
  continuous := hc
  invariant g x y := by
    simpa only [innerSL_apply_apply, ContRepresentation.toMonoidHom_apply] using
      hu.inner_map_map g x y
  conj_symm x y := by simp
  pos x hx := by simpa using (re_inner_self_pos (𝕜 := ℂ)).2 hx
  growth := ⟨1, fun g ↦ (hu.norm_le_one g).trans_eq (by simp)⟩

end ContRepresentation

section DefiningRep

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

/-- The defining representation gives a coefficient map: `g ↦ (v ↦ g *ᵥ v)` is a coefficient map
for the `𝔤𝔩_n`-module `n → ℂ` on which `Y` acts by `v ↦ Y *ᵥ v`. -/
theorem isCoeffMap_mulVecLin :
    IsCoeffMap (Matrix.toLinAlgEquiv' : Matrix n n ℂ ≃ₐ[ℂ] Module.End ℂ (n → ℂ)).toAlgHom.toLieHom
      fun g : Matrix.unitaryGroupOf J ↦ ((g : GL n ℂ) : Matrix n n ℂ).mulVecLin := by
  refine isCoeffMap_iff.2 fun g Y v t ↦ ?_
  -- Apply the linear map `M ↦ M *ᵥ v` to the derivative of `s ↦ g * expU (s • Y)`.
  let L : Matrix n n ℂ →ₗ[ℝ] n → ℂ :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun r M ↦ Matrix.smul_mulVec r M v }
  have h := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t
    (TauCeti.hasDerivAt_const_mul_expU_smul_const Y g t)
  simp only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', L, LinearMap.coe_mk,
    AddHom.coe_mk] at h
  simp only [AlgHom.toLieHom_apply, AlgEquiv.coe_toAlgHom,
    Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  exact h

end DefiningRep

section Integrated

open scoped Matrix.Norms.L2Operator

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  [MeasurableSpace (Matrix.unitaryGroupOf J)] [OpensMeasurableSpace (Matrix.unitaryGroupOf J)]
  {A : ℕ} {C : ℝ} {π : Matrix.unitaryGroupOf J →* X →L[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ}
  {μ : Measure (Matrix.unitaryGroupOf J)} {f : Matrix.unitaryGroupOf J → ℂ}

/-- For a strongly continuous representation of `U(J)` with `‖π g‖ ≤ C ‖g‖ ^ A` for all `g`, if
`g ↦ f g * ‖g‖ ^ A` is integrable then so is each `g ↦ f g • π g x`. -/
theorem integrable_smul_apply_of_norm_le (hcont : ∀ x, Continuous fun g ↦ π g x)
    (hC : ∀ g, ‖π g‖ ≤ C * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A)
    (hf : Integrable (fun g ↦ f g * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A) μ) (x : X) :
    Integrable (fun g ↦ f g • π g x) μ := by
  by_cases hpos : ∀ g : Matrix.unitaryGroupOf J, 0 < ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A
  swap
  · -- Some `‖g₀‖ ^ A` vanishes (this happens for empty `n` and `A ≠ 0`). Then the growth bound
    -- gives `π g₀ = 0`, hence `π g = π (g g₀⁻¹) π g₀ = 0` for every `g`.
    push Not at hpos
    obtain ⟨g₀, hg₀⟩ := hpos
    have h₀ : π g₀ = 0 := by
      refine norm_le_zero_iff.1 ((hC g₀).trans ?_)
      rw [le_antisymm hg₀ (by positivity), mul_zero]
    have hπ₀ (g : Matrix.unitaryGroupOf J) : π g = 0 := by
      rw [← inv_mul_cancel_right g g₀, map_mul, h₀, mul_zero]
    simp [hπ₀]
  -- The integrand is `f g * ‖g‖ ^ A` times `(‖g‖ ^ A)⁻¹ • π g x`, which is bounded by `C ‖x‖`.
  have : SecondCountableTopology (Matrix.unitaryGroupOf J) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have h_cont : Continuous fun g : Matrix.unitaryGroupOf J ↦
      ((‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A : ℝ) : ℂ)⁻¹ • π g x :=
    (Complex.continuous_ofReal.comp ((Units.continuous_val.comp continuous_induced_dom).norm.pow
      A)).inv₀ (fun g ↦ Complex.ofReal_ne_zero.2 (hpos g).ne') |>.smul (hcont x)
  have h_bound (g : Matrix.unitaryGroupOf J) :
      ‖((‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A : ℝ) : ℂ)⁻¹ • π g x‖ ≤ C * ‖x‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hpos g).le,
      inv_mul_le_iff₀ (hpos g)]
    calc ‖π g x‖ ≤ ‖π g‖ * ‖x‖ := (π g).le_opNorm x
      _ ≤ C * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A * ‖x‖ := by gcongr; exact hC g
      _ = _ := by ring
  refine (hf.smul_bdd _ h_cont.aestronglyMeasurable (.of_forall h_bound)).congr
    (.of_forall fun g ↦ ?_)
  simp only [Pi.smul_apply', smul_smul]
  rw [mul_assoc, ← Complex.ofReal_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hpos g).ne'),
    mul_one]

/-- For a unitary representation of exponent `A` of `U(J)`, if `g ↦ f g * ‖g‖ ^ A` is integrable
then so is each `g ↦ f g • π g x`. -/
theorem IsUnitaryRep.integrable_smul_apply (hπ : IsUnitaryRep A π B)
    (hf : Integrable (fun g ↦ f g * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A) μ) (x : X) :
    Integrable (fun g ↦ f g • π g x) μ := by
  obtain ⟨C, hC⟩ := hπ.growth
  exact integrable_smul_apply_of_norm_le hπ.continuous hC hf x

/-- A bounded linear map `T` takes `π(f) x = ∫ f(g) • π g x dμ(g)` to `∫ f(g) • T (π g x) dμ(g)`,
for a strongly continuous representation of `U(J)` on a Banach space with `‖π g‖ ≤ C ‖g‖ ^ A`
for all `g`, and `g ↦ f g * ‖g‖ ^ A` integrable. -/
theorem map_pointwiseIntegral_of_norm_le [CompleteSpace X] [CompleteSpace Y]
    (hcont : ∀ x, Continuous fun g ↦ π g x)
    (hC : ∀ g, ‖π g‖ ≤ C * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A)
    (hf : Integrable (fun g ↦ f g * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A) μ)
    (T : X →L[ℂ] Y) (x : X) :
    T (ContinuousLinearMap.pointwiseIntegral μ (fun g ↦ f g • π g) x) =
      ∫ g, f g • T (π g x) ∂μ := by
  simpa using
    ContinuousLinearMap.map_pointwiseIntegral (F := fun g ↦ f g • π g)
      (integrable_smul_apply_of_norm_le hcont hC hf) T x

/-- A bounded linear map `T` takes `π(f) x = ∫ f(g) • π g x dμ(g)` to `∫ f(g) • T (π g x) dμ(g)`,
for a unitary representation of exponent `A` on a Banach space and `g ↦ f g * ‖g‖ ^ A`
integrable. -/
theorem IsUnitaryRep.map_pointwiseIntegral [CompleteSpace X] [CompleteSpace Y]
    (hπ : IsUnitaryRep A π B)
    (hf : Integrable (fun g ↦ f g * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A) μ)
    (T : X →L[ℂ] Y) (x : X) :
    T (ContinuousLinearMap.pointwiseIntegral μ (fun g ↦ f g • π g) x) =
      ∫ g, f g • T (π g x) ∂μ := by
  obtain ⟨C, hC⟩ := hπ.growth
  exact map_pointwiseIntegral_of_norm_le hπ.continuous hC hf T x

section FixedVector

variable [CompleteSpace X]

/-- Let `π` be a unitary representation of exponent `A` on a Banach space, `g ↦ f g * ‖g‖ ^ A`
integrable, and `x` a vector whose diagonal coefficient `φ g = B x (π g x)` satisfies
`∫ f(y) φ(g y) dμ(y) = φ(g)` for all `g`. Then
`π(f) x = ∫ f(g) • π g x dμ(g)` equals `x`. -/
theorem IsUnitaryRep.pointwiseIntegral_apply_eq_self (hπ : IsUnitaryRep A π B)
    (hf : Integrable (fun g ↦ f g * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A) μ) {x : X}
    (hx : ∀ g, ∫ y, f y * B x (π (g * y) x) ∂μ = B x (π g x)) :
    ContinuousLinearMap.pointwiseIntegral μ (fun g ↦ f g • π g) x = x := by
  set Tx := ContinuousLinearMap.pointwiseIntegral μ (fun g ↦ f g • π g) x
  -- `d = π(f) x - x` is `B`-orthogonal to the orbit of `x`, hence to `π(f) x` and `x`
  set d := Tx - x
  have h_int (z : X) : B z Tx = ∫ y, f y * B z (π y x) ∂μ := by
    simpa [smul_eq_mul] using hπ.map_pointwiseIntegral hf (B z) x
  have h_orth (g : Matrix.unitaryGroupOf J) : B (π g x) d = 0 := by
    have h_coeff (y : Matrix.unitaryGroupOf J) : B (π g x) (π y x) = B x (π (g⁻¹ * y) x) := by
      rw [map_mul, mul_apply_eq_comp, hπ.apply_apply_eq_inv g⁻¹, inv_inv]
    have h_x : B (π g x) x = B x (π g⁻¹ x) := by
      rw [hπ.apply_apply_eq_inv g⁻¹, inv_inv]
    rw [map_sub, h_int, h_x, ← hx g⁻¹, sub_eq_zero]
    exact integral_congr_ae (.of_forall fun y ↦ by simp only [h_coeff])
  have h_orth' (g : Matrix.unitaryGroupOf J) : B d (π g x) = 0 := by
    rw [← hπ.conj_symm, h_orth, map_zero]
  have h_zero : B d d = 0 := by
    have h_one : B d x = 0 := by simpa using h_orth' 1
    rw [show d = Tx - x from rfl, map_sub (B d), h_int, h_one, sub_zero]
    simp [h_orth']
  by_contra h_ne
  simpa [h_zero] using hπ.pos d (sub_ne_zero.2 h_ne)

/-- Let `π` be a unitary representation of exponent `A` on a Banach space, `g ↦ f g * ‖g‖ ^ A`
integrable, and `x` a vector whose diagonal coefficient is a multiple of a function `ψ`,
`B x (π g x) = B x x * ψ g`, where `ψ` satisfies `∫ f(y) ψ(g y) dμ(y) = ψ(g)` for all `g`.
Then `π(f) x = x`. -/
theorem IsUnitaryRep.pointwiseIntegral_apply_eq_self_of_coeff_eq_mul (hπ : IsUnitaryRep A π B)
    (hf : Integrable (fun g ↦ f g * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A) μ) {x : X}
    {ψ : Matrix.unitaryGroupOf J → ℂ} (hψ : ∀ g, B x (π g x) = B x x * ψ g)
    (hfψ : ∀ g, ∫ y, f y * ψ (g * y) ∂μ = ψ g) :
    ContinuousLinearMap.pointwiseIntegral μ (fun g ↦ f g • π g) x = x :=
  hπ.pointwiseIntegral_apply_eq_self hf fun g ↦ by
    simp_rw [hψ, mul_left_comm (f _), integral_const_mul, hfψ]

end FixedVector

end Integrated

end TauCeti.DiscreteSeries
