/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.RepresentationTheory.DiscreteSeries.UnitaryLie
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bump functions and smearing on the unitary group of a Hermitian form

Let `J` be a Hermitian involution, the Gram matrix of a Hermitian form, and let
`U(J) = Matrix.unitaryGroupOf J`. This file builds the bump-function and smearing layer
on `U(J)`:

* `TauCeti.smoothUnitaryFunctions.continuous`: a smooth function on `U(J)` is continuous.
* `TauCeti.hasDerivAt_curve` and `TauCeti.hasDerivAt_rightDeriv_expU`: the chain rule for
  smooth functions on `U(J)` along a curve whose logarithmic derivative is a matrix `X`,
  and along the one-parameter subgroups `t ↦ g * expU (t • Y)`.
* `TauCeti.rightDeriv_apply_eq_of_hasFDerivAt` and `TauCeti.rightDeriv_comp_clm`: right
  derivatives are computed by any smooth extension to matrices, and are local.
* `TauCeti.bumps`: the smooth functions on `U(J)` with compact support.
* `TauCeti.bumpDeriv`: the action of `𝔤𝔩_n(ℂ)` on bump functions by right derivatives.
* `TauCeti.smear`: for a continuous `F` and a measure `μ` on `U(J)`, the convolution
  `α ↦ (g ↦ ∫ y, α y⁻¹ • F (g * y) ∂μ)` of `F` with a bump function `α`.
* `TauCeti.hasDerivAt_smear` and `TauCeti.rightDeriv_smear`: a right derivative of a
  smearing falls on the bump function.

## Provenance

Adapted from the bump-convolution part of
`src/Lib/DiscreteSeries/FlenstedJensen/RightDerivatives.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC):
`New.SmoothU.continuous`, `New.hasDerivAt_curve`, `New.hasDerivAt_rightDeriv_expU`,
`New.rightDeriv_apply_eq_of_hasFDerivAt`, `New.rightDeriv_comp_clm`,
`New.DiscreteSeries.Bumps`, `New.DiscreteSeries.bumpDeriv`,
`New.DiscreteSeries.norm_bump_smul_sub_le_indicator`,
`New.DiscreteSeries.integrable_bump_inv_smul`, `New.DiscreteSeries.smear`,
`New.DiscreteSeries.smear_apply_eq_integral_inv_mul`, `New.DiscreteSeries.hasDerivAt_smear`
and `New.DiscreteSeries.rightDeriv_smear`, with three formulation changes. First, the
group is `Matrix.unitaryGroupOf J` for a general Hermitian involution `J`, not the
sign-matrix group `U (signMatrix ε)` of the source. Second, the source's bundled
`GlModule` actions are the bare Lie homomorphisms `TauCeti.rightDeriv` of the foundation
layer, and `bumpDeriv` is its restriction to the bump submodule. Third, the source
integrates against the `volume` of its own Haar measure space structure on the group;
here the measure `μ` on `U(J)` is an explicit argument of `smear`, with the invariance
and finiteness properties the proofs use carried as instance hypotheses on `μ`.
-/

public section

open Matrix MeasureTheory Topology ContinuousLinearMap

open scoped ContDiff Matrix.Norms.Operator
open scoped ContDiff Matrix.Norms.Operator Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! ### Smooth functions on the group are continuous, and the chain rule -/

/-- The matrix of an element of `U(J)`, as a continuous function of the element. -/
theorem continuous_unitaryGroupOf_val :
    Continuous fun g : Matrix.unitaryGroupOf J ↦ g.val.val := by
  fun_prop

/-- A smooth function on `U(J)` is continuous. -/
@[fun_prop]
theorem smoothUnitaryFunctions.continuous (f : smoothUnitaryFunctions J V) :
    Continuous f.val := by
  obtain ⟨F, rfl⟩ := smoothMatrixFunctions.restrictUnitary.surjective_rangeRestrict f
  have hfun : (smoothMatrixFunctions.restrictUnitary.rangeRestrict F).val
      = fun g : Matrix.unitaryGroupOf J ↦ F.val g.val.val :=
    funext fun g ↦ smoothMatrixFunctions.restrictUnitary_apply F g
  rw [hfun]
  exact (smoothMatrixFunctions.differentiable_coe F).continuous.comp
    continuous_unitaryGroupOf_val

/-- An involution is a unit. -/
theorem isUnit_of_involution (hJJ : J * J = 1) : IsUnit J :=
  ⟨⟨J, J, hJJ, hJJ⟩, rfl⟩

/-- If a curve `γ` in `U(J)` has matrix derivative `(γ t) * X` at `t`, then `X` lies in
the unitary Lie algebra `𝔲(J)`: differentiating `γ(s)ᴴ * J * γ(s) = J` at `t` gives
`Xᴴ * J + J * X = 0`. -/
theorem mem_unitaryLie_of_hasDerivAt {γ : ℝ → Matrix.unitaryGroupOf J} {t : ℝ}
    {X : Matrix n n ℂ}
    (hγ : HasDerivAt (fun s : ℝ ↦ (γ s).val.val) ((γ t).val.val * X) t) :
    X ∈ unitaryLieAlgebraOf J := by
  have hmem : ∀ s : ℝ, (γ s).val.valᴴ * J * (γ s).val.val = J := fun s ↦
    Matrix.mem_unitaryGroupOf_iff.1 (γ s).property
  have hstar : HasDerivAt (fun s : ℝ ↦ (γ s).val.valᴴ) ((γ t).val.val * X)ᴴ t := by
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    have hγij : HasDerivAt (fun s : ℝ ↦ (γ s).val.val j i) (((γ t).val.val * X) j i) t :=
      (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hγ) j)) i
    simpa only [Matrix.conjTranspose_apply] using hγij.star
  have hprod : HasDerivAt (fun s : ℝ ↦ (γ s).val.valᴴ * J * (γ s).val.val)
      (((γ t).val.val * X)ᴴ * J * (γ t).val.val
        + (γ t).val.valᴴ * J * ((γ t).val.val * X)) t :=
    (hstar.mul_const J).mul hγ
  have hzero := hprod.unique ((hasDerivAt_const t J).congr_of_eventuallyEq
    (.of_forall hmem))
  rw [mem_unitaryLieAlgebraOf_iff]
  have e1 : (γ t).val.valᴴ * J * (γ t).val.val = J := hmem t
  have e2 : ((γ t).val.val * X)ᴴ * J * (γ t).val.val = Xᴴ * J := by
    rw [conjTranspose_mul]
    calc Xᴴ * (γ t).val.valᴴ * J * (γ t).val.val
        = Xᴴ * ((γ t).val.valᴴ * J * (γ t).val.val) := by
          simp only [Matrix.mul_assoc]
      _ = Xᴴ * J := by rw [e1]
  have e3 : (γ t).val.valᴴ * J * ((γ t).val.val * X) = J * X := by
    calc (γ t).val.valᴴ * J * ((γ t).val.val * X)
        = ((γ t).val.valᴴ * J * (γ t).val.val) * X := by
          simp only [Matrix.mul_assoc]
      _ = J * X := by rw [e1]
  rw [e2, e3] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- Chain rule along a curve `γ` in `U(J)`: if the matrix of `γ` satisfies
`γ'(t) = γ(t) X`, then, for a smooth function `f` on the group, the derivative of
`f ∘ γ` at `t` is the right derivative of `f` along `X` at `γ t`. -/
theorem hasDerivAt_curve (hJ : Jᴴ = J) (hJJ : J * J = 1) (f : smoothUnitaryFunctions J V)
    {γ : ℝ → Matrix.unitaryGroupOf J} {t : ℝ} {X : Matrix n n ℂ}
    (hγ : HasDerivAt (fun s : ℝ ↦ (γ s).val.val) ((γ t).val.val * X) t) :
    HasDerivAt (fun s : ℝ ↦ f.val (γ s)) ((rightDeriv hJ hJJ X f).val (γ t)) t := by
  obtain ⟨F, rfl⟩ := smoothMatrixFunctions.restrictUnitary.surjective_rangeRestrict f
  have hX : X ∈ unitaryLieAlgebraOf J := mem_unitaryLie_of_hasDerivAt hγ
  have h_re : ((unitaryLiePart hJ hJJ X : unitaryLieAlgebraOf J) : Matrix n n ℂ) = X :=
    coe_unitaryLiePart_of_mem hJ hJJ hX
  have h_im : ((unitaryLiePart hJ hJJ (-Complex.I • X) : unitaryLieAlgebraOf J) :
      Matrix n n ℂ) = 0 := by
    rw [unitaryLiePart_neg_I_smul_of_mem hJ hJJ hX, ZeroMemClass.coe_zero]
  have key := (smoothMatrixFunctions.differentiable_coe F _).hasFDerivAt.comp_hasDerivAt t hγ
  have e1 : (rightDeriv hJ hJJ X
        (smoothMatrixFunctions.restrictUnitary.rangeRestrict F)).val (γ t)
      = fderiv ℝ F.val (γ t).val.val ((γ t).val.val * X) := by
    rw [rightDeriv_restrictUnitary]
    have hpt : (smoothMatrixFunctions.restrictUnitary.rangeRestrict
        (rightDerivMatrix hJ hJJ X F)).val (γ t)
        = (rightDerivMatrix hJ hJJ X F).val (γ t).val.val :=
      smoothMatrixFunctions.restrictUnitary_apply _ _
    rw [hpt, rightDerivMatrix_apply_apply, h_re, h_im]
    simp
  rw [e1]
  have hfun : (fun s ↦ (smoothMatrixFunctions.restrictUnitary.rangeRestrict F).val (γ s))
      = fun s ↦ F.val (γ s).val.val :=
    funext fun s ↦ smoothMatrixFunctions.restrictUnitary_apply F (γ s)
  rw [hfun]
  exact key

/-- For a smooth function `f` on `U(J)`, a point `g` of the group and `Y` in its Lie
algebra, the derivative of `s ↦ f (g * expU (s • Y))` at `t` is the right derivative
of `f` along `Y` at `g * expU (t • Y)`. -/
theorem hasDerivAt_rightDeriv_expU (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (f : smoothUnitaryFunctions J V) (g : Matrix.unitaryGroupOf J)
    (Y : unitaryLieAlgebraOf J) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f.val (g * expU (s • Y)))
      ((rightDeriv hJ hJJ (Y : Matrix n n ℂ) f).val
        (g * expU (t • Y))) t :=
  hasDerivAt_curve hJ hJJ f (hasDerivAt_const_mul_expU_smul_const Y g t)

/-- If a smooth function `f` on `U(J)` is the restriction of a function `F` on matrices
with complex derivative `D` at `g`, then the right derivative of `f` along a complex
matrix `X` has the value `D (g X)` at `g`. -/
theorem rightDeriv_apply_eq_of_hasFDerivAt (hJ : Jᴴ = J) (hJJ : J * J = 1)
    {f : smoothUnitaryFunctions J V} {F : Matrix n n ℂ → V}
    {g : Matrix.unitaryGroupOf J} {D : Matrix n n ℂ →L[ℂ] V}
    (hF : HasFDerivAt F D g.val.val)
    (h_restrict : ∀ x : Matrix.unitaryGroupOf J, F x.val.val = f.val x)
    (X : Matrix n n ℂ) :
    (rightDeriv hJ hJJ X f).val g = D (g.val.val * X) := by
  have h_real (Y : unitaryLieAlgebraOf J) :
      (rightDeriv hJ hJJ (Y : Matrix n n ℂ) f).val g = D (g.val.val * (Y : Matrix n n ℂ)) := by
    have h_chain : HasDerivAt (fun s : ℝ ↦ f.val (g * expU (s • Y)))
        ((D.restrictScalars ℝ) (g.val.val * (Y : Matrix n n ℂ))) 0 := by
      have h1 := (hF.restrictScalars ℝ).comp_hasDerivAt_of_eq 0
        (hasDerivAt_const_mul_expU_smul_const Y g 0) (by simp)
      convert h1 using 1
      · funext s
        exact (h_restrict _).symm
      · congr 1
        simp only [zero_smul, expU_zero, mul_one]
    have h2 := hasDerivAt_rightDeriv_expU hJ hJJ f g Y 0
    have h_eq := h2.unique h_chain
    have h_norm : (rightDeriv hJ hJJ (Y : Matrix n n ℂ) f).val g
        = (D.restrictScalars ℝ) (g.val.val * (Y : Matrix n n ℂ)) := by
      simpa only [zero_smul, expU_zero, mul_one] using h_eq
    exact h_norm.trans (congr_fun (ContinuousLinearMap.coe_restrictScalars' D) _)
  rw [eq_unitaryLiePart_add_I_smul hJ hJJ X]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, Matrix.mul_add,
    Matrix.mul_smul, h_real]

/-- Right derivatives of smooth functions on `U(J)` are local and commute with
continuous linear forms `L`: if `f' = L ∘ f` near `g`, then `X f' = L ∘ X f` near `g`. -/
theorem rightDeriv_comp_clm (hJ : Jᴴ = J) (hJJ : J * J = 1)
    {X : Matrix n n ℂ} {f : smoothUnitaryFunctions J V}
    {f' : smoothUnitaryFunctions J ℂ} {g : Matrix.unitaryGroupOf J}
    (L : V →L[ℂ] ℂ) (h_germ : f'.val =ᶠ[𝓝 g] L ∘ f.val) :
    (rightDeriv hJ hJJ X f').val =ᶠ[𝓝 g] L ∘ (rightDeriv hJ hJJ X f).val := by
  filter_upwards [h_germ.eventually_nhds] with y hy
  have h_real (Y : unitaryLieAlgebraOf J) :
      (rightDeriv hJ hJJ (Y : Matrix n n ℂ) f').val y
        = L ((rightDeriv hJ hJJ (Y : Matrix n n ℂ) f).val y) := by
    have h_tendsto : Filter.Tendsto (fun t : ℝ ↦ y * expU (t • Y)) (𝓝 0) (𝓝 y) := by
      have hemb := Matrix.unitaryGroupOf.isClosedEmbedding_val
        (isUnit_of_involution hJJ)
      have hcont : Continuous fun t : ℝ ↦ y * expU (t • Y) := by
        have hfun : (fun g : Matrix.unitaryGroupOf J ↦ g.val.val)
              ∘ (fun t : ℝ ↦ y * expU (t • Y))
            = fun t : ℝ ↦ y.val.val * (expU (t • Y)).val.val := by
          funext t
          simp only [Function.comp_apply, Subgroup.coe_mul, Units.val_mul]
        have hcomp : Continuous ((fun g : Matrix.unitaryGroupOf J ↦ g.val.val)
            ∘ (fun t : ℝ ↦ y * expU (t • Y))) := by
          rw [hfun]
          exact continuous_iff_continuousAt.mpr fun t ↦
            (hasDerivAt_const_mul_expU_smul_const Y y t).continuousAt
        exact hemb.isEmbedding.continuous_iff.mpr hcomp
      exact hcont.tendsto' 0 y (by simp)
    have hev : (fun t : ℝ ↦ f'.val (y * expU (t • Y)))
        =ᶠ[𝓝 0] (L.restrictScalars ℝ) ∘ (fun s : ℝ ↦ f.val (y * expU (s • Y))) :=
      h_tendsto.eventually hy
    have h_deriv : HasDerivAt (fun t : ℝ ↦ f'.val (y * expU (t • Y)))
        (L ((rightDeriv hJ hJJ (Y : Matrix n n ℂ) f).val (y * expU ((0 : ℝ) • Y)))) 0 :=
      ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_rightDeriv_expU hJ hJJ f y Y 0)).congr_of_eventuallyEq hev
    have h3 := (hasDerivAt_rightDeriv_expU hJ hJJ f' y Y 0).unique h_deriv
    simpa using h3
  rw [eq_unitaryLiePart_add_I_smul hJ hJJ X]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    h_real]

/-! ### Bump functions and their right derivatives -/

/-- The smooth complex functions with compact support on `U(J)`. -/
abbrev bumps (J : Matrix n n ℂ) : Submodule ℂ (smoothUnitaryFunctions J ℂ) where
  carrier := {β : smoothUnitaryFunctions J ℂ | HasCompactSupport β.val}
  add_mem' := HasCompactSupport.add
  zero_mem' := HasCompactSupport.zero
  smul_mem' _ _ := HasCompactSupport.smul_left

/-- A smooth function on `U(J)` is a bump function if and only if it has
compact support. -/
@[simp]
theorem mem_bumps_iff {β : smoothUnitaryFunctions J ℂ} :
    β ∈ bumps J ↔ HasCompactSupport β.val :=
  Iff.rfl

/-- The additive group structure on bump functions, named explicitly: it is the
submodule structure, recorded so that instance search for endomorphisms of the bump
module does not have to unfold two layers of submodules. -/
noncomputable instance : AddCommGroup (bumps J) := Submodule.addCommGroup (bumps J)

/-- The module structure on bump functions, named explicitly: it is the submodule
structure, recorded for the same reason as `AddCommGroup (bumps J)` above. -/
noncomputable instance : Module ℂ (bumps J) := Submodule.module (bumps J)

/-- A right derivative of a bump function is again a bump function: it vanishes near
every point outside the support, by locality of right derivatives. -/
theorem rightDeriv_mem_bumps (hJ : Jᴴ = J) (hJJ : J * J = 1) (X : Matrix n n ℂ)
    {α : smoothUnitaryFunctions J ℂ} (hα : α ∈ bumps J) :
    rightDeriv hJ hJJ X α ∈ bumps J := by
  refine HasCompactSupport.intro hα fun y hy ↦ ?_
  have h_germ : α.val =ᶠ[𝓝 y] (0 : ℂ →L[ℂ] ℂ) ∘ α.val :=
    notMem_tsupport_iff_eventuallyEq.1 hy
  have h_eq := (rightDeriv_comp_clm hJ hJJ (X := X) (f := α) (f' := α) (g := y) 0
    h_germ).eq_of_nhds
  simpa using h_eq

/-- The action of `𝔤𝔩_n(ℂ)` on bump functions by right derivatives, as a bare Lie
homomorphism: the restriction of `rightDeriv hJ hJJ` to the bump submodule. -/
@[expose]
noncomputable def bumpDeriv (hJ : Jᴴ = J) (hJJ : J * J = 1) :
    Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ (bumps J) where
  toFun X :=
    { toFun := fun α ↦ ⟨rightDeriv hJ hJJ X α.val,
        rightDeriv_mem_bumps hJ hJJ X α.property⟩
      map_add' := fun α β ↦ by
        ext
        simp
      map_smul' := fun c α ↦ by
        ext
        simp }
  map_add' X Y := by
    ext α
    simp
  map_smul' c X := by
    ext α
    simp
  map_lie' := by
    intro X Y
    ext α x
    have h := LieHom.map_lie ((rightDeriv (V := ℂ) hJ hJJ)) X Y
    have hx : (((rightDeriv (V := ℂ) hJ hJJ) ⁅X, Y⁆) α.val).val x
        = ((⁅(rightDeriv (V := ℂ) hJ hJJ) X,
            (rightDeriv (V := ℂ) hJ hJJ) Y⁆) α.val).val x :=
      congrFun (congrArg Subtype.val (congrFun (congrArg DFunLike.coe h) α.val)) x
    have hexp :
        ((⁅(rightDeriv (V := ℂ) hJ hJJ) X,
            (rightDeriv (V := ℂ) hJ hJJ) Y⁆) α.val).val x
        = (((rightDeriv (V := ℂ) hJ hJJ) X)
            (((rightDeriv (V := ℂ) hJ hJJ) Y) α.val)).val x
          - (((rightDeriv (V := ℂ) hJ hJJ) Y)
            (((rightDeriv (V := ℂ) hJ hJJ) X) α.val)).val x := rfl
    exact hx.trans hexp

/-- The bump derivative `bumpDeriv X β`, as a smooth function, is the right
derivative `rightDeriv X β` of the underlying smooth function. -/
@[simp]
theorem bumpDeriv_apply (hJ : Jᴴ = J) (hJJ : J * J = 1) (Z : Matrix n n ℂ)
    (β : bumps J) : (bumpDeriv hJ hJJ Z β).val = rightDeriv hJ hJJ Z β.val :=
  rfl

/-! ### Smearing a continuous function by a bump function -/

section Smear

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Let `A` be a smooth extension of a bump function `α` to all matrices, let `N` be a
set in `U(J)` and let `K = tsupport α * N⁻¹`. If `A` is `L`-Lipschitz on the matrices
of `K * N`, then, for `g` and `g₀` in `N`, the function
`y ↦ α (y⁻¹ * g) • F y - α (y⁻¹ * g₀) • F y` is bounded by
`‖F y‖ * L * ‖y⁻¹‖ * ‖g - g₀‖` on `K⁻¹` and vanishes elsewhere. -/
theorem norm_bump_smul_sub_le_indicator (F : Matrix.unitaryGroupOf J → E) (α : bumps J)
    {A : smoothMatrixFunctions n ℂ}
    (hA : smoothMatrixFunctions.restrictUnitary (J := J) A = α.val.val)
    {N : Set (Matrix.unitaryGroupOf J)} {L : ℝ≥0}
    (hL : LipschitzOnWith L A.val
      ((fun x : Matrix.unitaryGroupOf J ↦ x.val.val) '' (tsupport α.val.val * N⁻¹ * N)))
    (y : Matrix.unitaryGroupOf J) {g g₀ : Matrix.unitaryGroupOf J}
    (hg : g ∈ N) (hg₀ : g₀ ∈ N) :
    ‖α.val.val (y⁻¹ * g) • F y - α.val.val (y⁻¹ * g₀) • F y‖ ≤
      (tsupport α.val.val * N⁻¹)⁻¹.indicator
          (fun z : Matrix.unitaryGroupOf J ↦ ‖F z‖ * L * ‖z⁻¹.val.val‖) y *
        ‖g.val.val - g₀.val.val‖ := by
  by_cases hy : y ∈ (tsupport α.val.val * N⁻¹)⁻¹
  · have hα (x : Matrix.unitaryGroupOf J) : α.val.val x = A.val x.val.val :=
      (congrFun hA x).symm.trans (smoothMatrixFunctions.restrictUnitary_apply A x)
    have h_mem {x : Matrix.unitaryGroupOf J} (hx : x ∈ N) : (y⁻¹ * x).val.val ∈
        (fun z : Matrix.unitaryGroupOf J ↦ z.val.val) '' (tsupport α.val.val * N⁻¹ * N) :=
      Set.mem_image_of_mem _ (Set.mul_mem_mul hy hx)
    calc
      _ = ‖A.val (y⁻¹ * g).val.val - A.val (y⁻¹ * g₀).val.val‖ * ‖F y‖ := by
        rw [← sub_smul, norm_smul, hα, hα]
      _ ≤ L * ‖y⁻¹.val.val * (g.val.val - g₀.val.val)‖ * ‖F y‖ := by
          grw [hL.norm_sub_le (h_mem hg) (h_mem hg₀)]
          simp [Matrix.mul_sub]
      _ ≤ L * (‖y⁻¹.val.val‖ * ‖g.val.val - g₀.val.val‖) * ‖F y‖ := by
          grw [norm_mul_le]
      _ = _ := by rw [Set.indicator_of_mem hy]; ring
  · have h_zero {x : Matrix.unitaryGroupOf J} (hx : x ∈ N) :
        α.val.val (y⁻¹ * x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h_supp
      exact hy (by
        have h2 : (y⁻¹ * x) * x⁻¹ ∈ tsupport α.val.val * N⁻¹ :=
          Set.mul_mem_mul h_supp (Set.inv_mem_inv.2 hx)
        simpa only [Set.mem_inv, mul_inv_cancel_right] using h2)
    rw [Set.indicator_of_notMem hy]
    simp [h_zero hg, h_zero hg₀]

/-- The dominating bound for differentiating a smearing under the integral sign:
for a compact neighbourhood `N` of the base point `γ t` and a constant `C`
controlling the curve `γ`, there is a function `bound` with `bound · * C`
integrable such that the difference of `y ↦ α (y⁻¹ * γ s) • F y` between `s` and
`t` is at most `bound y * C * ‖s - t‖` whenever `s` is `C`-Lipschitz-close to `t`
and `γ s ∈ N`. -/
theorem exists_integrable_lip_bound
    [MeasurableSpace (Matrix.unitaryGroupOf J)]
    [BorelSpace (Matrix.unitaryGroupOf J)] (μ : Measure (Matrix.unitaryGroupOf J))
    [IsFiniteMeasureOnCompacts μ]
    (hJJ : IsUnit J)
    (F : Matrix.unitaryGroupOf J → E) (hF : Continuous F) (α : bumps J)
    {γ : ℝ → Matrix.unitaryGroupOf J} {t : ℝ} {C : ℝ}
    {N : Set (Matrix.unitaryGroupOf J)} (hN : IsCompact N) (hN_nhds : N ∈ 𝓝 (γ t)) :
    ∃ bound : Matrix.unitaryGroupOf J → ℝ,
      Integrable (fun y : Matrix.unitaryGroupOf J ↦ bound y * C) μ ∧
      ∀ (y : Matrix.unitaryGroupOf J) (s : ℝ),
        ‖(γ s).val.val - (γ t).val.val‖ ≤ C * ‖s - t‖ ∧ γ s ∈ N →
        ‖α.val.val (y⁻¹ * γ s) • F y - α.val.val (y⁻¹ * γ t) • F y‖
          ≤ bound y * C * ‖s - t‖ := by
  have hemb := Matrix.unitaryGroupOf.isClosedEmbedding_val
    hJJ
  have : LocallyCompactSpace (Matrix.unitaryGroupOf J) := hemb.locallyCompactSpace
  obtain ⟨A, hA⟩ : ∃ A, smoothMatrixFunctions.restrictUnitary (J := J) A = α.val.val :=
    α.val.property
  let K : Set (Matrix.unitaryGroupOf J) := tsupport α.val.val * N⁻¹
  have hαc : HasCompactSupport α.val.val := α.property
  have hK : IsCompact K := hαc.isCompact.mul hN.inv
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0,
      LipschitzOnWith L A.val ((fun x : Matrix.unitaryGroupOf J ↦ x.val.val) '' (K * N)) :=
    (contDiff_infty.1 (smoothMatrixFunctions.mem_iff.1 A.property) 1).locallyLipschitz
      |>.locallyLipschitzOn
      |>.exists_lipschitzOnWith_of_compact
        ((hK.mul hN).image_of_continuousOn continuous_unitaryGroupOf_val.continuousOn)
  refine ⟨K⁻¹.indicator
      (fun y : Matrix.unitaryGroupOf J ↦ ‖F y‖ * L * ‖y⁻¹.val.val‖), ?_, ?_⟩
  · have hφ : Continuous fun y : Matrix.unitaryGroupOf J ↦
        ‖F y‖ * L * ‖y⁻¹.val.val‖ :=
      (hF.norm.mul continuous_const).mul
        (continuous_unitaryGroupOf_val.comp continuous_inv).norm
    exact ((hφ.continuousOn.integrableOn_compact hK.inv).integrable_indicator
      hK.inv.measurableSet).mul_const C
  · intro y s hs
    grw [norm_bump_smul_sub_le_indicator F α hA hL y hs.right
      (mem_of_mem_nhds hN_nhds), hs.left, mul_assoc]
    exact Set.indicator_nonneg (fun z _ ↦ by positivity) y

variable [MeasurableSpace (Matrix.unitaryGroupOf J)] [BorelSpace (Matrix.unitaryGroupOf J)]
variable (μ : Measure (Matrix.unitaryGroupOf J)) [IsFiniteMeasureOnCompacts μ]

/-- For continuous `F` and a bump function `α`, the function `y ↦ α y⁻¹ • F y` on
`U(J)` is integrable for a measure that is finite on compact sets. -/
theorem integrable_bump_inv_smul (F : Matrix.unitaryGroupOf J → E)
    (α : bumps J) (hF : Continuous F) :
    Integrable (fun y : Matrix.unitaryGroupOf J ↦ α.val.val y⁻¹ • F y) μ := by
  have hα : HasCompactSupport α.val.val := α.property
  have hcs : HasCompactSupport (fun y : Matrix.unitaryGroupOf J ↦ α.val.val y⁻¹ • F y) :=
    (hα.comp_homeomorph (.inv _)).smul_right
  exact (((smoothUnitaryFunctions.continuous α.val).comp continuous_inv).smul
    hF).integrable_of_hasCompactSupport hcs

/-- Convolution with the continuous function `F`: the linear map that sends a bump
function `α` to the function `g ↦ ∫ y, α y⁻¹ • F (g * y) ∂μ`. -/
@[expose]
noncomputable def smear [CompleteSpace E] (F : Matrix.unitaryGroupOf J → E)
    (hF : Continuous F) :
    bumps J →ₗ[ℂ] Matrix.unitaryGroupOf J → E where
  toFun α g := ∫ y : Matrix.unitaryGroupOf J, α.val.val y⁻¹ • F (g * y) ∂μ
  map_add' := by
    simp [add_smul, integral_add, funext_iff,
      fun g β ↦ integrable_bump_inv_smul μ (fun y ↦ F (g * y)) β
        (hF.comp (continuous_const.mul continuous_id))]
  map_smul' := by simp [mul_smul, integral_smul, funext_iff]

/-- The value of the convolution `smear μ F` of a bump function `α` at `g` is
`∫ y, α y⁻¹ • F (g * y) ∂μ`. -/
@[simp]
theorem smear_apply [CompleteSpace E] (F : Matrix.unitaryGroupOf J → E)
    (hF : Continuous F) (α : bumps J)
    (g : Matrix.unitaryGroupOf J) :
    smear μ F hF α g = ∫ y : Matrix.unitaryGroupOf J, α.val.val y⁻¹ • F (g * y) ∂μ :=
  rfl

/-- By left invariance of the measure, the convolution `smear μ F` of a bump function
`β` at `g` is `∫ y, β (y⁻¹ * g) • F y ∂μ`, in which the variable `g` sits in `β`. -/
theorem smear_apply_eq_integral_inv_mul [CompleteSpace E] [μ.IsMulLeftInvariant]
    (F : Matrix.unitaryGroupOf J → E) (hF : Continuous F) (β : bumps J)
    (g : Matrix.unitaryGroupOf J) :
    smear μ F hF β g
      = ∫ y : Matrix.unitaryGroupOf J, β.val.val (y⁻¹ * g) • F y ∂μ := by
  rw [smear_apply, ← integral_mul_left_eq_self (fun y ↦ β.val.val (y⁻¹ * g) • F y) g]
  simp

/-- If a curve `γ` in `U(J)` has `γ'(t) = γ(t) X`, then, for continuous `F` and a bump
function `α`, the convolution `smear μ F α` along `γ` has at `t` the derivative
`smear μ F (X α) (γ t)`, where `X α = bumpDeriv X α` is the right derivative. -/
theorem hasDerivAt_smear (hJ : Jᴴ = J) (hJJ : J * J = 1)
    [CompleteSpace E] [μ.IsMulLeftInvariant] [MeasurableMul (Matrix.unitaryGroupOf J)]
    (F : Matrix.unitaryGroupOf J → E) (α : bumps J) (hF : Continuous F)
    {γ : ℝ → Matrix.unitaryGroupOf J} {t : ℝ} {X : Matrix n n ℂ}
    (hγ : HasDerivAt (fun s : ℝ ↦ (γ s).val.val) ((γ t).val.val * X) t) :
    HasDerivAt (fun s : ℝ ↦ smear μ F hF α (γ s))
      (smear μ F hF (bumpDeriv hJ hJJ X α) (γ t)) t := by
  have hemb := Matrix.unitaryGroupOf.isClosedEmbedding_val
    (isUnit_of_involution hJJ)
  have : LocallyCompactSpace (Matrix.unitaryGroupOf J) := hemb.locallyCompactSpace
  have : SecondCountableTopology (Matrix.unitaryGroupOf J) :=
    hemb.isEmbedding.secondCountableTopology
  obtain ⟨C, hC⟩ := hγ.isBigO_sub.bound
  obtain ⟨N, hN, hN_nhds⟩ := exists_compact_mem_nhds (γ t)
  obtain ⟨bound, h_int_bound, h_lip⟩ :=
    exists_integrable_lip_bound μ (isUnit_of_involution hJJ) F hF α (C := C) hN hN_nhds
  have h_diff (y : Matrix.unitaryGroupOf J) : HasDerivAt
      (fun s : ℝ ↦ α.val.val (y⁻¹ * γ s) • F y)
      ((rightDeriv hJ hJJ X α.val).val (y⁻¹ * γ t) • F y) t :=
    (hasDerivAt_curve hJ hJJ α.val (by
      have h : HasDerivAt (fun s : ℝ ↦ (y⁻¹.val.val) * (γ s).val.val)
          ((y⁻¹.val.val) * ((γ t).val.val * X)) t := hγ.const_mul (y⁻¹.val.val)
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul,
        Units.val_inv_eq_inv_val, Matrix.mul_assoc] using h)).smul_const (F y)
  have hγcont : ContinuousAt γ t :=
    hemb.isEmbedding.continuousAt_iff.mpr hγ.continuousAt
  have h_near : {s : ℝ | ‖(γ s).val.val - (γ t).val.val‖ ≤ C * ‖s - t‖ ∧ γ s ∈ N} ∈ 𝓝 t :=
    hC.and (hγcont.eventually_mem hN_nhds)
  have h_int_t : Integrable (fun y : Matrix.unitaryGroupOf J ↦
      α.val.val (y⁻¹ * γ t) • F y) μ := by
    simpa using (integrable_bump_inv_smul μ (fun y ↦ F (γ t * y)) α
      (hF.comp (continuous_const.mul continuous_id))).comp_mul_left (γ t)⁻¹
  have h_cont_deriv : Continuous fun y : Matrix.unitaryGroupOf J ↦
      (rightDeriv hJ hJJ X α.val).val (y⁻¹ * γ t) • F y :=
    ((smoothUnitaryFunctions.continuous _).comp
      (continuous_inv.mul continuous_const)).smul hF
  have h_meas_deriv : AEStronglyMeasurable (fun y : Matrix.unitaryGroupOf J ↦
      toSpanSingleton ℝ ((rightDeriv hJ hJJ X α.val).val (y⁻¹ * γ t) • F y)) μ :=
    (toSpanSingletonCLE (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable
      h_cont_deriv.aestronglyMeasurable
  have h_meas : ∀ x ∈ {s : ℝ | ‖(γ s).val.val - (γ t).val.val‖ ≤ C * ‖s - t‖ ∧ γ s ∈ N},
      AEStronglyMeasurable (fun y : Matrix.unitaryGroupOf J ↦
        α.val.val (y⁻¹ * γ x) • F y) μ :=
    fun x _ ↦ (((smoothUnitaryFunctions.continuous α.val).comp
      (continuous_inv.mul continuous_const)).smul hF).aestronglyMeasurable
  obtain ⟨h_int, h_deriv⟩ :=
    hasFDerivAt_integral_of_dominated_loc_of_lip' h_near h_meas h_int_t h_meas_deriv
      (.of_forall h_lip) h_int_bound (.of_forall h_diff)
  have hb := bumpDeriv_apply hJ hJJ X α
  simp only [smear_apply_eq_integral_inv_mul, hb]
  simpa only [ContinuousLinearMap.integral_apply h_int,
    toSpanSingleton_apply, Pi.one_apply, one_smul]
    using h_deriv.hasDerivAt

/-- Suppose the convolution `smear μ F α` of a continuous function `F` with a bump
function `α` is the smooth function `f`. Then for every matrix `X`, the convolution
with the right derivative `bumpDeriv X α` is the right derivative of `f` along `X`. -/
theorem rightDeriv_smear (hJ : Jᴴ = J) (hJJ : J * J = 1)
    [CompleteSpace E] [μ.IsMulLeftInvariant]
    (F : Matrix.unitaryGroupOf J → E) (hF : Continuous F) {α : bumps J}
    {f : smoothUnitaryFunctions J E}
    (hf : smear μ F hF α = f.val) (X : Matrix n n ℂ) :
    smear μ F hF (bumpDeriv hJ hJJ X α) = (rightDeriv hJ hJJ X f).val := by
  have h_real (Y : unitaryLieAlgebraOf J) :
      smear μ F hF (bumpDeriv hJ hJJ (Y : Matrix n n ℂ) α)
        = (rightDeriv hJ hJJ (Y : Matrix n n ℂ) f).val := by
    funext g
    have h_right : HasDerivAt (fun s : ℝ ↦ smear μ F hF α
        (g * expU (s • Y)))
        ((rightDeriv hJ hJJ (Y : Matrix n n ℂ) f).val g) 0 := by
      simpa [hf, -smear_apply] using hasDerivAt_rightDeriv_expU hJ hJJ f g Y 0
    simpa [-smear_apply] using
      (hasDerivAt_smear μ hJ hJJ F α hF (hasDerivAt_const_mul_expU_smul_const
        Y g 0)).unique h_right
  rw [eq_unitaryLiePart_add_I_smul hJ hJJ X]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.coe_add, Submodule.coe_smul, h_real]

end Smear

end TauCeti
