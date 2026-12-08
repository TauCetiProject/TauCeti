/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Exponential.UnitaryGroupOf
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator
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
* `TauCeti.DiscreteSeries.integratedRep μ π f`: the operator `π(f) = ∫ f(g) π(g) dμ(g)`, taken
  pointwise in `x ∈ X`.

## Main results

* `TauCeti.expU_add_smul`: `t ↦ expU (t • Y)` is a one-parameter subgroup.
* `TauCeti.DiscreteSeries.IsUnitaryRep.apply_apply_eq_inv`: the adjoint of `π g` for `B` is
  `π g⁻¹`.
* `TauCeti.DiscreteSeries.IsDerivedAction.isCoeffMap`: if `ρ` is the derivative of `π` along `ι`,
  then `g ↦ φ ∘ π g ∘ ι` is a coefficient map for every bounded linear map `φ`.
* `TauCeti.DiscreteSeries.isCoeffMap_mulVecLin`: the defining representation `g ↦ (v ↦ g *ᵥ v)` is a
  coefficient map for the `𝔤𝔩_n`-module `n → ℂ` with `Y` acting by `v ↦ Y *ᵥ v`.
* `TauCeti.DiscreteSeries.integratedRep_apply`: `π(f) x = ∫ f(g) • π g x dμ` when every integrand
  is integrable.
* `TauCeti.DiscreteSeries.IsUnitaryRep.integrable_smul_apply`: for a representation of growth
  exponent `A`, the integrands are integrable as soon as `f(g) ‖g‖ ^ A` is.
* `TauCeti.DiscreteSeries.IsUnitaryRep.map_integratedRep`: a bounded linear map `T` takes `π(f) x`
  to `∫ f(g) • T (π g x) dμ`.

## Provenance

Adapted from `New.IsUnitaryRep`, `New.IsDerivedAction` and `New.GlModule.IsCoeffMap` in
`src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean`,
`New.IsDerivedAction.isCoeffMap` and `New.IsUnitaryRep.form_apply_eq_form_inv_apply` in
`src/Lib/DiscreteSeries/Rigidity/HighestVectorsAndFiltration.lean`, and `New.integratedRep`,
`New.integrable_smul_rep` and `New.map_integratedRep` in
`src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean`, of the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The group is `Matrix.unitaryGroupOf J` for an
arbitrary matrix `J` rather than the sign-matrix group of the source, the `𝔤𝔩_n`-module is a bare
Lie homomorphism rather than the source's bundled `GlModule`, and `π(f)` is defined for an
arbitrary measure on an arbitrary measurable space, through
`ContinuousLinearMap.exists_apply_eq_integral`, rather than for the Haar measure of the source.
-/

public section

open Matrix MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

/-- The exponential of a line in `𝔲(J)` is a one-parameter subgroup of `U(J)`:
`expU ((s + t) • Y) = expU (s • Y) * expU (t • Y)`. -/
theorem expU_add_smul (Y : unitaryLieAlgebraOf J) (s t : ℝ) :
    expU ((s + t) • Y) = expU (s • Y) * expU (t • Y) := by
  refine Subtype.ext (Units.ext ?_)
  simpa [add_smul] using Matrix.exp_add_of_commute (s • (Y : Matrix n n ℂ))
    (t • (Y : Matrix n n ℂ)) (((Commute.refl _).smul_left s).smul_right t)

end TauCeti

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

end Defs

section Basic

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {X M H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {A : ℕ} {π : Matrix.unitaryGroupOf J →* X →L[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ}
  {ι : M →ₗ[ℂ] X} {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M}

/-- The adjoint of `π g` for the invariant form `B` is `π g⁻¹`. Only the invariance of `B` is
used. -/
theorem IsUnitaryRep.apply_apply_eq_inv (hπ : IsUnitaryRep A π B)
    (g : Matrix.unitaryGroupOf J) (x y : X) : B x (π g y) = B (π g⁻¹ x) y := by
  have h : π g (π g⁻¹ x) = x := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      mul_inv_cancel, map_one, one_apply_eq_self]
  rw [← hπ.invariant g (π g⁻¹ x) y, h]

/-- If `ρ` is the derivative of `π` along `ι`, then `g ↦ φ ∘ π g ∘ ι` is a coefficient map for
`ρ`, for every bounded linear map `φ : X → H`. -/
theorem IsDerivedAction.isCoeffMap (hd : IsDerivedAction π ι ρ) (φ : X →L[ℂ] H) :
    IsCoeffMap ρ fun g ↦ (φ ∘L π g).toLinearMap ∘ₗ ι := by
  intro g Y v t
  -- Move the base point of the derivative at `0` to `t` with the one-parameter group law.
  have h_shift : HasDerivAt (fun s : ℝ ↦ π (expU ((s - t) • Y)) (ι v)) (ι (ρ Y v)) t := by
    have h := hd Y v
    rw [← sub_self t] at h
    exact h.comp_sub_const t t
  have h_fun (s : ℝ) : (φ ∘L π (g * expU (s • Y))) (ι v) =
      (φ ∘L π (g * expU (t • Y))) (π (expU ((s - t) • Y)) (ι v)) := by
    simp only [ContinuousLinearMap.comp_apply]
    refine congrArg φ ?_
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, mul_assoc,
      ← TauCeti.expU_add_smul, add_sub_cancel]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  exact (((φ ∘L π (g * expU (t • Y))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    h_shift).congr_of_eventuallyEq (.of_forall h_fun)

end Basic

section DefiningRep

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

/-- The defining representation gives a coefficient map: `g ↦ (v ↦ g *ᵥ v)` is a coefficient map
for the `𝔤𝔩_n`-module `n → ℂ` on which `Y` acts by `v ↦ Y *ᵥ v`. -/
theorem isCoeffMap_mulVecLin :
    IsCoeffMap (Matrix.toLinAlgEquiv' : Matrix n n ℂ ≃ₐ[ℂ] Module.End ℂ (n → ℂ)).toAlgHom.toLieHom
      fun g : Matrix.unitaryGroupOf J ↦ ((g : GL n ℂ) : Matrix n n ℂ).mulVecLin := by
  intro g Y v t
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

variable {G X Y : Type*} [MeasurableSpace G] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

variable (μ : Measure G) (π : G → X →L[ℂ] X) (f : G → ℂ) in
/-- The operator **`π(f) = ∫ f(g) π(g) dμ(g)`**, taken pointwise: when some bounded operator sends
each `x` to `∫ f(g) • π g x dμ(g)`, this is that operator. Such an operator exists when all the
integrands are integrable (`integratedRep_apply`). Otherwise the value is unspecified. -/
noncomputable def integratedRep : X →L[ℂ] X :=
  Function.invFun (fun T : X →L[ℂ] X ↦ (T : X → X)) fun x ↦ ∫ g, f g • π g x ∂μ

/-- `π(f) x = ∫ f(g) • π g x dμ(g)` when every integrand is integrable. -/
theorem integratedRep_apply {μ : Measure G} {π : G → X →L[ℂ] X} {f : G → ℂ}
    (hf : ∀ x, Integrable (fun g ↦ f g • π g x) μ) (x : X) :
    integratedRep μ π f x = ∫ g, f g • π g x ∂μ := by
  -- Some bounded operator is `x ↦ ∫ f(g) • π g x`; on an incomplete space all these integrals
  -- vanish, and that operator is `0`.
  obtain ⟨T, hT⟩ : ∃ T : X →L[ℂ] X, ∀ x, T x = ∫ g, f g • π g x ∂μ := by
    by_cases hX : CompleteSpace X
    · exact ContinuousLinearMap.exists_apply_eq_integral (F := fun g ↦ f g • π g) hf
    · exact ⟨0, fun x ↦ (integral_of_not_completeSpace hX).symm⟩
  exact congrFun (Function.invFun_eq (f := fun T : X →L[ℂ] X ↦ (T : X → X)) ⟨T, funext hT⟩) x

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  [MeasurableSpace (Matrix.unitaryGroupOf J)] [OpensMeasurableSpace (Matrix.unitaryGroupOf J)]
  {A : ℕ} {π : Matrix.unitaryGroupOf J →* X →L[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ}
  {μ : Measure (Matrix.unitaryGroupOf J)} {f : Matrix.unitaryGroupOf J → ℂ}

/-- For a unitary representation of exponent `A` of `U(J)`, if `g ↦ f g * ‖g‖ ^ A` is integrable
then so is each `g ↦ f g • π g x`. -/
theorem IsUnitaryRep.integrable_smul_apply (hπ : IsUnitaryRep A π B)
    (hf : Integrable (fun g ↦ f g * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A) μ) (x : X) :
    Integrable (fun g ↦ f g • π g x) μ := by
  obtain ⟨C, hC⟩ := hπ.growth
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
      A)).inv₀ (fun g ↦ Complex.ofReal_ne_zero.2 (hpos g).ne') |>.smul (hπ.continuous x)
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

/-- A bounded linear map `T` takes `π(f) x` to `∫ f(g) • T (π g x) dμ(g)`, for a unitary
representation of exponent `A` on a Banach space and `g ↦ f g * ‖g‖ ^ A` integrable. -/
theorem IsUnitaryRep.map_integratedRep [CompleteSpace X] [CompleteSpace Y]
    (hπ : IsUnitaryRep A π B)
    (hf : Integrable (fun g ↦ f g * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A) μ)
    (T : X →L[ℂ] Y) (x : X) :
    T (integratedRep μ (fun g ↦ π g) f x) = ∫ g, f g • T (π g x) ∂μ := by
  rw [integratedRep_apply (hπ.integrable_smul_apply hf), ← ContinuousLinearMap.integral_comp_comm T
    (hπ.integrable_smul_apply hf x)]
  simp

end Integrated

end TauCeti.DiscreteSeries
