/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Operator.RingOpNorm

/-!
# Multiplication by continuous scalar functions

On a compact space `X`, a continuous scalar function `g` acts on continuous module-valued
functions by pointwise scalar multiplication. This action is contractive in the two sup norms.
The operator `ContinuousMap.smulCLM` bundles it as a continuous linear map over the coefficient
ring, including when that ring is not a field or a Tate ring.

Its ring-scalar operator norm is exactly `‖g‖` in either of two situations: the coefficient
module has a vector of nonzero norm and scalar multiplication preserves norms, or the module
is the scalar ring itself and `‖1‖ = 1`. In the first case every constant function of nonzero
norm attains the operator norm; the second case uses the constant function `1` and does not
require a multiplicative norm. These give exact criteria for the operator to be contractive.
The zero module is allowed in the bound, and the domain may be empty throughout.
-/

public section

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

section Pointwise

variable {R E : Type*} [SeminormedRing R] [SeminormedAddCommGroup E]
  [Module R E] [IsBoundedSMul R E]

/-- Pointwise scalar multiplication of continuous functions is bounded by the product of their
sup norms. -/
instance instIsBoundedSMulPointwise : IsBoundedSMul C(X, R) C(X, E) :=
  .of_norm_smul_le fun g f ↦ (norm_le _ (by positivity)).mpr fun x ↦ by
    exact (norm_smul_le (g x) (f x)).trans
      (mul_le_mul (g.norm_coe_le_norm x) (f.norm_coe_le_norm x)
        (norm_nonneg _) (norm_nonneg _))

end Pointwise

variable {R E : Type*} [SeminormedCommRing R] [SeminormedAddCommGroup E]
  [Module R E] [IsBoundedSMul R E]

/-- Multiplication by a continuous scalar function, as a continuous linear operator on
continuous module-valued functions. -/
noncomputable def smulCLM (g : C(X, R)) : C(X, E) →L[R] C(X, E) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ g • f
      map_add' := fun f h ↦ smul_add g f h
      map_smul' := fun c f ↦ by ext x; simp [smul_comm (g x) c] }
    ‖g‖ (norm_smul_le g)

/-- The multiplier acts by pointwise scalar multiplication. -/
@[simp]
theorem smulCLM_apply (g : C(X, R)) (f : C(X, E)) : g.smulCLM f = g • f := (rfl)

/-- Multiplication by zero is the zero operator. -/
@[simp]
theorem smulCLM_zero : (0 : C(X, R)).smulCLM (E := E) = 0 := by ext f x; simp

/-- Multiplication by one is the identity operator. -/
@[simp]
theorem smulCLM_one : (1 : C(X, R)).smulCLM (E := E) = ContinuousLinearMap.id R C(X, E) := by
  ext f x
  simp

/-- Multiplication by a sum is the sum of the multipliers. -/
@[simp]
theorem smulCLM_add (g h : C(X, R)) : (g + h).smulCLM (E := E) = g.smulCLM + h.smulCLM := by
  ext f x
  simp [add_smul]

/-- Composition of multipliers is multiplication of their scalar functions. -/
theorem smulCLM_comp (g h : C(X, R)) :
    (g.smulCLM (E := E)).comp h.smulCLM = (g * h).smulCLM := by
  ext f x
  simp [mul_smul]

/-- Multiplication by a constant function is the usual constant scalar action. -/
@[simp]
theorem smulCLM_const (c : R) :
    (const X c).smulCLM (E := E) = c • ContinuousLinearMap.id R C(X, E) := by
  ext f x
  simp

/-- The ring-scalar operator norm of a multiplier is at most the sup norm of its function.
No Tate hypothesis is needed, since the multiplier has an explicit uniform bound. -/
theorem ringOpNorm_smulCLM_le (g : C(X, R)) :
    (g.smulCLM (E := E)).ringOpNorm ≤ ‖g‖ :=
  ContinuousLinearMap.ringOpNorm_le_bound _ (norm_nonneg g) (norm_smul_le g)

/-- A bound on the sup norm of the scalar function is a Lipschitz bound for its multiplier,
including on the zero module. -/
theorem lipschitzWith_smulCLM_of_norm_le (g : C(X, R)) {C : NNReal} (h : ‖g‖ ≤ C) :
    LipschitzWith C (g.smulCLM (E := E)) := by
  simpa using AddMonoidHomClass.lipschitz_of_bound (g.smulCLM (E := E)) C
    (fun f ↦ (norm_smul_le g f).trans (mul_le_mul_of_nonneg_right h (norm_nonneg f)))

section NormSMulClass

variable [NormSMulClass R E] [NontrivialTopology E]

/-- On a module with norm-preserving scalar multiplication and a vector of nonzero norm,
the multiplier has norm exactly the sup norm of its scalar function. -/
@[simp]
theorem ringOpNorm_smulCLM (g : C(X, R)) : (g.smulCLM (E := E)).ringOpNorm = ‖g‖ := by
  obtain ⟨e, he⟩ := exists_norm_ne_zero E
  refine ContinuousLinearMap.ringOpNorm_eq_of_bounds (norm_nonneg g)
    (norm_smul_le g) fun C hC hbound ↦ ?_
  have hc : ‖const X e‖ ≤ ‖e‖ := (norm_le _ (norm_nonneg e)).mpr fun _ ↦ le_rfl
  have h := hbound (const X e)
  rw [smulCLM_apply, norm_smul_const] at h
  exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg e) he.symm)).mp
    (h.trans (mul_le_mul_of_nonneg_left hc hC))

/-- The multiplier is contractive exactly when the scalar function has sup norm at most one,
provided scalar multiplication preserves norms and the module has nontrivial topology. -/
theorem lipschitzWith_one_smulCLM_iff (g : C(X, R)) :
    LipschitzWith 1 (g.smulCLM (E := E)) ↔ ‖g‖ ≤ 1 := by
  constructor
  · intro h
    rw [← ringOpNorm_smulCLM (E := E) g]
    exact ContinuousLinearMap.ringOpNorm_le_bound _ zero_le_one fun f ↦ by
      simpa using h.dist_le_mul f 0
  · exact lipschitzWith_smulCLM_of_norm_le (E := E) g (C := 1)

end NormSMulClass

section Self

variable [NormOneClass R]

/-- On the scalar ring with norm-one identity, a multiplier has norm exactly the sup norm of
its function. Multiplicativity of the scalar norm is not required. -/
@[simp]
theorem ringOpNorm_smulCLM_self (g : C(X, R)) : (g.smulCLM (E := R)).ringOpNorm = ‖g‖ := by
  refine ContinuousLinearMap.ringOpNorm_eq_of_bounds (norm_nonneg g)
    (norm_smul_le g) fun C hC hbound ↦ ?_
  have hc : ‖const X (1 : R)‖ ≤ 1 := (norm_le _ zero_le_one).mpr fun _ ↦ norm_one.le
  have hg : g • const X (1 : R) = g := by ext x; simp
  have h := hbound (const X (1 : R))
  rw [smulCLM_apply, hg] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hc hC).trans_eq (mul_one C))

/-- On a norm-one scalar ring, the multiplier is contractive exactly when its function has
sup norm at most one. -/
theorem lipschitzWith_one_smulCLM_self_iff (g : C(X, R)) :
    LipschitzWith 1 (g.smulCLM (E := R)) ↔ ‖g‖ ≤ 1 := by
  constructor
  · intro h
    rw [← ringOpNorm_smulCLM_self g]
    exact ContinuousLinearMap.ringOpNorm_le_bound _ zero_le_one fun f ↦ by
      simpa using h.dist_le_mul f 0
  · exact lipschitzWith_smulCLM_of_norm_le (E := R) g (C := 1)

end Self

end ContinuousMap
