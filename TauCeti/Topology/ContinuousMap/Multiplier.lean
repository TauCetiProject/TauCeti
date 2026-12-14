/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Operator.RingOpNorm

/-!
# Multiplication by continuous scalar functions

Let `X` be a compact space, `R` a seminormed commutative ring and `E` a seminormed `R`-module
with bounded scalar action. A continuous scalar function `g : C(X, R)` acts on `C(X, E)` by
pointwise scalar multiplication, with `‖g • f‖ ≤ ‖g‖ * ‖f‖` for the sup norms
(`TauCeti.instIsBoundedSMulContinuousMap`), so for fixed `g` this action is `‖g‖`-Lipschitz.
The operator `ContinuousMap.smulCLM` bundles it as a continuous `R`-linear map, including when
`R` is not a field or a Tate ring.

Its ring-scalar operator norm is exactly `‖g‖` whenever some vector `e` of positive norm has
`‖g‖ * ‖e‖ ≤ ‖g • const X e‖` (`ContinuousMap.ringOpNorm_smulCLM_of_le_norm_smul_const`): the
lower bound comes from Tau Ceti's least-bound criterion
`ContinuousLinearMap.ringOpNorm_eq_of_bounds`, tested on the constant function `e`. This applies
in two situations:

* the norm on `E` is multiplicative for the action, `‖r • e‖ = ‖r‖ * ‖e‖` (`NormSMulClass`), and
  `E` has a vector of nonzero norm. Mathlib's `ContinuousMap.norm_smul_const` then computes
  `‖g • const X e‖ = ‖g‖ * ‖e‖`, and every constant function of positive norm attains the
  operator norm (`ContinuousMap.norm_smulCLM_apply_const_div_norm_const`);
* `E = R` and `‖1‖ = 1` (`NormOneClass`), with the witness `e = 1`. The image of the constant
  function `1` has norm equal to the operator norm (`ContinuousMap.norm_smulCLM_apply_one`), and
  on a nonempty domain `1` has norm one, so it attains the operator norm.
  Multiplicativity of the norm of `R` is not required.

Through `ContinuousLinearMap.ringOpNorm_le_iff_lipschitzWith`, these give exact criteria for the
multiplier to be `K`-Lipschitz. The zero module is allowed in the bound, and the domain may be
empty throughout; a constant function of positive norm forces it to be nonempty.
-/

public section

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {R E : Type*} [SeminormedCommRing R] [SeminormedAddCommGroup E] [Module R E]

section Bounded

variable [IsBoundedSMul R E]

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

/-- The multiplier by `g` is bounded by the sup norm of `g`. -/
theorem norm_smulCLM_apply_le (g : C(X, R)) (f : C(X, E)) : ‖g.smulCLM f‖ ≤ ‖g‖ * ‖f‖ := by
  rw [smulCLM_apply]
  exact norm_smul_le g f

/-- Multiplication by a sum is the sum of the multipliers. -/
@[simp]
theorem smulCLM_add (g h : C(X, R)) : (g + h).smulCLM (E := E) = g.smulCLM + h.smulCLM := by
  ext f x
  simp [add_smul]

/-- Composition of multipliers is multiplication of their scalar functions. -/
@[simp]
theorem smulCLM_comp (g h : C(X, R)) :
    (g.smulCLM (E := E)).comp h.smulCLM = (g * h).smulCLM := by
  ext f x
  simp [mul_smul]

/-- The ring-scalar operator norm of a multiplier is at most the sup norm of its function.
No Tate hypothesis is needed, since the multiplier has an explicit uniform bound. -/
theorem ringOpNorm_smulCLM_le (g : C(X, R)) :
    (g.smulCLM (E := E)).ringOpNorm ≤ ‖g‖ :=
  ContinuousLinearMap.ringOpNorm_le_bound _ (norm_nonneg g) (norm_smulCLM_apply_le g)

/-- A bound on the sup norm of the scalar function is a Lipschitz bound for its multiplier,
including on the zero module. -/
theorem lipschitzWith_smulCLM_of_norm_le (g : C(X, R)) {K : NNReal} (h : ‖g‖ ≤ K) :
    LipschitzWith K (g.smulCLM (E := E)) :=
  (lipschitzWith_smul g).weaken h

/-- The multiplier by `g` has operator norm exactly `‖g‖` as soon as some vector `e` of positive
norm satisfies `‖g‖ * ‖e‖ ≤ ‖g • const X e‖`. -/
theorem ringOpNorm_smulCLM_of_le_norm_smul_const (g : C(X, R)) {e : E} (he : 0 < ‖e‖)
    (h : ‖g‖ * ‖e‖ ≤ ‖g • const X e‖) : (g.smulCLM (E := E)).ringOpNorm = ‖g‖ := by
  refine ContinuousLinearMap.ringOpNorm_eq_of_bounds (norm_nonneg g)
    (norm_smulCLM_apply_le g) fun C hC hbound ↦ (mul_le_mul_iff_left₀ he).mp ?_
  have hc : ‖const X e‖ ≤ ‖e‖ := by
    rw [← BoundedContinuousFunction.norm_mkOfCompact]
    exact BoundedContinuousFunction.norm_const_le e
  have hg := hbound (const X e)
  rw [smulCLM_apply] at hg
  exact h.trans (hg.trans (mul_le_mul_of_nonneg_left hc hC))

end Bounded

section NormSMulClass

variable [NormSMulClass R E]

/-- If the norm of `E` is multiplicative for the action, `‖r • e‖ = ‖r‖ * ‖e‖`, and some vector
has nonzero norm, then the multiplier has norm exactly the sup norm of its scalar function. -/
@[simp↓]
theorem ringOpNorm_smulCLM [NontrivialTopology E] (g : C(X, R)) :
    (g.smulCLM (E := E)).ringOpNorm = ‖g‖ := by
  obtain ⟨e, he⟩ := exists_norm_ne_zero E
  exact ringOpNorm_smulCLM_of_le_norm_smul_const g ((norm_nonneg e).lt_of_ne' he)
    (norm_smul_const g e).ge

/-- If the norm of `E` is multiplicative for the action, every constant function of positive
norm attains the operator norm of a multiplier. -/
theorem norm_smulCLM_apply_const_div_norm_const (g : C(X, R)) {e : E} (he : 0 < ‖const X e‖) :
    ‖g.smulCLM (const X e)‖ / ‖const X e‖ = (g.smulCLM (E := E)).ringOpNorm := by
  have : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    simp [Subsingleton.elim (const X e) 0] at he
  have hc : ‖const X e‖ = ‖e‖ := by
    rw [← BoundedContinuousFunction.norm_mkOfCompact]
    exact BoundedContinuousFunction.norm_const_eq e
  rw [hc] at he ⊢
  rw [smulCLM_apply, norm_smul_const, mul_div_cancel_right₀ _ he.ne',
    ringOpNorm_smulCLM_of_le_norm_smul_const g he (norm_smul_const g e).ge]

/-- If the norm of `E` is multiplicative for the action and some vector has nonzero norm, the
multiplier is `K`-Lipschitz exactly when the scalar function has sup norm at most `K`. -/
theorem lipschitzWith_smulCLM_iff [NontrivialTopology E] (g : C(X, R)) {K : NNReal} :
    LipschitzWith K (g.smulCLM (E := E)) ↔ ‖g‖ ≤ K := by
  rw [← ringOpNorm_smulCLM (E := E) g]
  exact (ContinuousLinearMap.ringOpNorm_le_iff_lipschitzWith _
    ⟨‖g‖, norm_smulCLM_apply_le g⟩).symm

end NormSMulClass

section Self

variable [NormOneClass R]

/-- On the scalar ring with norm-one identity, a multiplier has norm exactly the sup norm of
its function. Multiplicativity of the scalar norm is not required. -/
@[simp↓]
theorem ringOpNorm_smulCLM_self (g : C(X, R)) : (g.smulCLM (E := R)).ringOpNorm = ‖g‖ := by
  refine ringOpNorm_smulCLM_of_le_norm_smul_const g (e := (1 : R)) (by simp) ?_
  have hg : g • const X (1 : R) = g := by ext x; simp
  rw [hg, norm_one, mul_one]

/-- On a scalar ring with norm-one identity, the image of the constant function `1` under a
multiplier has norm equal to the operator norm. On a nonempty domain `‖1‖ = 1` (`norm_one`), so
the constant `1` attains the operator norm. -/
theorem norm_smulCLM_apply_one (g : C(X, R)) :
    ‖g.smulCLM (1 : C(X, R))‖ = (g.smulCLM (E := R)).ringOpNorm := by
  rw [ringOpNorm_smulCLM_self, smulCLM_apply, smul_eq_mul, mul_one]

/-- On a scalar ring with norm-one identity, the multiplier is `K`-Lipschitz exactly when its
function has sup norm at most `K`. -/
theorem lipschitzWith_smulCLM_self_iff (g : C(X, R)) {K : NNReal} :
    LipschitzWith K (g.smulCLM (E := R)) ↔ ‖g‖ ≤ K := by
  rw [← ringOpNorm_smulCLM_self g]
  exact (ContinuousLinearMap.ringOpNorm_le_iff_lipschitzWith _
    ⟨‖g‖, norm_smulCLM_apply_le g⟩).symm

end Self

end ContinuousMap

namespace TauCeti

open ContinuousMap

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {R E : Type*} [SeminormedCommRing R] [SeminormedAddCommGroup E] [Module R E]
  [IsBoundedSMul R E]

/-- Multiplication by zero is the zero operator. -/
@[simp]
theorem smulCLM_zero : (0 : C(X, R)).smulCLM (E := E) = 0 := by ext f x; simp

/-- Multiplication by one is the identity operator. -/
@[simp]
theorem smulCLM_one : (1 : C(X, R)).smulCLM (E := E) = ContinuousLinearMap.id R C(X, E) := by
  ext f x
  simp

/-- Multiplication by a constant function is the usual constant scalar action. -/
@[simp]
theorem smulCLM_const (c : R) :
    (const X c).smulCLM (E := E) = c • ContinuousLinearMap.id R C(X, E) := by
  ext f x
  simp

end TauCeti
