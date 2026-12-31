/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM

/-!
# Compact convergence: scalars acting on the domain

Let `c` be a scalar acting continuously on a topological module `E`, and commuting with the scalars
of `E`. It acts on the continuous semilinear maps `E →SL_c[σ] F` by `f ↦ (x ↦ f (c • x))`, and this
is a continuous linear map for the topology of uniform convergence on compact sets
(`CompactConvergenceCLM.precompSMulCLM`). For instance a complex number acts in this way on the real
functionals on a complex topological vector space. The action of the unit is the identity
(`CompactConvergenceCLM.precompSMulCLM_one`) and products act in reverse order
(`CompactConvergenceCLM.precompSMulCLM_mul`).
-/

public section

noncomputable section

open scoped CompactConvergenceCLM

namespace CompactConvergenceCLM

variable {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
  {E F : Type*} [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E] [AddCommGroup F]
  [Module 𝕜₂ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜₂ F]
  {R : Type*} [Monoid R] [DistribMulAction R E] [SMulCommClass 𝕜₁ R E] [ContinuousConstSMul R E]

variable (σ F) in
/-- **Scalars acting on the domain**: for a scalar `c` acting continuously on `E`, commuting with
the scalars of the semilinear maps, the continuous linear map `f ↦ (x ↦ f (c • x))` of
`E →SL_c[σ] F`. -/
def precompSMulCLM (c : R) : (E →SL_c[σ] F) →L[𝕜₂] E →SL_c[σ] F :=
  (c • ContinuousLinearMap.id 𝕜₁ E).precompCompactConvergenceCLM F

@[simp]
theorem precompSMulCLM_apply (c : R) (f : E →SL_c[σ] F) (x : E) :
    precompSMulCLM σ F c f x = f (c • x) := by
  rw [precompSMulCLM, ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]
  simp

/-- The unit acts on the domain as the identity. -/
@[simp]
theorem precompSMulCLM_one :
    precompSMulCLM σ F (1 : R) = ContinuousLinearMap.id 𝕜₂ (E →SL_c[σ] F) := by
  ext f x
  simp

/-- The action on the domain reverses products: `f ↦ f ((a * b) • ·)` first acts by `a`, then
by `b`. -/
theorem precompSMulCLM_mul (a b : R) :
    precompSMulCLM σ F (a * b) = precompSMulCLM σ F b ∘L precompSMulCLM (E := E) σ F a := by
  ext f x
  simp [mul_smul]

end CompactConvergenceCLM

namespace CompactConvergenceCLM

variable {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
  {E F : Type*} [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E] [AddCommGroup F]
  [Module 𝕜₂ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜₂ F]
  {R : Type*} [Semiring R] [Module R E] [SMulCommClass 𝕜₁ R E] [ContinuousConstSMul R E]

/-- The zero scalar sends every map to zero. -/
@[simp]
theorem precompSMulCLM_zero :
    precompSMulCLM σ F (0 : R) = (0 : (E →SL_c[σ] F) →L[𝕜₂] E →SL_c[σ] F) := by
  ext f x
  simp

/-- The action on the domain is additive in the scalar. -/
theorem precompSMulCLM_add (a b : R) :
    precompSMulCLM σ F (a + b) =
      (precompSMulCLM σ F a + precompSMulCLM σ F b : (E →SL_c[σ] F) →L[𝕜₂] E →SL_c[σ] F) := by
  ext f x
  simp [add_smul]

end CompactConvergenceCLM
