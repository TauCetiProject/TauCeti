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
functionals on a complex topological vector space.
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

end CompactConvergenceCLM
