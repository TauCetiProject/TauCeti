/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Pointwise operations on the weak dual

The zero, the addition and the scalar actions on `WeakDual 𝕜 E` are those of `E →L[𝕜] 𝕜`, so
they are computed pointwise. Registering `IsZeroApply` and `IsAddApply` (Mathlib registers
`IsSMulApply`) makes the
generic simp lemmas `zero_apply`, `add_apply` and `smul_apply`, and the lemma `sum_apply`,
available on `WeakDual 𝕜 E`, so that pointwise computations, such as convex combinations of
functionals, need not pass through `WeakDual.toStrongDual` or unfold the type synonym. Likewise,
`WeakDual.instIsScalarTower` transfers a scalar tower `R`, `S` of actions on `𝕜` to
`WeakDual 𝕜 E`; over `RCLike 𝕜` it makes the real action on the weak dual
compatible with the `𝕜`-action.

It also records that, for ordered `E` and `𝕜`, the functionals that are nonnegative on
nonnegative elements form a weak-* closed set, `WeakDual.isClosed_setOf_map_nonneg`, and that the
product functional `φ ⊗ ψ` on `E ⊗[𝕜] F`, evaluated at a fixed tensor, is weak-* continuous in `φ`,
`WeakDual.continuous_dualDistrib_toStrongDual_tmul`. The difference of two functionals that
agree at `e` vanishes on the scalar line `𝕜 ∙ e`,
`WeakDual.span_singleton_le_ker_toStrongDual_sub`.
-/

public section

namespace WeakDual

variable {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

instance instIsZeroApply : IsZeroApply (WeakDual 𝕜 E) where

instance instIsAddApply : IsAddApply (WeakDual 𝕜 E) where

/-- Scalar actions on `𝕜` that form a scalar tower induce a scalar tower on `WeakDual 𝕜 E`. For
`RCLike 𝕜` this makes the real action on `WeakDual 𝕜 E` compatible with the `𝕜`-action. -/
instance instIsScalarTower {R S : Type*} [Monoid R] [Monoid S] [SMul R S]
    [DistribMulAction R 𝕜] [SMulCommClass 𝕜 R 𝕜] [ContinuousConstSMul R 𝕜]
    [DistribMulAction S 𝕜] [SMulCommClass 𝕜 S 𝕜] [ContinuousConstSMul S 𝕜]
    [IsScalarTower R S 𝕜] : IsScalarTower R S (WeakDual 𝕜 E) :=
  inferInstanceAs (IsScalarTower R S (StrongDual 𝕜 E))

/-- The functionals that are nonnegative on nonnegative elements form a weak-* closed set. -/
theorem isClosed_setOf_map_nonneg [Preorder 𝕜] [ClosedIciTopology 𝕜] [LE E] :
    IsClosed {φ : WeakDual 𝕜 E | ∀ a, 0 ≤ a → 0 ≤ φ a} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_Ici.preimage (continuous_eval continuous_id a)

open TensorProduct in
/-- For a linear functional `ψ` on `F` and a tensor `y` in `E ⊗[𝕜] F`, the value at `y` of the
product functional `φ ⊗ ψ` is weak-* continuous in `φ`. No continuity of `ψ` is needed. -/
theorem continuous_dualDistrib_toStrongDual_tmul {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    (ψ : Module.Dual 𝕜 F) (y : E ⊗[𝕜] F) :
    Continuous fun φ : WeakDual 𝕜 E ↦
      dualDistrib 𝕜 E F ((toStrongDual φ : E →ₗ[𝕜] 𝕜) ⊗ₜ ψ) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    have h : Continuous fun φ : WeakDual 𝕜 E ↦ ψ b • φ a :=
      (continuous_eval continuous_id a).const_smul (ψ b)
    simpa [mul_comm] using h
  | add x z hx hz =>
    simp only [map_add]
    exact hx.add hz

end WeakDual

namespace WeakDual

variable {𝕜 E : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The difference of two continuous functionals that agree at `e` vanishes on the scalar line
`𝕜 ∙ e`. -/
theorem span_singleton_le_ker_toStrongDual_sub {e : E} {φ ψ : WeakDual 𝕜 E} (h : φ e = ψ e) :
    𝕜 ∙ e ≤ (toStrongDual (φ - ψ)).ker := by
  rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
  simp [h]

end WeakDual
