/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Pointwise operations on the weak dual

The zero, the addition and the scalar actions on `WeakDual 𝕜 E` are those of `E →L[𝕜] 𝕜`, so
they are computed pointwise. Registering `IsZeroApply`, `IsAddApply` and `IsSMulApply` makes the
generic simp lemmas `zero_apply`, `add_apply` and `smul_apply`, and the lemma `sum_apply`,
available on `WeakDual 𝕜 E`, so that pointwise computations, such as convex combinations of
functionals, need not pass through `WeakDual.toStrongDual` or unfold the type synonym. Likewise,
`WeakDual.instIsScalarTower` transfers a scalar tower `R`, `S` of actions on `𝕜` to
`WeakDual 𝕜 E`; over `RCLike 𝕜` it makes the real action on the weak dual
compatible with the `𝕜`-action.

It also records that, for ordered `E` and `𝕜`, the functionals that are nonnegative on
nonnegative elements form a weak-* closed set, `WeakDual.isClosed_setOf_map_nonneg`, and that
precomposition with a continuous linear map `T : E →L[𝕜] F` induces a weak-star continuous linear
map `T.weakDualMap : WeakDual 𝕜 F →L[𝕜] WeakDual 𝕜 E` (`ContinuousLinearMap.weakDualMap_apply`,
`ContinuousLinearMap.toStrongDual_weakDualMap`, `ContinuousLinearMap.weakDualMap_zero`,
`ContinuousLinearMap.weakDualMap_add`, `ContinuousLinearMap.weakDualMap_smul`,
`ContinuousLinearMap.weakDualMap_id`, `ContinuousLinearMap.weakDualMap_comp`).
-/

public section

namespace WeakDual

variable {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

instance instIsZeroApply : IsZeroApply (WeakDual 𝕜 E) where

instance instIsAddApply : IsAddApply (WeakDual 𝕜 E) where

instance instIsSMulApply (M : Type*) [Monoid M] [DistribMulAction M 𝕜] [SMulCommClass 𝕜 M 𝕜]
    [ContinuousConstSMul M 𝕜] : IsSMulApply M (WeakDual 𝕜 E) where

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
  exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_Ici.preimage (eval_continuous a)

end WeakDual

namespace ContinuousLinearMap

section WeakDualMap

variable {𝕜 E F G : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommMonoid G] [Module 𝕜 G] [TopologicalSpace G]

/-- Precomposition with a continuous linear map `T : E →L[𝕜] F`, as a weak-star continuous
linear map `WeakDual 𝕜 F →L[𝕜] WeakDual 𝕜 E`. -/
noncomputable def weakDualMap (T : E →L[𝕜] F) : WeakDual 𝕜 F →L[𝕜] WeakDual 𝕜 E where
  toFun ω := StrongDual.toWeakDual ((WeakDual.toStrongDual ω).comp T)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := WeakDual.continuous_of_continuous_eval fun a => WeakDual.eval_continuous (T a)

/-- Evaluating `T.weakDualMap ω` at `x` gives `ω (T x)`. -/
@[simp]
theorem weakDualMap_apply (T : E →L[𝕜] F) (ω : WeakDual 𝕜 F) (x : E) :
    T.weakDualMap ω x = ω (T x) :=
  (rfl)

/-- As a strong dual functional, `T.weakDualMap ω` is `(WeakDual.toStrongDual ω).comp T`. -/
@[simp]
theorem toStrongDual_weakDualMap (T : E →L[𝕜] F) (ω : WeakDual 𝕜 F) :
    WeakDual.toStrongDual (T.weakDualMap ω) = (WeakDual.toStrongDual ω).comp T :=
  (rfl)

/-- Precomposition by `0` is the zero map on `WeakDual 𝕜 F`. -/
@[simp]
theorem weakDualMap_zero :
    (0 : E →L[𝕜] F).weakDualMap = 0 :=
  ContinuousLinearMap.ext fun ω => DFunLike.ext _ _ fun x => by simp

/-- Precomposition in the weak-star dual is additive in the continuous linear map. -/
@[simp]
theorem weakDualMap_add [ContinuousAdd F] (S T : E →L[𝕜] F) :
    (S + T).weakDualMap = S.weakDualMap + T.weakDualMap :=
  ContinuousLinearMap.ext fun ω => DFunLike.ext _ _ fun x => by simp

/-- Precomposition in the weak-star dual is `𝕜`-homogeneous in the continuous linear map. -/
@[simp]
theorem weakDualMap_smul [ContinuousConstSMul 𝕜 F] (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).weakDualMap = c • T.weakDualMap :=
  ContinuousLinearMap.ext fun ω => DFunLike.ext _ _ fun x => by simp

/-- Precomposition by the identity map on `E` is the identity on `WeakDual 𝕜 E`. -/
@[simp]
theorem weakDualMap_id :
    (ContinuousLinearMap.id 𝕜 E).weakDualMap = ContinuousLinearMap.id 𝕜 (WeakDual 𝕜 E) :=
  ContinuousLinearMap.ext fun ω => DFunLike.ext _ _ fun x => by simp

/-- Precomposition in the weak-star dual reverses composition of continuous linear maps. -/
@[simp]
theorem weakDualMap_comp (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (S.comp T).weakDualMap = T.weakDualMap.comp S.weakDualMap :=
  ContinuousLinearMap.ext fun ω => DFunLike.ext _ _ fun x => by simp

end WeakDualMap

end ContinuousLinearMap
