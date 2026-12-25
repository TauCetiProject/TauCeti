/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Compactification.OnePoint.ComplSingleton
import TauCeti.Topology.Compactification.OnePoint.Map

/-!
# Actions on one-point compactifications

An action of a monoid on a space `X` extends to the one-point compactification of `X`, with the
point at infinity fixed. A group acting on `X` by homeomorphisms acts on the compactification by
homeomorphisms. The homeomorphism of `X` with the complement of `∞` is equivariant.
-/

public section

open scoped OnePoint

namespace OnePoint

variable {G X : Type*}

/-- An action on `X` extends to `OnePoint X`, with `∞` fixed. -/
instance instSMul [SMul G X] : SMul G (OnePoint X) := ⟨fun g ↦ OnePoint.map (g • ·)⟩

@[simp]
theorem smul_infty [SMul G X] (g : G) : g • (∞ : OnePoint X) = ∞ := (rfl)

@[simp, norm_cast]
theorem coe_smul [SMul G X] (g : G) (x : X) : ((g • x : X) : OnePoint X) = g • (x : OnePoint X) :=
  (rfl)

instance instMulAction [Monoid G] [MulAction G X] : MulAction G (OnePoint X) where
  one_smul x := by induction x using OnePoint.rec <;> simp [← coe_smul]
  mul_smul g h x := by induction x using OnePoint.rec <;> simp [← coe_smul, mul_smul]

/-- A group acting on `X` by homeomorphisms acts on `OnePoint X` by homeomorphisms. -/
instance instContinuousConstSMul [Group G] [MulAction G X] [TopologicalSpace X]
    [ContinuousConstSMul G X] : ContinuousConstSMul G (OnePoint X) :=
  ⟨fun g ↦ TauCeti.continuous_onePointMap_of_isProperMap (Homeomorph.smul g).isProperMap⟩

/-- The homeomorphism of `X` with the complement of `∞` in `OnePoint X` is equivariant. -/
theorem coe_homeomorphNeInfty_smul [SMul G X] [TopologicalSpace X] (g : G) (x : X) :
    (homeomorphNeInfty X (g • x) : OnePoint X) = g • (homeomorphNeInfty X x : OnePoint X) := by
  simp

end OnePoint
