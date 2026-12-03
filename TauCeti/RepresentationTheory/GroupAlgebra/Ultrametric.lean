/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsAlgebraHom
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Ultrametric bounds for monoid algebra actions

Under a semilinear observation into an ultrametric module, a monoid algebra element whose
coefficients have norm at most one preserves a uniform bound on the observed orbit.
Unlike the triangle-inequality bound, this estimate has no factor for the support size.
-/

public section

namespace Representation

/-- Coefficients of norm at most one preserve a uniform bound on the observed orbit in an
ultrametric module. Only coefficients in the support of the monoid algebra element are tested. -/
theorem norm_map_asAlgebraHom_apply_le_of_isUltrametricDist
    {k L G V E : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
    [SeminormedRing L] [SeminormedAddCommGroup E] [IsUltrametricDist E]
    [Module L E] [IsBoundedSMul L E] {σ : k →+* L}
    (ρ : Representation k G V) (a : MonoidAlgebra k G) (x : V) (f : V →ₛₗ[σ] E) {B : ℝ}
    (ha : ∀ g ∈ a.coeff.support, ‖σ (a.coeff g)‖ ≤ 1) (hB : ∀ g, ‖f (ρ g x)‖ ≤ B) :
    ‖f (ρ.asAlgebraHom a x)‖ ≤ B := by
  classical
  simp only [ρ.asAlgebraHom_apply, Finsupp.sum, map_sum, map_smulₛₗ]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hB 1))
    fun g hg ↦ (norm_smul_le _ _).trans ?_
  simpa only [one_mul] using mul_le_mul (ha g hg) (hB g) (norm_nonneg _) zero_le_one

end Representation
