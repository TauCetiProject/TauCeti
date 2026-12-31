/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The basis of the continuous dual given by a topological basis

Let `M` be a topological module over a discrete commutative semiring `R`. Let `e p` be a family of
elements of `M` which tends to zero along the cofinite filter, and let `f p` be continuous linear
functionals on `M` with `f p (e q) = 0` for `p ≠ q` and `f p (e p) = 1`. If every `x` is the sum of
the series `∑ f p x • e p`, then the functionals `f p` form a basis of the module of all continuous
linear functionals (`TauCeti.continuousDualBasis`). In fact, a continuous functional `φ` vanishes on
almost all `e p`, since `R` is discrete, so `φ = ∑ φ (e p) • f p` is a finite sum.

For example, the coefficients form a basis of the continuous dual of `R⟦X⟧`, for the product
topology.

## Main definitions

* `TauCeti.continuousDualBasis`: the basis of the continuous dual.

## Main results

* `ContinuousLinearMap.finite_setOf_apply_ne_zero`: a continuous linear map into a discrete module
  vanishes on almost all members of a family which tends to zero.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

variable {R M P : Type*}

/-- A continuous linear map into a discrete module vanishes on almost all members of a family
which tends to zero along the cofinite filter. -/
theorem _root_.ContinuousLinearMap.finite_setOf_apply_ne_zero {N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M] [AddCommMonoid N] [Module R N]
    [TopologicalSpace N] [DiscreteTopology N] {e : P → M} (he : Tendsto e cofinite (𝓝 0))
    (φ : M →L[R] N) : {p | φ (e p) ≠ 0}.Finite := by
  have h := (φ.continuous.tendsto' 0 0 (map_zero φ)).comp he
  rwa [nhds_discrete, tendsto_pure, eventually_cofinite] at h

variable [CommSemiring R] [TopologicalSpace R] [DiscreteTopology R] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M]

/-- **The basis of the continuous dual given by a topological basis.** Let `e p` be a family of
elements of a topological module over a discrete semiring which tends to zero, and `f p` a
biorthogonal family of continuous functionals such that every `x` is the sum of the series
`∑ f p x • e p`. Then the `f p` form a basis of the continuous dual. -/
def continuousDualBasis {e : P → M} {f : P → M →L[R] R} (he : Tendsto e cofinite (𝓝 0))
    (hf : ∀ p, f p (e p) = 1) (hne : ∀ p q, p ≠ q → f p (e q) = 0)
    (hsum : ∀ x, HasSum (fun p ↦ f p x • e p) x) : Module.Basis P R (M →L[R] R) :=
  Module.DualBases.basis (e := f) (ε := fun p ↦ (topDualPairing R M).flip (e p))
    { eval_same := hf
      eval_of_ne p q h := hne q p h.symm
      total {φ ψ} h := ContinuousLinearMap.ext fun x ↦
        ((hsum x).map φ φ.continuous).unique <| ((hsum x).map ψ ψ.continuous).congr_fun fun p ↦ by
          simpa using congr(f p x * $(h p))
      finite φ := φ.finite_setOf_apply_ne_zero he }

variable {e : P → M} {f : P → M →L[R] R} (he : Tendsto e cofinite (𝓝 0))
  (hf : ∀ p, f p (e p) = 1) (hne : ∀ p q, p ≠ q → f p (e q) = 0)
  (hsum : ∀ x, HasSum (fun p ↦ f p x • e p) x)

/-- The coordinates of a functional are its values on the topological basis. -/
@[simp]
theorem continuousDualBasis_repr_apply (φ : M →L[R] R) (p : P) :
    (continuousDualBasis he hf hne hsum).repr φ p = φ (e p) := by
  rw [continuousDualBasis, Module.DualBases.basis_repr_apply, Module.DualBases.coeffs_apply,
    LinearMap.flip_apply, topDualPairing_apply]

/-- The members of the basis are the coordinate functionals. -/
@[simp]
theorem continuousDualBasis_apply (p : P) : continuousDualBasis he hf hne hsum p = f p := by
  rw [continuousDualBasis, Module.DualBases.coe_basis]

end TauCeti
