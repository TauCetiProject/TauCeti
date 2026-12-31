/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The basis of the continuous dual given by a topological basis

Let `M` be a topological module over a discrete commutative ring `R`. Let `e p` be a family of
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

variable {R M P : Type*} [CommRing R] [TopologicalSpace R] [DiscreteTopology R] [AddCommGroup M]
  [Module R M] [TopologicalSpace M]

omit [TopologicalSpace R] [DiscreteTopology R] in
/-- A continuous linear map into a discrete module vanishes on almost all members of a family
which tends to zero along the cofinite filter. -/
theorem _root_.ContinuousLinearMap.finite_setOf_apply_ne_zero {N : Type*} [AddCommGroup N]
    [Module R N] [TopologicalSpace N] [DiscreteTopology N] {e : P → M}
    (he : Tendsto e cofinite (𝓝 0)) (φ : M →L[R] N) : {p | φ (e p) ≠ 0}.Finite := by
  have h := (φ.continuous.tendsto' 0 0 (map_zero φ)).comp he
  rwa [nhds_discrete, tendsto_pure, eventually_cofinite] at h

private theorem linearCombination_apply_apply (f : P → M →L[R] R) (v : P →₀ R) (x : M) :
    Finsupp.linearCombination R f v x = v.sum fun p a ↦ a * f p x := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum]

/-- **The basis of the continuous dual given by a topological basis.** Let `e p` be a family of
elements of a topological module over a discrete ring which tends to zero, and `f p` a biorthogonal
family of continuous functionals such that every `x` is the sum of the series `∑ f p x • e p`. Then
the `f p` form a basis of the continuous dual. -/
def continuousDualBasis {e : P → M} {f : P → M →L[R] R} (he : Tendsto e cofinite (𝓝 0))
    (hf : ∀ p, f p (e p) = 1) (hne : ∀ p q, p ≠ q → f p (e q) = 0)
    (hsum : ∀ x, HasSum (fun p ↦ f p x • e p) x) : Module.Basis P R (M →L[R] R) :=
  .ofRepr
    { toFun φ := .ofSupportFinite (fun p ↦ φ (e p)) (φ.finite_setOf_apply_ne_zero he)
      map_add' φ ψ := Finsupp.ext fun p ↦ rfl
      map_smul' a φ := Finsupp.ext fun p ↦ rfl
      invFun := Finsupp.linearCombination R f
      left_inv φ := by
        ext x
        rw [linearCombination_apply_apply]
        refine (hasSum_sum_of_ne_finset_zero fun p hp ↦ ?_).unique
          (((hsum x).map φ φ.continuous).congr_fun fun p ↦ ?_)
        · exact (congrArg (· * f p x) (Finsupp.notMem_support_iff.1 hp)).trans (zero_mul _)
        · exact ((map_smul φ _ _).trans (mul_comm _ _)).symm
      right_inv v := by
        ext q
        -- by construction, the coordinate at `q` of a functional is its value at `e q`
        change Finsupp.linearCombination R f v (e q) = v q
        rw [linearCombination_apply_apply, Finsupp.sum_eq_single q
          (fun p _ h ↦ by rw [hne p q h, mul_zero]) fun _ ↦ zero_mul _, hf, mul_one] }

variable {e : P → M} {f : P → M →L[R] R} (he : Tendsto e cofinite (𝓝 0))
  (hf : ∀ p, f p (e p) = 1) (hne : ∀ p q, p ≠ q → f p (e q) = 0)
  (hsum : ∀ x, HasSum (fun p ↦ f p x • e p) x)

/-- The coordinates of a functional are its values on the topological basis. -/
@[simp]
theorem continuousDualBasis_repr_apply (φ : M →L[R] R) (p : P) :
    (continuousDualBasis he hf hne hsum).repr φ p = φ (e p) :=
  (rfl)

/-- The members of the basis are the coordinate functionals. -/
@[simp]
theorem continuousDualBasis_apply (p : P) : continuousDualBasis he hf hne hsum p = f p := by
  refine (continuousDualBasis he hf hne hsum).repr.injective <| Finsupp.ext fun q ↦ ?_
  obtain rfl | h := eq_or_ne p q
  · rw [Module.Basis.repr_self, continuousDualBasis_repr_apply, hf, Finsupp.single_eq_same]
  · rw [Module.Basis.repr_self, continuousDualBasis_repr_apply, hne p q h,
      Finsupp.single_eq_of_ne h.symm]

end TauCeti
