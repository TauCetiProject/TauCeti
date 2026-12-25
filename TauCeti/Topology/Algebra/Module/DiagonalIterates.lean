/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Iterates of a diagonal linear map

A vector tends to zero under iteration if its nonzero coordinates have
weights of norm less than one. The converse uses continuity only for
coordinates with weight of norm at least one. This criterion identifies
the vectors contracted by a diagonalizable map, for example the adjoint
action in an eigenbasis.
-/

public section

open Filter
open scoped Topology

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Suppose `f` sends each `b i` to `w i • b i` and the `i`-th coordinate is continuous
whenever `1 ≤ ‖w i‖`. The iterates of `x` tend to zero exactly when all such coordinates
of `x` vanish. The basis can be infinite. -/
theorem Module.Basis.tendsto_iterate_zero_iff_of_apply_eq_smul
    {ι V : Type*} [AddCommMonoid V] [Module 𝕜 V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul 𝕜 V] (b : Module.Basis ι 𝕜 V)
    {f : V →ₗ[𝕜] V} {w : ι → 𝕜} (hf : ∀ i, f (b i) = w i • b i)
    (hc : ∀ i, 1 ≤ ‖w i‖ → Continuous fun y ↦ b.repr y i) (x : V) :
    Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0) ↔ ∀ i, 1 ≤ ‖w i‖ → b.repr x i = 0 := by
  have hpow (y : V) (i : ι) (n : ℕ) : b.repr (f^[n] y) i = w i ^ n * b.repr y i := by
    simpa [pow_apply_eq_iterate] using
      b.repr_aeval_apply_of_apply_basis hf (Polynomial.X ^ n) y i
  constructor
  · intro h i hi
    have ht := ((hc i hi).tendsto 0).comp h
    simpa only [Function.comp_def, hpow, map_zero,
      zero_apply, TauCeti.tendsto_pow_mul_nhds_zero_iff, hi, true_implies] using ht
  · intro h
    have hsum (n : ℕ) :
        ∑ i ∈ (b.repr x).support, b.repr (f^[n] x) i • b i = f^[n] x := by
      refine Eq.trans ?_ (b.linearCombination_repr (f^[n] x))
      symm
      apply Finsupp.linearCombination_apply_of_mem_supported
      refine (Finsupp.mem_supported' _ _).mpr fun i hi ↦ ?_
      rw [hpow, Finsupp.notMem_support_iff.mp (by simpa using hi), mul_zero]
    have ht (i : ι) : Tendsto (fun n ↦ b.repr (f^[n] x) i • b i) atTop (𝓝 (0 : V)) := by
      simp_rw [hpow]
      simpa only [zero_smul] using
        ((TauCeti.tendsto_pow_mul_nhds_zero_iff (w i) (b.repr x i)).mpr (h i)).smul_const (b i)
    simpa only [hsum, Finset.sum_const_zero] using
      tendsto_finsetSum (b.repr x).support (fun i _ ↦ ht i)
