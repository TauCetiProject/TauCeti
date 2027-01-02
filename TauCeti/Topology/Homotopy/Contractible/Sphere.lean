/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Analysis.Normed.Lp.Shift

import TauCeti.Topology.Homotopy.Contractible.Punctured
import TauCeti.Topology.Homotopy.Punctured.StarConvex

/-!
# Contractible unit spheres

The unit sphere of a finite-dimensional real normed space is never contractible
(`TauCeti.not_contractibleSpace_sphere`). In infinite dimensions it can be. This file gives a
criterion and applies it to the sequence spaces `ℓ^p(ℕ, E)`.

**The criterion** (`TauCeti.contractibleSpace_sphere_of_continuousLinearMap`). Let `S` be a
continuous linear map of a real normed space `V` with no eigenvalue in `(-∞, 0]`, and let `e` be a
vector outside the range of `S`. Then the unit sphere of `V` is contractible: it is homotopy
equivalent to the space of nonzero vectors, which is contractible by
`TauCeti.contractibleSpace_ne_zero_of_continuousLinearMap`.

**Sequence spaces** (`lp.contractibleSpace_sphere`). For `1 ≤ p ≤ ∞` and a nontrivial real normed
space `E`, the right shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)` of `ℓ^p(ℕ, E)` has no eigenvalue in
`(-∞, 0]` (its eigenvalue equation `0 = c x₀`, `x_n = c x_{n+1}` forces `x = 0`), and the sequence
`(v, 0, 0, …)` with `v ≠ 0` is not in its range. So the unit sphere of `ℓ^p(ℕ, E)` is contractible.
For `p = 2` and `E = ℝ` this is the unit sphere `S^∞` of separable Hilbert space, whose quotient by
the antipodal map is a model of `ℝP^∞` (`TauCeti.InfiniteRealProjectiveSpace`).

## Main results

* `TauCeti.contractibleSpace_sphere_of_continuousLinearMap`: the criterion.
* `lp.contractibleSpace_sphere`: the unit sphere of `ℓ^p(ℕ, E)` is contractible.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Example 1B.3, whose
  contraction of `S^∞` (in the CW topology) through the shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)` and
  then to `(1, 0, 0, …)` is the one used here.
-/

public section

noncomputable section

open Metric NormedSpace
open scoped ENNReal lp

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A criterion for a contractible unit sphere.** If a continuous linear map `S` of a real normed
space `V` has no eigenvalue in `(-∞, 0]`, and some vector `e` is not in the range of `S`, then the
unit sphere of `V` is contractible. -/
theorem contractibleSpace_sphere_of_continuousLinearMap (S : V →L[ℝ] V)
    (hS : ∀ c : ℝ, c ≤ 0 → ∀ x, S x = c • x → x = 0) {e : V} (he : ∀ x, S x ≠ e) :
    ContractibleSpace (sphere (0 : V) 1) := by
  have := contractibleSpace_ne_zero_of_continuousLinearMap S hS he
  have : ContractibleSpace ({0}ᶜ : Set V) :=
    ((Homeomorph.refl V).subtype (p := (· ∈ ({0}ᶜ : Set V))) (q := (· ≠ 0))
      fun v ↦ by simp).contractibleSpace
  exact (complSingletonHomotopyEquivSphere (0 : V)).symm.contractibleSpace

end TauCeti

namespace lp

/-- **The unit sphere of `ℓ^p(ℕ, E)` is contractible**, for `1 ≤ p ≤ ∞` and a nontrivial real
normed space `E`. For `p = 2` and `E = ℝ` this is the unit sphere `S^∞` of separable Hilbert
space. -/
instance contractibleSpace_sphere (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ContractibleSpace (sphere (0 : ℓ^p(ℕ, E)) 1) := by
  -- The right shift has no eigenvalue in `(-∞, 0]`, and its range, the sequences vanishing at `0`,
  -- misses `(v, 0, 0, …)` for `v ≠ 0`.
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine TauCeti.contractibleSpace_sphere_of_continuousLinearMap (rightShift ℝ E p) ?_
    (e := lp.single p 0 v) fun f hf ↦ hv ?_
  · intro c hc f hf
    rcases hc.lt_or_eq with hc | rfl
    · ext n
      induction n with
      | zero =>
        have h0 := congrArg (· 0) hf
        simp only [rightShift_apply_zero, FunLike.coe_smul, Pi.smul_apply] at h0
        simpa [hc.ne] using h0.symm
      | succ n ih =>
        have hn := congrArg (· (n + 1)) hf
        simp only [rightShift_apply_succ, FunLike.coe_smul, Pi.smul_apply, ih, FunLike.coe_zero,
          Pi.zero_apply] at hn
        simpa [hc.ne] using hn.symm
    · exact rightShift_injective ℝ E p (by rw [hf, zero_smul, map_zero])
  · have h0 := congrArg (· 0) hf
    simpa using h0.symm

end lp
