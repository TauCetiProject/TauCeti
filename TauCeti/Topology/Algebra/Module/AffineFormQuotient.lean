/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Uniqueness of quotients by an affine form

Let `L` be a nonzero linear form on a topological vector space `E` over a nontrivially normed
field `𝕜`, and let `c : 𝕜`. The affine form `L z - c` vanishes only on a hyperplane, which has
empty interior, so a continuous function is determined by its product with `L z - c`
(`Continuous.eq_of_forall_apply_sub_mul_eq`). In particular the quotient of a function by
`L z - c`, when it exists as a continuous function, is unique.
-/

public section

namespace Continuous

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]

/-- **Uniqueness of division by an affine form.** For a nonzero linear form `L` on a topological
vector space over a nontrivially normed field, two continuous functions whose products with the
affine form `L z - c` agree are equal. -/
theorem eq_of_forall_apply_sub_mul_eq {L : E →ₗ[𝕜] 𝕜} (hL : L ≠ 0) {c : 𝕜} {ν₁ ν₂ : E → 𝕜}
    (h₁ : Continuous ν₁) (h₂ : Continuous ν₂) (h : ∀ z, (L z - c) * ν₁ z = (L z - c) * ν₂ z) :
    ν₁ = ν₂ := by
  obtain ⟨e, he⟩ : ∃ e, L e ≠ 0 := by
    by_contra! h0
    exact hL (LinearMap.ext h0)
  funext z
  -- On the line `t ↦ z + t e` the affine form is `L z - c + t L e`, nonzero off one point.
  have hline : Continuous fun t : 𝕜 ↦ z + t • e := by fun_prop
  have heq := (h₁.comp hline).ext_on (dense_compl_singleton (-(L z - c) / L e))
    (h₂.comp hline) fun t ht ↦ by
      have hform : L (z + t • e) - c = L z - c + t * L e := by
        rw [map_add, map_smul, smul_eq_mul]
        ring
      have hne : L (z + t • e) - c ≠ 0 := by
        intro h0
        apply ht
        rw [Set.mem_singleton_iff, eq_div_iff he]
        linear_combination h0 - hform
      exact mul_left_cancel₀ hne (h _)
  simpa using congrFun heq 0

end Continuous
