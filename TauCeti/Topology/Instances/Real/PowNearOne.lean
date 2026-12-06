/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Strict real bounds persist under a power of a factor slightly greater than one

A strict bound `c < a` in `ℝ` persists for `Cⁿ c` when `C` is slightly greater than one. This
lets a geometric estimate with a ratio `t < 1` absorb a loss `σⁿ` for some `σ > 1`, as in the
convergence proofs of double power series bounded by `C σ^(k(m+n))` for every `σ > 1`.

## Main results

* `Real.exists_one_lt_pow_mul_lt`: for `c < a` and `n : ℕ` there is `C > 1` with `Cⁿ c < a`.
-/

public section

open Filter Topology

namespace Real

/-- A strict bound `c < a` persists after multiplication by a fixed natural power of some
factor greater than one. -/
theorem exists_one_lt_pow_mul_lt {c a : ℝ} (hca : c < a) (n : ℕ) :
    ∃ C : ℝ, 1 < C ∧ C ^ n * c < a := by
  have hcont : ContinuousAt (fun C : ℝ ↦ C ^ n * c) 1 := by fun_prop
  have hnear : ∀ᶠ C in 𝓝 (1 : ℝ), C ^ n * c < a :=
    hcont.eventually_lt_const (by simpa only [one_pow, one_mul] using hca)
  obtain ⟨C, hCa, hC⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
    (f := 𝓝[>] (1 : ℝ))
  exact ⟨C, hC, hCa⟩

end Real
